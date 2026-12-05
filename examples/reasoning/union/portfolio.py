"""Run the native prover, Vampire and E side by side and keep the first proof that checks.

A native proof goes to its own checker. A Vampire or E proof is replayed step by step through the
native prover (replay.py) and the result goes to check_hyp.py, so every proof this reports is checked
by our own checker, whoever found it. A proof that fails replay or checking is dropped and the others
keep running. So the problems solved are at least the union of what each solver alone solves and
replays within the limit, never fewer.

Costs, reported honestly: the three run at once, so CPU time is up to three times one solver's and
peak memory is up to the sum of their peaks (rss_sum_kib); a single solver uses one core and its own
peak.

usage: portfolio.py PROBLEM.p ROOT [--limit S] [--proof-json OUT] [--solvers native,vampire,eprover] [--replay-extra S]
env: VAMPIRE, EPROVER, HORNC (native driver), HYPER (native prover used for replay), MEMRUN
prints one JSON line: status, winner, wall, rss_sum_kib, rss_max_kib, proof_steps, ...
"""
import json
import math
import os
import queue
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REASON = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import replay  # noqa: E402

MEMRUN = os.environ.get("MEMRUN", os.path.join(REASON, "bench", "memrun"))  # gcc -O2 -o memrun memrun.c
VAMPIRE = os.environ.get("VAMPIRE", "vampire")
EPROVER = os.environ.get("EPROVER", "eprover")
HORNC = os.environ.get("HORNC", os.path.join(REASON, "native", "horn"))
HYPER = os.environ.get("HYPER", os.path.join(REASON, "native", "hyper"))


def tree_rss(roots):
    """resident KiB of each root process and all its descendants (memrun puts its child in a new session)"""
    kids, rss = {}, {}
    for d in os.listdir("/proc"):
        if not d.isdigit():
            continue
        try:
            st = open(f"/proc/{d}/stat").read()
            ppid = int(st.rsplit(")", 1)[1].split()[1])
            kids.setdefault(ppid, []).append(int(d))
            for line in open(f"/proc/{d}/status"):
                if line.startswith("VmRSS:"):
                    rss[int(d)] = int(line.split()[1])
                    break
        except (OSError, ValueError, IndexError):
            pass
    out = {}
    for r in roots:
        tot, todo = 0, [r]
        while todo:
            q = todo.pop()
            tot += rss.get(q, 0)
            todo += kids.get(q, [])
        out[r] = tot
    return out


def kill_tree(root):
    kids = {}
    for d in os.listdir("/proc"):
        if d.isdigit():
            try:
                kids.setdefault(int(open(f"/proc/{d}/stat").read().rsplit(")", 1)[1].split()[1]), []).append(int(d))
            except (OSError, ValueError, IndexError):
                pass
    todo, alln = [root], []
    while todo:
        q = todo.pop()
        alln.append(q)
        todo += kids.get(q, [])
    for q in reversed(alln):
        for k in (lambda: os.killpg(q, signal.SIGKILL), lambda: os.kill(q, signal.SIGKILL)):
            try:
                k()
            except (ProcessLookupError, PermissionError):
                pass


def count(steps, rule):
    """steps with this rule, at any depth (a step that is not an object, as in forward proofs, is a leaf)"""
    n = 0
    for st in steps:
        if not isinstance(st, dict):
            continue
        n += st.get("rule") == rule
        for sub in ([st["sub"]] if "sub" in st else []) + st.get("subs", []):
            n += count(sub, rule)
    return n


def size(steps):
    """all steps, at any depth"""
    return sum(1 + (sum(size(sub) for sub in ([st["sub"]] if "sub" in st else []) + st.get("subs", []))
                    if isinstance(st, dict) else 0) for st in steps)


def szs(out):
    m = re.search(r"SZS status (\w+)", out)
    return m.group(1) if m else None


def native_checker(out):
    eng = re.search(r"^% engine (\S+)", out, re.M)
    e = eng.group(1) if eng else ""
    return "check_res.py" if e.startswith("ord") else "check_hyp.py" if e in ("hyper", "res") else "check.py"


def check(prob, root, pf, checker="check_hyp.py", timeout=None):
    try:
        c = subprocess.run([sys.executable, os.path.join(REASON, checker), prob, pf, "--root", root],
                           capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:   # the child is killed; an unfinished check proves nothing
        return False
    return c.returncode == 0 and "CHECKED" in c.stdout


def main():
    a = sys.argv[1:]
    prob, root = a[0], a[1]
    limit = float(a[a.index("--limit") + 1]) if "--limit" in a else 30
    outp = a[a.index("--proof-json") + 1] if "--proof-json" in a else None
    solvers = (a[a.index("--solvers") + 1] if "--solvers" in a else "native,vampire,eprover").split(",")
    # replaying another prover's proof may run past the solving limit by this much; the wall time reported
    # includes it
    extra = float(a[a.index("--replay-extra") + 1]) if "--replay-extra" in a else 30
    tmp = tempfile.mkdtemp()
    npf = os.path.join(tmp, "native.json")
    L = str(max(1, math.ceil(limit)))   # solvers take whole seconds; the deadline below stays exact
    cmds = {"native": ["timeout", L, HORNC, prob, "--root", root, "--proof-json", npf],
            "vampire": [VAMPIRE, "--mode", "casc", "-t", L, "--include", root, prob],
            "eprover": [EPROVER, "--auto", "-s", "--proof-object", f"--cpu-limit={L}", "--tptp3-in", prob]}
    env = dict(os.environ, TPTP=root)
    t0 = time.time()
    deadline = t0 + limit
    done, procs, rss = queue.Queue(), {}, {}

    def reap(name, p):
        out = p.stdout.read()
        p.wait()
        m = re.search(r"@@memrun maxrss_kib=(\d+)", out)
        rss[name] = int(m.group(1)) if m else None
        done.put(("solved", name, re.sub(r"\n?@@memrun [^\n]*\n?", "\n", out), time.time() - t0))

    peak = {"total": 0}
    stop = threading.Event()

    def sample():
        """resident memory of every process each solver started, summed while they run together"""
        while not stop.is_set():
            tot, live = 0, list(procs.items())
            got = tree_rss([p.pid for _, p in live] + [os.getpid()])
            peak["all"] = max(peak.get("all", 0), got.get(os.getpid(), 0))
            for name, p in live:
                kib = got.get(p.pid, 0)
                peak[name] = max(peak.get(name, 0), kib)
                tot += kib
            peak["total"] = max(peak["total"], tot)
            stop.wait(0.01)

    bad = [n for n in solvers if n not in cmds]
    if bad:
        print(json.dumps({"problem": prob, "status": "Error", "error": f"unknown solver {bad[0]}"}))
        return 2

    def left():
        return max(1.0, deadline + extra + 5 - time.time())

    for name in solvers:
        try:
            p = subprocess.Popen([MEMRUN] + cmds[name], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 env=env, text=True, start_new_session=True)
        except OSError as e:   # stop what already started before giving up
            for q in procs.values():
                kill_tree(q.pid)
            print(json.dumps({"problem": prob, "status": "Error", "error": f"cannot start {name}: {e}"}))
            return 2
        procs[name] = p
        threading.Thread(target=reap, args=(name, p), daemon=True).start()
    threading.Thread(target=sample, daemon=True).start()

    def cutoff():
        """every solver stops at the solving limit in wall time (E's own limit counts CPU time)"""
        while not stop.wait(0.05):
            if time.time() >= deadline + 0.5:
                for q in list(procs.values()):
                    if q.poll() is None:
                        kill_tree(q.pid)
                return
    threading.Thread(target=cutoff, daemon=True).start()
    rec = {"problem": prob, "limit": limit, "solvers": solvers, "status": "Timeout", "winner": None,
           "found": {}, "rejected": {}}
    def verify(name, out):
        """check a native proof, or replay another prover's proof and check that"""
        pf = os.path.join(tmp, name + ".json")
        info = {}
        if name == "native":
            ok, why, pf = check(prob, root, npf, native_checker(out), left()), "native checker", npf
        else:
            try:
                proof = replay.replay(prob, root, out, HYPER, 5, deadline=max(deadline, time.time()) + extra)
                json.dump(proof, open(pf, "w"))
                ok, why = check(prob, root, pf, timeout=left()), "replay checked"
                info["replayed_steps"] = count(proof, "ext")
                info["case_splits"] = count(proof, "split")
            except replay.Bad as e:
                ok, why = False, f"replay: {e}"
            except Exception as e:   # a proof the replay cannot read is a failed replay, never a result
                ok, why = False, f"replay: {type(e).__name__}"
        done.put(("checked", name, (ok, why, pf, info), time.time() - t0))

    running, checking = len(procs), 0
    while running or checking:
        try:
            kind, name, payload, at = done.get(timeout=max(0.05, deadline + extra + 5 - time.time()))
        except queue.Empty:
            break
        if kind == "solved":
            running -= 1
            st = szs(payload)
            rec["found"][name] = [st, round(at, 3)]
            if st == "Unsatisfiable":
                checking += 1
                threading.Thread(target=verify, args=(name, payload), daemon=True).start()
            continue
        checking -= 1
        ok, why, pf, info = payload
        if not ok:
            rec["rejected"][name] = why
            continue
        rec.update(status="Unsatisfiable", winner=name, wall=round(at, 3), **info)
        steps = json.load(open(pf))
        rec["proof_steps"] = len(steps)
        rec["proof_steps_with_replays"] = size(steps)
        if outp:   # written whole or not at all
            with open(outp + ".part", "w") as f:
                json.dump(steps, f)
            os.replace(outp + ".part", outp)
        break
    for name, p in procs.items():
        if p.poll() is None:
            kill_tree(p.pid)
    time.sleep(0.05)
    for name, p in procs.items():
        try:
            p.wait(timeout=2)
        except subprocess.TimeoutExpired:
            pass
    stop.set()
    if "wall" not in rec:
        rec["wall"] = round(time.time() - t0, 3)
    # per solver: the larger of its exact peak (memrun, when it ran to the end) and the sampled peak
    each = {n: max(rss.get(n) or 0, peak.get(n, 0)) for n in procs}
    rec["rss_kib"] = each
    rec["rss_sum_kib"] = sum(each.values())          # upper bound on the memory used at once
    rec["rss_sampled_together_kib"] = peak["total"]  # the solvers, measured every 10 ms
    rec["rss_sampled_all_kib"] = peak.get("all", 0)  # the same plus this driver and the replays
    rec["rss_max_kib"] = max(each.values()) if each else None
    # a replay still running for a solver that lost: stop its prover calls and do not wait for its threads
    for kid in children(os.getpid()):
        kill_tree(kid)
    shutil.rmtree(tmp, ignore_errors=True)
    print(json.dumps(rec), flush=True)
    return 0 if rec["status"] == "Unsatisfiable" else 1


def children(pid):
    out = []
    for d in os.listdir("/proc"):
        if d.isdigit():
            try:
                if int(open(f"/proc/{d}/stat").read().rsplit(")", 1)[1].split()[1]) == pid:
                    out.append(int(d))
            except (OSError, ValueError, IndexError):
                pass
    return out


if __name__ == "__main__":
    code = main()
    sys.stderr.flush()
    os._exit(code)
