#!/usr/bin/env python3
"""Cross-check the C checker (union/cchk) against check_hyp.py on real native proofs and on tampered
copies of them.

The rule the union relies on: whenever cchk says CHECKED, check_hyp.py says CHECKED too (cchk never
accepts more). cchk may say UNKNOWN or REJECTED where Python accepts; the fast path then asks Python.
Also counted: how often the two agree exactly, and how many tampered proofs both reject.

usage: cchk_cross.py PROOF_DIR ROOT [--mutants N] [--seed S]
PROOF_DIR holds Problems_DOM_NAME.p.json files (as bench/gen_nproofs.sh writes them).
"""
import copy
import json
import os
import random
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REASON = os.path.dirname(HERE)
CCHK = os.environ.get("CCHK", os.path.join(REASON, "union", "cchk"))


def verdict(cmd):
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
    out = r.stdout.strip().splitlines()
    last = out[-1] if out else ""
    if r.returncode == 0 and "CHECKED" in last:
        return "CHECKED"
    if last.startswith("UNKNOWN"):
        return "UNKNOWN"
    return "REJECTED"


def terms_in(j, acc, path=()):
    if isinstance(j, list):
        for i, x in enumerate(j):
            terms_in(x, acc, path + (i,))
        if j and isinstance(j[0], str):
            acc.append(path)
    elif isinstance(j, dict):
        for k, v in j.items():
            terms_in(v, acc, path + (k,))
    return acc


def get(j, path):
    for p in path:
        j = j[p]
    return j


def mutate(steps, rng):
    """one small corruption of a proof"""
    s = copy.deepcopy(steps)
    kind = rng.choice(["sym", "var", "drop", "idx", "parent", "swap", "head", "dir"])
    st = rng.choice(s)
    if kind == "drop" and len(s) > 1:
        del s[rng.randrange(len(s) - 1)]
        return s, kind
    if kind == "swap" and len(s) > 2:
        i = rng.randrange(len(s) - 1)
        s[i], s[i + 1] = s[i + 1], s[i]
        return s, kind
    if kind == "idx" and isinstance(st.get("from"), list) and st["from"] and isinstance(st["from"][-1], int):
        st["from"][-1] += rng.choice([-1, 1])
        return s, kind
    if kind == "parent" and isinstance(st.get("parents"), list) and st["parents"]:
        ids = [x.get("id") for x in s]
        st["parents"][rng.randrange(len(st["parents"]))] = rng.choice(ids)
        return s, kind
    if kind == "dir" and "dir" in st:
        st["dir"] = 1 - st["dir"]
        return s, kind
    if kind == "head" and "head" in st:
        st["head"] = None if st["head"] is not None else ["$false_mut"]
        return s, kind
    paths = terms_in(st, [])
    if not paths:
        return None, kind
    t = get(st, rng.choice(paths))
    if kind == "var":
        args = [i for i in range(1, len(t)) if isinstance(t[i], str)]
        if args:
            t[rng.choice(args)] = "?" + str(rng.randrange(6))
            return s, kind
    t[0] = t[0] + "_x" if rng.random() < 0.5 else rng.choice(["=", "a", "f", "p"])
    return s, "sym"


def main():
    pdir, root = sys.argv[1], sys.argv[2]
    nm = int(sys.argv[sys.argv.index("--mutants") + 1]) if "--mutants" in sys.argv else 5
    rng = random.Random(int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 1)
    stats = {"proofs": 0, "agree": 0, "c_unknown": 0, "c_rejects_python_accepts": 0,
             "mutants": 0, "mutants_agree": 0, "mutants_both_reject": 0, "UNSOUND": 0}
    unsound = []
    with tempfile.TemporaryDirectory() as d:
        for f in sorted(os.listdir(pdir)):
            if not f.endswith(".p.json") or not os.path.getsize(os.path.join(pdir, f)):
                continue
            rel = f[:-5].replace("_", "/", 2)
            prob = os.path.join(root, rel)
            pf = os.path.join(pdir, f)
            try:
                steps = json.load(open(pf))
            except ValueError:
                continue
            todo = [(pf, "orig")]
            for k in range(nm):
                m, kind = mutate(steps, rng)
                if m is None:
                    continue
                mp = os.path.join(d, f"m{k}.json")
                json.dump(m, open(mp, "w"))
                todo.append((mp, kind))
            for path, kind in todo:
                c = verdict([CCHK, prob, path, "--root", root])
                py = verdict([sys.executable, os.path.join(REASON, "check_hyp.py"), prob, path, "--root", root])
                orig = kind == "orig"
                stats["proofs" if orig else "mutants"] += 1
                if c == py:
                    stats["agree" if orig else "mutants_agree"] += 1
                if c == "UNKNOWN" and orig:
                    stats["c_unknown"] += 1
                if c == "REJECTED" and py == "CHECKED" and orig:
                    stats["c_rejects_python_accepts"] += 1
                if not orig and c != "CHECKED" and py != "CHECKED":
                    stats["mutants_both_reject"] += 1
                if c == "CHECKED" and py != "CHECKED":
                    stats["UNSOUND"] += 1
                    unsound.append((rel, kind))
    print(json.dumps(stats))
    for u in unsound:
        print("UNSOUND", *u)
    return 1 if unsound else 0


if __name__ == "__main__":
    sys.exit(main())
