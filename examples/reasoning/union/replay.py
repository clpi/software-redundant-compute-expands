"""Turn a Vampire or E refutation into a proof that check_hyp.py checks.

Every clause of the other prover's proof that is a variant of a problem clause becomes an input step.
Every other clause over the problem's symbols becomes an "ext" step: the native prover refutes the
clause's nearest such ancestors together with the clause's negation (its variables replaced by fresh
constants), and that refutation is carried in the step, where the checker replays it. Clauses with the
other prover's own symbols (splitting names) are skipped and their ancestors stand in for them; an
equality proxy atom is read as an equation. Nothing from the other prover is trusted: if a step cannot
be refuted natively, the replay fails.

usage: replay.py PROBLEM.p ROOT PROVER_OUTPUT OUT.json [--hyper PATH] [--step-limit S]
"""
import concurrent.futures
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from check_hyp import read_problem, clause_variant, unify, subst, rename  # noqa: E402


# prover calls at once while replaying; the default stays within the portfolio's three cores
JOBS = int(os.environ.get("REPLAY_JOBS", min(3, os.cpu_count() or 1)))

# a replayed step is refuted from its own parents alone: no learned lemmas or hints
CLEAN_ENV = {k: v for k, v in os.environ.items() if k not in ("HYPER_LIB", "HYPER_HINTS")}


class Bad(Exception):
    pass


def lex(s):
    toks = re.findall(r"\"[^\"]*\"|'[^']*'|\$?[A-Za-z0-9_]+|!=|[()\[\],|~=!:]|\+\+|--", s)
    out, i = [], 0
    while i < len(toks):   # drop "! [X0,X1] :" binders: free variables are universal anyway
        if toks[i] == "!" and i + 1 < len(toks) and toks[i + 1] == "[":
            if "]" not in toks[i:]:
                raise Bad("a quantifier without the end of its variable list")
            j = toks.index("]", i)
            if j + 1 < len(toks) and toks[j + 1] == ":":
                i = j + 2
                continue
        out.append(toks[i])
        i += 1
    return out


def parse_term(toks, i, vs):
    t = toks[i]
    if t in "()[],|~=" or t in ("!=", "++", "--"):
        raise Bad(f"unexpected {t}")
    i += 1
    if t[0].isupper() or t[0] == "_":
        if t not in vs:
            vs[t] = len(vs)
        return ("?", vs[t]), i
    args = []
    if i < len(toks) and toks[i] == "(":
        i += 1
        while True:
            a, i = parse_term(toks, i, vs)
            args.append(a)
            if toks[i] == ",":
                i += 1
                continue
            if toks[i] == ")":
                i += 1
                break
            raise Bad("bad argument list")
    return (t,) + tuple(args), i


def drop_groups(toks):
    """remove grouping parentheses, keeping those that hold a function's or predicate's arguments"""
    keep, stack = [True] * len(toks), []
    for k, t in enumerate(toks):
        if t == "(":
            arg = k > 0 and re.match(r"\$?[A-Za-z0-9_]+$|'[^']*'$|\"[^\"]*\"$", toks[k - 1]) is not None
            stack.append((k, arg))
        elif t == ")" and stack:
            j, arg = stack.pop()
            if not arg:
                keep[j] = keep[k] = False
    return [t for t, kp in zip(toks, keep) if kp]


def closes(toks):
    """index of the parenthesis that closes toks[0]"""
    d = 0
    for k, t in enumerate(toks):
        d += (t == "(") - (t == ")")
        if d == 0:
            return k
    return -1


def parse_literal(toks, i, vs):
    neg = False
    while i < len(toks) and toks[i] in ("~", "++", "--"):
        neg ^= toks[i] in ("~", "--")
        i += 1
    if toks[i] == "(":   # a parenthesized literal, as in ~(a = b)
        k = i + closes(toks[i:])
        (n2, a), j = parse_literal(toks[:k], i + 1, vs)
        if j != k:
            raise Bad("bad parenthesized literal")
        return (neg ^ n2, a), k + 1
    a, i = parse_term(toks, i, vs)
    if i < len(toks) and toks[i] in ("=", "!="):
        op = toks[i]
        b, i = parse_term(toks, i + 1, vs)
        a = ("=", a, b)
        neg ^= op == "!="
    if a[0] == "equal" and len(a) == 3:
        a = ("=", a[1], a[2])
    if re.match(r"sQ\d+_eqProxy$", a[0]) and len(a) == 3:
        a = ("=", a[1], a[2])
    return (neg, a), i


def parse_clause(text):
    """a clause as a list of (negated, atom); None for $false or []"""
    text = text.strip()
    if text in ("$false", "[]", "()"):
        return []
    toks = drop_groups([t for t in lex(text) if t not in ("[", "]")])
    if toks in (["$false"], []):
        return []
    vs, lits, i = {}, [], 0
    while i < len(toks):
        lit, i = parse_literal(toks, i, vs)
        if lit[1] != ("$false",):
            lits.append(lit)
        if i < len(toks):
            if toks[i] not in ("|", ","):
                raise Bad(f"unexpected {toks[i]}")
            i += 1
    return lits


def horn(lits):
    pos = [a for n, a in lits if not n]
    if len(pos) > 1:
        raise Bad("not a Horn clause")
    return (pos[0] if pos else None, [a for n, a in lits if n])


def parse_e(out):
    """E's PCL proof object: id : role : clause : derivation"""
    steps = []
    body = out.split("SZS output start", 1)[1].split("SZS output end", 1)[0]
    for line in body.splitlines()[1:]:
        m = re.match(r"\s*(\d+)\s*:\s*\w*\s*:\s*(.*?)\s*:\s*(.*)$", line)
        if not m:
            continue
        sid, cl, der = int(m.group(1)), m.group(2), m.group(3)
        name = None
        mi = re.match(r"initial\(\"[^\"]*\",\s*([^)]+)\)", der)
        if mi:
            name, parents = mi.group(1).strip(), []
        else:
            parents = [int(x) for x in re.findall(r"(?<![\w\"])(\d+)(?![\w\"])", re.sub(r"\"[^\"]*\"|'[^']*'", "", der))]
        steps.append((sid, cl, parents, name))
    return steps


def tptp_entries(body):
    """(name, role, formula, annotation) of each fof/cnf entry"""
    out, i = [], 0
    for m in re.finditer(r"^(?:fof|cnf)\(", body, re.M):
        j, d, q = m.end(), 1, None
        while j < len(body) and d:
            c = body[j]
            if q:
                q = None if c == q else q
            elif c in "'\"":
                q = c
            else:
                d += (c == "(") - (c == ")")
            j += 1
        parts, d, cur, q = [], 0, "", None
        for c in body[m.end():j - 1]:
            if q:
                q = None if c == q else q
            elif c in "'\"":
                q = c
            elif c in "([":
                d += 1
            elif c in ")]":
                d -= 1
            if c == "," and d == 0 and q is None and len(parts) < 3:
                parts.append(cur.strip())
                cur = ""
            else:
                cur += c
        parts.append(cur.strip())
        if len(parts) == 4:
            out.append(tuple(parts))
    return out


def parse_vampire_tptp(out):
    """Vampire's TPTP proof. Definitions it introduces (sF names) are returned for unfolding."""
    body = out.split("SZS output start", 1)[1].split("SZS output end", 1)[0]
    steps, defs = [], {}
    for name, role, form, ann in tptp_entries(body):
        sid = name
        mf = re.match(r"file\([^,]*,\s*'?([^')]+)'?\)", ann)
        if mf:
            steps.append((sid, form, [], mf.group(1).strip()))
            continue
        if ann.startswith("introduced(definition") and "function_definition" in ann:
            try:
                lits = parse_clause(form)
                (n, a), = lits
                if not n and a[0] == "=" and a[1][0].startswith("sF") and all(x[0] == "?" for x in a[1][1:]):
                    defs[a[1][0]] = ([x[1] for x in a[1][1:]], a[2])
            except (Bad, IndexError, ValueError):
                pass
            steps.append((sid, form, [], None))
            continue
        mi = re.search(r"\[([^\[\]]*)\]\)\s*$", ann)
        parents = re.findall(r"\bf\d+\b", mi.group(1)) if mi else []
        steps.append((sid, form, parents, None))
    return steps, defs


def unfold(t, defs, depth=0):
    if t[0] == "?":
        return t
    t = (t[0],) + tuple(unfold(a, defs, depth) for a in t[1:])
    if t[0] in defs and depth < 64:
        vs, body = defs[t[0]]
        if len(vs) == len(t) - 1:
            sub = dict(zip(vs, t[1:]))
            return unfold(inst(body, sub), defs, depth + 1)
    return t


def inst(t, sub):
    if t[0] == "?":
        return sub.get(t[1], t)
    return (t[0],) + tuple(inst(a, sub) for a in t[1:])


def parse_vampire(out):
    """Vampire's proof: N. clause [rule parents]"""
    steps = []
    for line in out.splitlines():
        m = re.match(r"(\d+)\. (.*) \[([a-z_ ]+?)(?: ([\d,]+))?(?: [^\]]*)?\]$", line.strip())
        if not m:
            continue
        sid, cl, rule, ps = int(m.group(1)), m.group(2), m.group(3), m.group(4)
        parents = [int(x) for x in ps.split(",")] if ps else []
        name = None
        mi = re.search(r"\[input (\w+)", line)
        if rule == "input" and mi:
            name = mi.group(1)
        steps.append((sid, cl, parents, name))
    return steps


def to_json(t):
    return f"?{t[1]}" if t[0] == "?" else [t[0]] + [to_json(a) for a in t[1:]]


def tptp_term(t, sk=None):
    if t[0] == "?":
        return sk[t[1]] if sk else f"X{t[1]}"
    if t[0] == "=":
        return f"{tptp_term(t[1], sk)} = {tptp_term(t[2], sk)}"
    return t[0] + ("(" + ",".join(tptp_term(a, sk) for a in t[1:]) + ")" if len(t) > 1 else "")


def tptp_clause(h, b, sk=None):
    lits = ([tptp_term(h, sk)] if h is not None else []) + [neg_lit(a, sk) for a in b]
    return " | ".join(lits) if lits else "$false"


def neg_lit(a, sk=None):
    if a[0] == "=":
        return f"{tptp_term(a[1], sk)} != {tptp_term(a[2], sk)}"
    return "~" + tptp_term(a, sk)


def symbols(t, acc):
    if t[0] != "?":
        acc.add(t[0])
        for a in t[1:]:
            symbols(a, acc)
    return acc


def replay(prob, root, out_text, hyper, step_limit, deadline=None):
    if "avatar_split_clause" in out_text or "avatar_component_clause" in out_text:
        return replay_avatar(prob, root, out_text, hyper, step_limit, deadline)
    cls = read_problem(prob, root)
    psyms = set()
    for h, b in cls.values():
        for t in ([h] if h is not None else []) + list(b):
            symbols(t, psyms)
    psyms.add("=")
    defs = {}
    if re.search(r"^\s*\d+ : ", out_text, re.M):
        raw = parse_e(out_text)
    elif re.search(r"^(?:fof|cnf)\(", out_text, re.M):
        raw, defs = parse_vampire_tptp(out_text)
    else:
        raw = parse_vampire(out_text)
    if not raw:
        raise Bad("no proof found in the output")
    clean, anc, proof, jobs = {}, {}, [], []
    for sid, text, parents, name in raw:
        try:
            lits = parse_clause(text)
            if defs:   # a definition's name stands for its body: unfold every clause
                lits = [(n, unfold(a, defs)) for n, a in lits]
                if any(not n and a[0] == "=" and a[1] == a[2] for n, a in lits):
                    anc[sid] = []   # a tautology needs no parent
                    continue
            cl = horn(lits)
            syms = set()
            for t in ([cl[0]] if cl[0] is not None else []) + list(cl[1]):
                symbols(t, syms)
            ok = syms <= psyms
        except (Bad, IndexError):
            ok, cl = False, None
        if not ok:   # the other prover's own device: its clean ancestors stand in for it
            anc[sid] = sorted({a for p in parents for a in anc.get(p, [])})
            continue
        src = None
        if name in cls and clause_variant(cl, cls[name]):
            src = name
        else:
            src = next((n for n, c in cls.items() if clause_variant(cl, c)), None)
        if src is not None:
            proof.append({"id": sid, "head": to_json(cl[0]) if cl[0] is not None else None,
                          "body": [to_json(a) for a in cl[1]], "input": src})
        else:
            frm = sorted({a for p in parents for a in anc.get(p, [])})
            same = next((f for f in frm if clause_variant(cl, clean[f])), None)
            if same is not None:   # a restatement of a parent
                anc[sid] = [same]
                continue
            # every clause is known in advance, so the steps are replayed side by side below
            jobs.append((len(proof), sid, cl, frm, {f: clean[f] for f in frm}))
            proof.append(None)
        clean[sid] = cl
        anc[sid] = [sid]
    if not proof or (proof[-1] is not None and (proof[-1]["head"] is not None or proof[-1]["body"])) \
            or (proof[-1] is None and (jobs[-1][2][0] is not None or jobs[-1][2][1])):
        raise Bad("the proof does not end in the empty clause")

    def run(job):
        k, sid, cl, frm, par = job
        lim = step_limit
        if deadline is not None:
            lim = deadline - time.time()   # a hard step may use all the time left
            if lim < 0.05:
                raise Bad("out of time")
        return k, ext_step(sid, cl, frm, par, hyper, lim)
    with concurrent.futures.ThreadPoolExecutor(max_workers=JOBS) as pool:
        futs = [pool.submit(run, j) for j in jobs]
        try:
            for f in concurrent.futures.as_completed(futs):
                k, st = f.result()
                proof[k] = st
        except Bad:
            for f in futs:
                f.cancel()
            raise
    return proof


def positions(t, path=()):
    """non-variable argument positions of an atom or term, as paths of argument numbers"""
    if t[0] == "?":
        return
    if path:
        yield path, t
    for i, a in enumerate(t[1:]):
        yield from positions(a, path + (i,))


def one_step(cl, frm, par):
    """every clause one inference away from the parents, with the step that makes it: resolution of a
    head with a body literal, superposition of an equation head into any non-variable position (also
    simultaneous), equality resolution. Each comes with its unifier, so the checker repeats it with no
    search. Yields (clause, step-without-id)."""
    for c in frm:
        hc, bc = par[c]
        for k, a in enumerate(bc):
            if a[0] == "=":
                sb = unify(a[1], a[2], {})
                if sb is not None:
                    yield (subst(hc, sb) if hc is not None else None, [subst(x, sb) for q, x in enumerate(bc) if q != k]), \
                        {"rule": "eqres", "from": [c, k]}
    for f in frm:
        hf, bf = par[f]
        if hf is None:
            continue
        for i in frm:
            hi, bi = par[i]
            for k, lit in enumerate(bi):
                for h in [hf] + ([("=", hf[2], hf[1])] if hf[0] == "=" else []):
                    sb = unify(rename(h, "i"), rename(lit, "j"), {})
                    if sb is None:
                        continue
                    yield (subst(rename(hi, "j"), sb) if hi is not None else None,
                           [subst(rename(x, "j"), sb) for q, x in enumerate(bi) if q != k] + [subst(rename(x, "i"), sb) for x in bf]), \
                        {"from": [f, i, k]}
            if hf[0] != "=":
                continue
            for d in (0, 1):
                lhs, rhs = hf[1 + d], hf[2 - d]
                for slot in [-1] + list(range(len(bi))):
                    target = hi if slot == -1 else bi[slot]
                    if target is None:
                        continue
                    for path, sub in list(positions(target)):
                        sb = unify(rename(lhs, "f"), rename(sub, "i"), {})
                        if sb is None:
                            continue

                        def put(t, p, x):
                            if not p:
                                return x
                            return t[:1 + p[0]] + (put(t[1 + p[0]], p[1:], x),) + t[2 + p[0]:]
                        newlit = put(rename(target, "i"), list(path), rename(rhs, "f"))
                        head = subst(newlit, sb) if slot == -1 else (subst(rename(hi, "i"), sb) if hi is not None else None)
                        body = [subst(newlit if q == slot else rename(x, "i"), sb) for q, x in enumerate(bi)] + [subst(rename(x, "f"), sb) for x in bf]
                        step = {"rule": "sup", "from": [f, i, slot], "dir": d, "path": list(path)}
                        yield (head, body), step
                        u, v = subst(rename(sub, "i"), sb), subst(rename(rhs, "f"), sb)

                        def rall(t):
                            if t == u:
                                return v
                            if t[0] == "?":
                                return t
                            return t[:1] + tuple(rall(a) for a in t[1:])
                        sh = rall(head) if head is not None else None
                        sbody = [rall(a) for a in body[:len(bi)]] + body[len(bi):]
                        if (sh, sbody) != (head, body):
                            yield (sh, sbody), dict(step, sim=True)


def norm(c):
    """the clause with its variables numbered 0, 1, ... (inferences leave renamed variables behind)"""
    m = {}

    def go(t):
        if t[0] == "?":
            return ("?", m.setdefault(t[1], len(m)))
        return (t[0],) + tuple(go(a) for a in t[1:])
    return (go(c[0]) if c[0] is not None else None, [go(a) for a in c[1]])


DIRECT_BUDGET = float(os.environ.get("REPLAY_DIRECT_MS", "4")) / 1000   # past this, the prover's search


def direct_step(sid, cl, frm, par, budget=3000):
    """the clause from its parents by one inference, or by a chain of up to three, found by trying each
    named literal and position (no prover search). A step the checker repeats directly, or None."""
    if not frm or len(frm) > 6 or DIRECT_BUDGET <= 0:
        return None
    goal_len = len(cl[1])
    seen = 0
    stop = time.perf_counter() + DIRECT_BUDGET
    for got, st in one_step(cl, frm, par):
        seen += 1
        if not seen & 15 and time.perf_counter() > stop:
            return None
        if clause_variant(cl, got):
            return dict(st, id=sid, head=to_json(cl[0]) if cl[0] is not None else None, body=[to_json(a) for a in cl[1]])
        if seen > budget:
            return None
    # a chain: rewrite steps one after another (E's rw/pm chains name every equation as a parent)
    frontier = [((), dict(par), list(frm))]
    for depth in range(2):
        nxt = []
        for chain, p2, f2 in frontier:
            for got, st in one_step(None, f2, p2):
                seen += 1
                if seen > budget or (not seen & 15 and time.perf_counter() > stop):
                    return None
                if len(got[1]) > goal_len + 2:
                    continue
                nid = f"{sid}~{len(chain)}"
                got = norm(got)
                step = dict(st, id=nid, head=to_json(got[0]) if got[0] is not None else None, body=[to_json(a) for a in got[1]])
                c2 = chain + (step,)
                p3 = dict(p2)
                p3[nid] = got
                for got2, st2 in one_step(None, [nid] + f2, p3):
                    seen += 1
                    if seen > budget or (not seen & 15 and time.perf_counter() > stop):
                        return None
                    if clause_variant(cl, got2):
                        last = dict(st2, id=f"{sid}~{len(c2)}", head=to_json(cl[0]) if cl[0] is not None else None,
                                    body=[to_json(a) for a in cl[1]])
                        return {"id": sid, "head": last["head"], "body": last["body"], "rule": "chain",
                                "from": list(frm), "chain": list(c2) + [last]}
                nxt.append((c2, p3, [nid] + f2))
        frontier = nxt[:40]
    return None


def ext_step(sid, cl, frm, clean, hyper, step_limit):
    d = direct_step(sid, cl, frm, clean)
    if d is not None:
        return d
    h, b = cl
    vs = set()
    for t in ([h] if h is not None else []) + list(b):
        vs |= {x[1] for x in walk_vars(t)}
    taken = set()
    for c in [cl] + [clean[f] for f in frm]:
        for t in ([c[0]] if c[0] is not None else []) + list(c[1]):
            symbols(t, taken)
    names = (f"$sk{k}" for k in range(1 << 30) if f"$sk{k}" not in taken)
    sk = {v: next(names) for v in sorted(vs)}
    lines = [f"cnf(xp{k},axiom, {tptp_clause(*clean[f])})." for k, f in enumerate(frm)]
    lines += [f"cnf(xnb{i},axiom, {tptp_term(a, sk)})." for i, a in enumerate(b)]
    if h is not None:
        lines.append(f"cnf(xnh,negated_conjecture, {neg_lit(h, sk)}).")
    with tempfile.TemporaryDirectory() as d:
        pp, pj = os.path.join(d, "step.p"), os.path.join(d, "step.json")
        open(pp, "w").write("\n".join(lines) + "\n")
        # most steps are one inference: the plain engine finds them at once; the full schedule is the fallback
        t0, ok = time.time(), False
        for extra, cap in ((["--single"], 0.2), (["--single", "--res"], 0.5), ([], None)):
            rest = step_limit - (time.time() - t0)
            lim = rest if cap is None else min(cap, rest)
            if lim < 0.02:
                break
            out = run_bounded([hyper, pp, "--root", d, "--limit", f"{lim:.2f}", "--proof-json", pj] + extra, lim + 1)
            if out is not None and "status Unsatisfiable" in out and os.path.exists(pj):
                ok = True
                break
        if not ok:
            raise Bad(f"step {sid}: no native refutation")
        sub = json.load(open(pj))
    return {"id": sid, "head": to_json(h) if h is not None else None, "body": [to_json(a) for a in b],
            "rule": "ext", "from": frm, "sk": {str(v): c for v, c in sk.items()}, "sub": sub}


def run_bounded(cmd, wall):
    """stdout of cmd, or None if it ran past wall seconds (then it and anything it forked are killed)"""
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, env=CLEAN_ENV,
                         start_new_session=True)
    try:
        out, _ = p.communicate(timeout=wall)
        return out
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.communicate()
        return None


def walk_vars(t):
    if t[0] == "?":
        yield t
    else:
        for a in t[1:]:
            yield from walk_vars(a)


def main():
    a = sys.argv[1:]
    prob, root, outf, pj = a[:4]
    hyper = a[a.index("--hyper") + 1] if "--hyper" in a else os.path.join(os.path.dirname(HERE), "native", "hyper")
    lim = float(a[a.index("--step-limit") + 1]) if "--step-limit" in a else 5
    try:
        proof = replay(prob, root, open(outf).read(), hyper, lim)
    except Bad as e:
        print(f"REPLAY FAILED: {e}")
        return 1
    json.dump(proof, open(pj, "w"))
    print(f"REPLAYED {len(proof)} steps, {sum(1 for s in proof if s.get('rule') == 'ext')} replayed natively")
    return 0




# ---------------- Vampire proofs with AVATAR case splitting

SPL = re.compile(r"spl\d+_\d+$")


class Avatar:
    """A Vampire AVATAR proof as case analysis the checker accepts.

    Each Vampire clause is C under a set A of assumptions; it prints as C | ~a for each a in A. An
    assumption is a component of some split clause (a part of a clause that shares no variable with the
    rest), named by a propositional symbol. The translation searches the cases: in a branch, a set T of
    assumed components; when some clause derived under assumptions within T is empty, the branch is
    closed by replaying that derivation (each step an "ext" step, assumed components as clauses); else
    a split clause whose guard is within T is split with a "split" step, one branch per component."""

    def __init__(self, prob, root, out_text, hyper, step_limit, deadline):
        self.cls = read_problem(prob, root)
        self.psyms = {"="}
        for h, b in self.cls.values():
            for t in ([h] if h is not None else []) + list(b):
                symbols(t, self.psyms)
        self.hyper, self.step_limit, self.deadline = hyper, step_limit, deadline
        body = out_text.split("SZS output start", 1)[1].split("SZS output end", 1)[0]
        self.order, self.ent, self.defs = [], {}, {}
        self.comp, self.splits, self.contra = {}, [], []
        raw = tptp_entries(body)
        for name, role, form, ann in raw:   # definitions first: clauses may cite them before they appear
            if ann.startswith("introduced(definition") and "function_definition" in ann:
                (n, a), = parse_clause(form)
                if not n and a[0] == "=" and a[1][0].startswith("sF") and all(x[0] == "?" for x in a[1][1:]):
                    self.defs[a[1][0]] = ([x[1] for x in a[1][1:]], a[2])
        avdef = {}
        for name, role, form, ann in raw:
            if ann.startswith("introduced(") and not ann.startswith("introduced(theory"):
                self.ent[name] = {"kind": "def"}
                if "avatar_definition" in ann and "<=>" in form:
                    f = form.strip()
                    while f.startswith("(") and f.endswith(")") and closes(list(f)) == len(f) - 1:
                        f = f[1:-1].strip()
                    lhs, rhs = f.split("<=>", 1)
                    avdef[lhs.strip()] = rhs.strip()
                continue
            mf = re.match(r"file\([^,]*,\s*'?([^')]+)'?\)", ann)
            mi = re.match(r"inference\((\w+)", ann)
            rule = mi.group(1) if mi else ("input" if mf else "?")
            mp = re.search(r"\[([^\[\]]*)\]\)\s*$", ann)
            parents = re.findall(r"\b[fs]\d+\b", mp.group(1)) if mp and not mf else []
            if rule in ("avatar_sat_refutation", "rat", "sat_conversion"):
                self.ent[name] = {"kind": "sat"}
                continue
            lits = parse_clause(form)
            A, clean = set(), []
            for n, a in lits:
                if len(a) == 1 and SPL.match(a[0]):
                    A.add(("+" if n else "-") + a[0])
                else:
                    clean.append((n, unfold(a, self.defs) if self.defs else a))
            e = {"kind": "clause", "rule": rule, "A": frozenset(A), "parents": parents, "input": mf.group(1).strip() if mf else None}
            if rule == "avatar_split_clause":
                src = next(p for p in parents if self.ent.get(p, {}).get("kind") == "clause")
                # the split clause is the source's guard (its assumptions, negated) or one of the cases;
                # read as an assumption, each case literal comes out negated
                comps = [neg(a) for a in A if a not in self.ent[src]["A"]]
                self.splits.append({"src": src, "guard": self.ent[src]["A"], "comps": comps})
                self.ent[name] = {"kind": "split"}
                continue
            if rule == "avatar_contradiction_clause":
                self.ent[name] = {"kind": "sat"}
                continue
            if any(not n and a[0] == "=" and a[1] == a[2] for n, a in clean):
                e["kind"] = "taut"
            else:
                syms = set()
                for n, a in clean:
                    symbols(a, syms)
                if not syms <= self.psyms:
                    raise Bad(f"clause {name} has a symbol of the other prover's own")
                e["cl"] = horn(clean)
            if rule == "avatar_component_clause":
                (a,) = e["A"]
                self.comp[a] = name
            self.ent[name] = e
            self.order.append(name)
        # a case no proof clause states: its clause from the definition of its name
        for sp in self.splits:
            for a in sp["comps"]:
                if a in self.comp or a[1:] not in avdef:
                    continue
                f = [(n, unfold(x, self.defs) if self.defs else x) for n, x in parse_clause(avdef[a[1:]])]
                if a[0] == "-":
                    if len(f) != 1 or vars_in(f[0][1], set()):
                        continue
                    f = [(not f[0][0], f[0][1])]
                name = "case" + a
                self.ent[name] = {"kind": "clause", "rule": "avatar_component_clause", "A": frozenset([a]),
                                  "parents": [], "input": None, "cl": horn(f)}
                self.comp[a] = name
                self.order.append(name)
        for sp in self.splits:
            if any(a not in self.comp for a in sp["comps"]):
                raise Bad("a case has no clause")
        self.cache, self.nodes = {}, 0

    def emit(self, lv, e):
        """step id of entry e at level lv (emitting its derivation if needed), or None for a tautology"""
        if e in lv["ids"]:
            return lv["ids"][e]
        x = self.ent.get(e, {})
        if x.get("kind") == "taut" or x.get("kind") == "def":
            return None
        if x.get("kind") != "clause" or not x["A"] <= lv["T"]:
            raise Bad(f"clause {e} is not available in this case")
        h, b = x["cl"]
        st = {"id": e, "head": to_json(h) if h is not None else None, "body": [to_json(a) for a in b]}
        if e in lv["ctx"]:   # passed in from the enclosing case, as that case wrote it
            st["input"], c = lv["ctx"][e]
            st.update(head=to_json(c[0]) if c[0] is not None else None, body=[to_json(a) for a in c[1]])
            lv["steps"].append(st)
            lv["ids"][e] = e
            lv["cl"][e] = c
            return e
        elif x["rule"] == "avatar_component_clause" and lv["new"] is not None and self.comp.get(lv["new"]) == e:
            st["input"] = "xd"
            h, b = lv["xd"]   # the part as the split clause writes it
            st.update(head=to_json(h) if h is not None else None, body=[to_json(a) for a in b])
            lv["steps"].append(st)
            lv["ids"][e] = e
            lv["cl"][e] = lv["xd"]
            return e
        elif x["input"] is not None:
            if lv["top"] and x["input"] in self.cls and clause_variant(x["cl"], self.cls[x["input"]]):
                st["input"] = x["input"]
            elif lv["top"]:
                src = next((n for n, c in self.cls.items() if clause_variant(x["cl"], c)), None)
                if src is None:
                    raise Bad(f"input {e} is no problem clause")
                st["input"] = src
            else:
                raise Bad(f"input {e} was not passed into this case")
        else:
            frm = []
            for p in x["parents"]:
                i = self.emit(lv, p)
                if i is not None and i not in frm:
                    frm.append(i)
            same = next((f for f in frm if clause_variant(x["cl"], lv["cl"][f])), None)
            if same is not None:
                lv["ids"][e] = same
                return same
            key = (e, tuple((f, lv["cl"][f][0], tuple(lv["cl"][f][1])) for f in frm))   # the same ids can stand for differently written clauses
            if key not in self.cache:
                lim = self.step_limit
                if self.deadline is not None:
                    lim = self.deadline - time.time()
                    if lim < 0.05:
                        raise Bad("out of time")
                clean = {f: lv["cl"][f] for f in frm}
                self.cache[key] = ext_step(e, x["cl"], frm, clean, self.hyper, lim)
            st = dict(self.cache[key])
        lv["steps"].append(st)
        lv["ids"][e] = e
        lv["cl"][e] = x["cl"]
        return e

    def build(self, T, ctx, new, top=False, xd=None):
        self.nodes += 1
        if self.nodes > 4000:
            raise Bad("too many cases")
        lv = {"T": set(T), "ctx": ctx, "new": new, "top": top, "ids": {}, "cl": {}, "steps": [], "xd": xd}
        if new is not None:
            self.emit(lv, self.comp[new])
        for e in ctx:
            if e in self.ent:
                self.emit(lv, e)
        while True:
            # one-component splits add their component without a case
            grew = False
            for sp in self.splits:
                if len(sp["comps"]) == 1 and sp["guard"] <= lv["T"] and sp["comps"][0] not in lv["T"]:
                    a = sp["comps"][0]
                    i = self.emit(lv, sp["src"])
                    lv["T"].add(a)
                    if a in self.comp:
                        lv["ids"][self.comp[a]] = i
                    grew = True
            if not grew:
                break
        T = lv["T"]
        # a clause derived empty under assumptions within T closes the case
        for e in self.order:
            x = self.ent[e]
            if x.get("kind") == "clause" and x["A"] <= T and x["cl"] == (None, []):
                if top or e not in ctx:
                    self.emit(lv, e)
                    return self.finish(lv, e)
        for a in T:   # a component and its complement
            if neg(a) in T and a in self.comp and neg(a) in self.comp:
                i, j = self.emit(lv, self.comp[a]), self.emit(lv, self.comp[neg(a)])
                lv["steps"].append(ext_step("contra", (None, []), [i, j], {i: lv["cl"][i], j: lv["cl"][j]}, self.hyper, self.step_limit))
                return lv["steps"]
        cands = [sp for sp in self.splits if len(sp["comps"]) > 1 and sp["guard"] <= T and not any(a in T for a in sp["comps"])]
        if cands:
            sp = min(cands, key=lambda s: len(s["comps"]))
            src = self.emit(lv, sp["src"])
        else:
            # a named ground literal holds or fails: split L <- L, preferring a literal whose one case
            # closes at once
            ems = [a for a in self.comp if a[0] == "+" and neg(a) in self.comp and a not in T and neg(a) not in T
                   and self.ground_pair(a)]
            if not ems:
                raise Bad("the cases do not close")

            def closes_one(a):
                return any(x.get("kind") == "clause" and x["cl"] == (None, []) and (x["A"] - T) in ({a}, {neg(a)})
                           for x in self.ent.values())
            a = max(ems, key=closes_one)
            atom = self.ground_pair(a)
            key = ("em", a)
            if key not in self.cache:
                self.cache[key] = ext_step("em_" + a[1:], (atom, [atom]), [], {}, self.hyper, self.step_limit)
            st = dict(self.cache[key])
            lv["steps"].append(st)
            lv["ids"][st["id"]] = st["id"]
            lv["cl"][st["id"]] = (atom, [atom])
            src = st["id"]
            pos_first = self.ent[self.comp[a]]["cl"][0] is not None
            sp = {"comps": [a, neg(a)] if pos_first else [neg(a), a]}
        if top:   # pass every problem clause the proof uses into the cases
            for e in self.order:
                if self.ent[e].get("input") is not None and not self.ent[e]["A"]:
                    self.emit(lv, e)
        for e in self.order:   # and every clause available here, so the cases need not derive it again
            x = self.ent[e]
            if x.get("kind") == "clause" and x["A"] <= T and x["cl"] != (None, []) and x["rule"] != "avatar_component_clause":
                try:
                    self.emit(lv, e)
                except Bad:
                    pass
        frm = [s["id"] for s in lv["steps"]]
        pos = {i: k for k, i in enumerate(frm)}
        ctx2 = {e: (f"xp{pos[i]}", lv["cl"][i]) for e, i in lv["ids"].items() if i in pos}
        parts = self.partition(lv["cl"][src], [self.ent[self.comp[a]]["cl"] for a in sp["comps"]])
        S = lv["cl"][src]
        lits = ([(False, S[0])] if S[0] is not None else []) + [(True, x) for x in S[1]]
        subs = [self.build(T | {a}, ctx2, a, xd=sub_clause(lits, part)) for a, part in zip(sp["comps"], parts)]
        lv["steps"].append({"id": "split", "head": None, "body": [], "rule": "split", "from": frm,
                            "split": frm.index(src), "parts": parts, "subs": subs})
        return lv["steps"]

    def ground_pair(self, a):
        """the atom L when the components of a and its complement are the ground literals L and not L"""
        c1, c2 = self.ent[self.comp[a]]["cl"], self.ent[self.comp[neg(a)]]["cl"]
        for p, n in ((c1, c2), (c2, c1)):
            if p[0] is not None and not p[1] and n[0] is None and len(n[1]) == 1 and n[1][0] == p[0] \
                    and not vars_in(p[0], set()):
                return p[0]
        return None

    def finish(self, lv, e):
        i = lv["ids"][e]
        k = next(n for n, s in enumerate(lv["steps"]) if s["id"] == i)
        return lv["steps"][:k + 1]   # the empty clause may be an earlier step: the case ends there

    @staticmethod
    def partition(S, comps):
        h, b = S
        lits = ([(False, h)] if h is not None else []) + [(True, a) for a in b]
        groups = []   # literals connected by shared variables
        for i, (sg, a) in enumerate(lits):
            vs = vars_in(a, set())
            # literals sharing a variable, or written twice, belong together
            hit = [g for g in groups if g[1] & vs or any(lits[j] == (sg, a) for j in g[0])]
            g = ([i], set(vs))
            for o in hit:
                g[0].extend(o[0])
                g[1].update(o[1])
                groups.remove(o)
            groups.append(g)
        parts, used = [], set()
        for d in comps:
            best = None
            # a component is a union of connected groups; try single groups, then the rest together
            for k, (idx, _) in enumerate(groups):
                if k not in used and sym_variant(sub_clause(lits, idx), d):
                    best = [k]
                    break
            if best is None:
                rest = [k for k in range(len(groups)) if k not in used]
                idx = sorted(i for k in rest for i in groups[k][0])
                if rest and sym_variant(sub_clause(lits, idx), d):
                    best = rest
            if best is None:
                raise Bad("a component is not part of its split clause")
            used.update(best)
            parts.append(sorted(i for k in best for i in groups[k][0]))
        if len(used) != len(groups):
            raise Bad("the components do not cover the split clause")
        return parts


def sym_variant(c, d):
    """variants, an equation read either way round"""
    h, b = c
    eqs = ([-1] if h is not None and h[0] == "=" else []) + [i for i, a in enumerate(b) if a[0] == "="]
    for m in range(1 << min(len(eqs), 10)):
        def flip(a, k):
            return ("=", a[2], a[1]) if (m >> k) & 1 else a
        hh = flip(h, eqs.index(-1)) if -1 in eqs else h
        bb = [flip(a, eqs.index(i)) if i in eqs else a for i, a in enumerate(b)]
        if clause_variant((hh, bb), d):
            return True
    return False


def sub_clause(lits, idx):
    """the clause of the literals at idx, each written once"""
    seen = []
    for i in idx:
        if lits[i] not in seen:
            seen.append(lits[i])
    pos = [a for n, a in seen if not n]
    return (pos[0] if pos else None, [a for n, a in seen if n])


def vars_in(t, acc):
    if t[0] == "?":
        acc.add(t[1])
    else:
        for a in t[1:]:
            vars_in(a, acc)
    return acc


def neg(a):
    return ("-" if a[0] == "+" else "+") + a[1:]


def replay_avatar(prob, root, out_text, hyper, step_limit, deadline=None):
    return Avatar(prob, root, out_text, hyper, step_limit, deadline).build(set(), {}, None, top=True)


if __name__ == "__main__":
    sys.exit(main())
