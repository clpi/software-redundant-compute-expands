"""Replay a Vampire or E refutation of a problem in general clause form (not Horn) as a proof that
check_gen.py checks.

Each derived clause of the other prover's proof is matched, with no search, against the inferences
its parents allow: for every rule, literal and position the checker knows (resolution, factoring,
superposition, equality resolution, equality factoring), the one unifier there gives one clause; the
first whose result is a variant of the derived clause becomes the step. A step that needs more is
tried as a short chain of such inferences (E writes rewriting chains as one step). A step neither
covers fails the replay: nothing is accepted on the other prover's word.

Clauses that use the other prover's own symbols (definitions it introduces) are skipped and their
clean ancestors stand in, as in replay.py.
"""
import itertools
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REASON = os.path.dirname(HERE)
sys.path.insert(0, REASON)
sys.path.insert(0, HERE)
from check_gen import read_problem_gen, gen_variant, infer, flip, subsumes, match1, at  # noqa: E402
from replay import Bad, parse_clause, parse_e, parse_vampire_tptp, parse_vampire, unfold, symbols, to_json  # noqa: E402

BUDGET = float(os.environ.get("REPLAY_GEN_MS", "50")) / 1000


def positions(t, path=()):
    if t[0] == "?":
        return
    if path:
        yield list(path), t
    for i, a in enumerate(t[1:]):
        yield from positions(a, path + (i,))


def one_steps(frm, have):
    """every (step, clause) one inference from the parents"""
    for i in frm:
        A = have[i]
        for a in range(len(A)):
            yield {"rule": "eqres", "from": [i, a]}
            for b in range(len(A)):
                if b != a:
                    yield {"rule": "fact", "from": [i, a, b]}
                    if A[a][0] and A[b][0] and A[a][1][0] == "=" and A[b][1][0] == "=":
                        for d in (0, 1):
                            for e in (0, 1):
                                yield {"rule": "eqfact", "from": [i, a, b, d, e]}
    for i, j in itertools.product(frm, repeat=2):
        A, B = have[i], have[j]
        for a, (sa, la) in enumerate(A):
            for b, (sb, lb) in enumerate(B):
                if i <= j and sa != sb and la[0] == lb[0]:
                    yield {"rule": "res", "from": [i, a, j, b]}
                if sa and la[0] == "=":
                    for d in (0, 1):
                        for path, sub in positions(lb):
                            yield {"rule": "sup", "from": [i, a, d, j, b], "path": path}


def norm(cl):
    m = {}

    def go(t):
        if t[0] == "?":
            return ("?", m.setdefault(t[1], len(m)))
        return (t[0],) + tuple(go(x) for x in t[1:])
    return [(s, go(a)) for s, a in cl]


def lits_json(cl):
    return [[bool(s), to_json(a)] for s, a in cl]


def sig(cl):
    return {(s, a[0]) for s, a in cl}


def direct(sid, cl, frm, have):
    """a step (or chain) the checker repeats directly, or None"""
    stop = time.perf_counter() + BUDGET
    tried = 0
    weak = None   # an inference whose clause subsumes the target (subsumption resolution and the like)
    want = sig(cl)
    for i in frm:   # an instance of a parent (definitions unfolded can leave one)
        if sig(have[i]) <= want and subsumes(have[i], cl):
            return {"id": sid, "lits": lits_json(cl), "rule": "subs", "from": [i]}
    for st in one_steps(frm, have):
        tried += 1
        if not tried & 31 and time.perf_counter() > stop:
            break
        got = infer(st, have)
        if isinstance(got, str):
            continue
        if gen_variant(cl, got):
            return dict(st, id=sid, lits=lits_json(cl))
        if st["rule"] == "sup":   # every occurrence at once (Vampire and E both do this)
            st2 = dict(st, sim=True)
            g2 = infer(st2, have)
            if not isinstance(g2, str) and g2 != got and gen_variant(cl, g2):
                return dict(st2, id=sid, lits=lits_json(cl))
        if weak is None and sig(got) <= want and subsumes(got, cl):
            got = norm(list(dict.fromkeys(got)))
            weak = {"id": sid, "lits": lits_json(cl), "rule": "chain", "from": list(frm),
                    "chain": [dict(st, id=f"{sid}~0", lits=lits_json(got)),
                              {"rule": "subs", "from": [f"{sid}~0"], "id": f"{sid}~1", "lits": lits_json(cl)}]}
    if weak is not None:
        return weak
    if time.perf_counter() > stop:
        return None
    # chains of two or three inferences, each from the parents and the chain so far
    frontier = [((), dict(have), list(frm))]
    for depth in range(2):
        nxt = []
        for chain, h2, f2 in frontier:
            for st in one_steps(f2, h2):
                tried += 1
                if not tried & 31 and time.perf_counter() > stop:
                    return None
                got = infer(st, h2)
                if isinstance(got, str) or len(got) > len(cl) + 2:
                    continue
                got = norm(list(dict.fromkeys(got)))
                nid = f"{sid}~{len(chain)}"
                step = dict(st, id=nid, lits=lits_json(got))
                h3 = dict(h2)
                h3[nid] = got
                c2 = chain + (step,)
                for st2 in one_steps([nid] + f2, h3):
                    tried += 1
                    if not tried & 31 and time.perf_counter() > stop:
                        return None
                    if nid not in st2["from"]:
                        continue
                    got2 = infer(st2, h3)
                    if isinstance(got2, str):
                        continue
                    if gen_variant(cl, got2):
                        last = dict(st2, id=f"{sid}~{len(c2)}", lits=lits_json(cl))
                        return {"id": sid, "lits": lits_json(cl), "rule": "chain", "from": list(frm),
                                "chain": list(c2) + [last]}
                    if sig(got2) <= want and subsumes(got2, cl):
                        g2 = norm(list(dict.fromkeys(got2)))
                        k = len(c2)
                        return {"id": sid, "lits": lits_json(cl), "rule": "chain", "from": list(frm),
                                "chain": list(c2) + [dict(st2, id=f"{sid}~{k}", lits=lits_json(g2)),
                                                     {"rule": "subs", "from": [f"{sid}~{k}"], "id": f"{sid}~{k + 1}",
                                                      "lits": lits_json(cl)}]}
                nxt.append((c2, h3, [nid] + f2))
        frontier = nxt[:30]
    return None


def parse_der(der):
    """E's derivation term, e.g. sr(cn(rw(spm(23, 90), 25)), 40), as nested (op, args); ints are clauses"""
    toks = re.findall(r"\d+|[A-Za-z_]+|[(),]|\"[^\"]*\"|'[^']*'", der)
    pos = [0]

    def node():
        t = toks[pos[0]]
        pos[0] += 1
        if t.isdigit():
            return int(t)
        if pos[0] < len(toks) and toks[pos[0]] == "(":
            pos[0] += 1
            args = []
            while toks[pos[0]] != ")":
                if toks[pos[0]] == ",":
                    pos[0] += 1
                    continue
                args.append(node())
            pos[0] += 1
            return (t, args)
        return (t, [])
    try:
        return node()
    except IndexError:
        return None


# E writes a predicate literal as an equation with $true, so its paramodulation and rewriting steps
# on predicates are resolution steps here
OPS = {"pm": ("sup", "res"), "spm": ("sup", "res"), "rw": ("sup", "res"), "sr": ("res",), "csr": ("res",), "er": ("eqres",),
       "ef": ("eqfact", "fact"), "of": ("fact",)}


def tsize(t):
    return 1 if t[0] == "?" else 1 + sum(tsize(a) for a in t[1:])


def tvars(t, acc):
    if t[0] == "?":
        acc.add(t[1])
    else:
        for a in t[1:]:
            tvars(a, acc)
    return acc


def oriented(lhs, rhs):
    """a side E may rewrite with: not a variable, and binding every variable of the other side. E's
    ordering (KBO with its own weights and precedence, not read here) decides which side; size does not
    (it orients i(x*y) -> i(y)*i(x)). A search filter only: every step is checked."""
    return lhs[0] != "?" and lhs != rhs and tvars(rhs, set()) <= tvars(lhs, set())


def ckey(cl):
    import json
    return json.dumps(sorted(json.dumps([s, a]) for s, a in norm(cl)))


def follow(tree, have, sid, limit=64):
    """the chain of inferences E's derivation term names, with the unifier found at each node by trying
    that rule's literals and positions between the named clauses only. Returns candidates
    (steps, clause, id) for the whole term, a bounded number per node, duplicates merged."""
    cnt = [0]

    def fresh():
        cnt[0] += 1
        return f"{sid}~{cnt[0]}"

    def apply(rules, op, ids, h2, steps, out, seen):
        for st in one_steps(ids, h2):
            if st["rule"] not in rules:
                continue
            if len(ids) == 2 and {x for x in st["from"] if isinstance(x, str)} != set(ids):
                continue
            if op == "spm" and st["rule"] == "sup":
                st = dict(st, sim=True)
            if op == "rw":
                if st["rule"] == "sup":
                    i, a, d, j, b = st["from"]
                    if j != ids[0] or i != ids[1]:
                        continue
                    sub = at(h2[j][b][1], st["path"])
                    lhs, rhs = h2[i][a][1][1 + d], h2[i][a][1][2 - d]
                    if sub is None or match1(lhs, sub, {}) is None or not oriented(lhs, rhs):
                        continue
            got = infer(st, h2)
            if isinstance(got, str):
                continue
            got = norm(list(dict.fromkeys(got)))
            k = ckey(got)
            if k in seen:
                continue
            seen.add(k)
            nid = fresh()
            out.append((steps + [dict(st, id=nid, lits=lits_json(got))], got, nid))
            if len(out) >= limit:
                return

    def ev(t):
        if isinstance(t, int):
            k = str(t)
            return [([], have[k], k)] if k in have else []
        op, args = t
        if op in ("cn", "condense") and len(args) == 1:
            out = []
            for steps, cl, cid in ev(args[0]):
                # clause normalization: repeated literals merge (clauses are sets), t != t goes by
                # equality resolution
                cur, cs, ci = cl, steps, cid
                while True:
                    k = next((k for k, (sg, x) in enumerate(cur) if not sg and x[0] == "=" and x[1] == x[2]), None)
                    if k is None:
                        break
                    nid = fresh()
                    got = infer({"rule": "eqres", "from": [ci, k]}, dict(have, **{ci: cur}))
                    cur = norm(list(dict.fromkeys(got)))
                    cs = cs + [{"rule": "eqres", "from": [ci, k], "id": nid, "lits": lits_json(cur)}]
                    ci = nid
                out.append((cs, cur, ci))
            return out
        rules = OPS.get(op)
        if rules is None:
            return []
        subs = [ev(x) for x in args]
        if any(not x for x in subs):
            return []
        out, seen = [], set()
        for combo in itertools.product(*subs):
            steps = [x for c in combo for x in c[0]]
            h2 = dict(have)
            for c in combo:
                h2[c[2]] = c[1]
            ids = [c[2] for c in combo]
            if op == "csr" and len(combo) == 2:
                # contextual literal cutting: Y subsumes (X without L) | not L, so L goes: weaken Y to
                # that clause, then resolve it with X on L
                (_, X, xi), (_, Y, yi) = combo
                for k, (sg, x) in enumerate(X):
                    e1 = [l for j, l in enumerate(X) if j != k] + [(not sg, x)]
                    if subsumes(Y, e1):
                        w = fresh()
                        h3 = dict(h2)
                        h3[w] = e1
                        r = {"rule": "res", "from": [xi, k, w, len(e1) - 1]}
                        got = infer(r, h3)
                        if isinstance(got, str):
                            continue
                        got = norm(list(dict.fromkeys(got)))
                        nid = fresh()
                        st2 = [{"rule": "subs", "from": [yi], "id": w, "lits": lits_json(e1)},
                               dict(r, id=nid, lits=lits_json(got))]
                        # resolution renames the two copies apart; X without L follows from the
                        # resolvent by sending both copies' variables to X's (subsumption)
                        tgt = norm(list(dict.fromkeys(l for j, l in enumerate(X) if j != k)))
                        if ckey(tgt) != ckey(got) and subsumes(got, tgt):
                            n2 = fresh()
                            st2.append({"rule": "subs", "from": [nid], "id": n2, "lits": lits_json(tgt)})
                            got, nid = tgt, n2
                        out.append((steps + st2, got, nid))
            apply(rules, op, ids, h2, steps, out, seen)
            if op == "rw" and len(ids) == 2:
                # one rw node may rewrite more than once with the same equation
                frontier = list(out)
                for _ in range(3):
                    nxt = []
                    for st0, cl0, ci0 in frontier:
                        h3 = dict(h2)
                        h3[ci0] = cl0
                        apply(rules, op, [ci0, ids[1]], h3, st0, nxt, seen)
                    out += nxt
                    frontier = nxt   # each round rewrites the last round's results again
                    if not frontier:
                        break
                    frontier = nxt
                    if not nxt or len(out) > 4 * limit:
                        break
        return out
    return ev(tree)


def replay_gen(prob, root, out_text, deadline=None):
    if "avatar_split_clause" in out_text or "avatar_component_clause" in out_text:
        import avatar_gen
        try:   # split names read as definitions: as long as Vampire's proof
            return avatar_gen.replay_avatar_def(prob, root, out_text, deadline)
        except Bad:   # else the case analysis
            return avatar_gen.replay_avatar_gen(prob, root, out_text, deadline)
    cls = read_problem_gen(prob, root)
    psyms = {"="}
    for c in cls.values():
        for _, a in c:
            symbols(a, psyms)
    defs = {}
    ders = {}
    if re.search(r"^\s*\d+ : ", out_text, re.M):
        raw = parse_e(out_text)
        body = out_text.split("SZS output start", 1)[1].split("SZS output end", 1)[0]
        for line in body.splitlines():
            m = re.match(r"\s*(\d+)\s*:\s*\w*\s*:\s*(.*?)\s*:\s*(.*?)(?:\s*:\s*'[^']*')?\s*$", line)
            if m:
                ders[str(m.group(1))] = m.group(3)
    elif re.search(r"^(?:fof|cnf)\(", out_text, re.M):
        raw, defs = parse_vampire_tptp(out_text)
    else:
        raw = parse_vampire(out_text)
    if not raw:
        raise Bad("no proof found in the output")
    have, anc, proof = {}, {}, []
    for sid, text, parents, name in raw:
        if deadline is not None and time.time() > deadline:
            raise Bad("out of time")
        try:
            lits = parse_clause(text)
            if defs:
                lits = [(n, unfold(a, defs)) for n, a in lits]
            cl = [(not n, a) for n, a in lits]
            if any(s and a[0] == "=" and a[1] == a[2] for s, a in cl):
                anc[sid] = []
                continue
            syms = set()
            for _, a in cl:
                symbols(a, syms)
            ok = syms <= psyms
        except (Bad, IndexError):
            ok, cl = False, None
        if not ok:
            anc[sid] = sorted({a for p in parents for a in anc.get(p, [])}, key=str)
            continue
        sid = str(sid)
        src = name if name in cls and gen_variant(cl, cls[name]) else next((n for n, c in cls.items() if gen_variant(cl, c)), None)
        if src is not None:
            proof.append({"id": sid, "lits": lits_json(cl), "input": src})
        else:
            frm = sorted({a for p in parents for a in anc.get(p if p in anc else str(p), [])}, key=str)
            same = next((f for f in frm if gen_variant(cl, have[f])), None)
            if same is not None:
                anc[sid] = [same]
                anc[int(sid) if sid.isdigit() else sid] = [same]
                continue
            st = direct(sid, cl, frm, have)
            if st is None and sid in ders:
                tree = parse_der(ders[sid])
                if tree is not None:
                    for steps, got, cid in follow(tree, have, sid):
                        if steps and gen_variant(cl, got):
                            st = {"id": sid, "lits": lits_json(cl), "rule": "chain",
                                  "from": sorted({f for x in steps for f in x["from"] if isinstance(f, str) and f in have}, key=str),
                                  "chain": steps}
                            break
            if st is None:
                raise Bad(f"step {sid}: no direct inference from its parents")
            proof.append(st)
        have[sid] = cl
        anc[sid] = [sid]
        if sid.isdigit():
            anc[int(sid)] = [sid]
    if not proof or proof[-1]["lits"]:
        raise Bad("the proof does not end in the empty clause")
    return proof
