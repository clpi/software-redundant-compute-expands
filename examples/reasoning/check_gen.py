#!/usr/bin/env python3
"""Checker for refutations in general clause form (any number of positive literals), the counterpart
of check_hyp.py for problems that are not Horn.

A clause is a list of literals [sign, atom]: sign true for a positive literal; an equation is the atom
["=", l, r]. Every step names its parents and the literals and position it works on, so the checker
computes the one unifier there and compares; it never searches. Rules:
  {"input": NAME}                      a variant of problem clause NAME
  {"rule": "res", "from": [i, a, j, b]}  literal a of i and literal b of j have opposite signs
  {"rule": "fact", "from": [i, a, b]}    literals a and b of i, same sign, unified
  {"rule": "sup", "from": [i, a, d, j, b], "path": [...]}  positive equation a of i, side d (0 left
                                       to right, 1 right to left), rewrites the subterm at path in
                                       literal b of j (also inside a negative literal)
  {"rule": "eqres", "from": [i, a]}      negative equation a of i with unifiable sides
  {"rule": "acres", "from": [i, a, j1, j2, ...]}  negative equation a of i whose sides are equal modulo
                                       AC: the clauses j1, j2, ... are unit equations f(X,Y) = f(Y,X) and
                                       f(f(X,Y),Z) = f(X,f(Y,Z)), and for each f cited both ways, f-chains
                                       are flattened and sorted (E's AC resolution); literal a goes
  {"rule": "eqfact", "from": [i, a, b, d, e]}  positive equations a, b of i: side d of a unified with
                                       side e of b gives other(a) != other(b) | b | rest
  {"rule": "chain", "from": [...], "chain": [steps]}  up to 24 of the above in one step
  {"rule": "subs", "from": [i]}          clause i subsumes this one (an instance of i, weakened)
  {"rule": "lemma", "proof": [steps]}    a clause proved elsewhere and reused: its whole proof, from
                                       this problem's clauses, is carried in the step and checked here
  {"rule": "taut"}                       a tautology: some atom both ways, or a positive t = t
  {"rule": "define", "name": P, "lits": D}  P, a new 0-ary symbol (in no clause so far), now stands
                                       for "D holds for all values of its variables"; not a clause
  {"rule": "fundef", "name": f}          f(X1..Xn) = t: f a new function symbol (in no clause so far), the
                                       Xi distinct variables holding every variable of t, and f not in t
                                       (a definition of a fresh symbol, as in Twee's goal transformation)
  {"rule": "comp", "name": P}            ~P | D (a variant), from that definition; when D is ground,
                                       also P | ~L for a literal L of D
  {"rule": "splitdef", "from": [i], "parts": [[...], ...], "repl": [...]}  clause i's literals divided
                                       into parts sharing no variable; each part either stays (repl
                                       null) or goes to its name: [true, P] for a part that is a variant
                                       of P's definition, [false, P] for the complement of a ground unit
                                       definition. Vampire's AVATAR splitting, read as definitions
  {"rule": "split", "from": [...], "split": k, "parts": [[...], ...], "subs": [proof, ...]}
                                       the empty clause by cases: parent k is divided into parts that
                                       share no variable (so one part holds for all values of its
                                       variables); each part, with the parents, has its own refutation,
                                       carried in the step, where the parents are inputs "xp0", "xp1", ...
                                       and the part is input "xd" (Vampire's AVATAR splitting)
A superposition step may carry "sim": true: every occurrence of the rewritten instance in the second
parent goes at once (E's simultaneous paramodulation).
The derived clause must be a variant of the computed one, as sets of literals (a repeated literal is
the same clause) and reading each equation either way round.

usage: check_gen.py PROBLEM.p PROOF.json [--root DIR]   prints CHECKED or REJECTED: reason
"""
import json
import os
import re
import sys

sys.setrecursionlimit(100000)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from check_hyp import Reader, lex, unify, subst, rename, from_json  # noqa: E402

MAX_CHAIN = 24
MAX_NEST = 40


def read_problem_gen(path, root, sel=None, out=None, seen=None):
    """the problem's clauses as literal lists (any number of positive literals)"""
    out = {} if out is None else out
    seen = set() if seen is None else seen
    key = os.path.realpath(path)
    if key in seen or len(seen) > 64:
        raise SyntaxError("an include repeats or nests too deep")
    seen = seen | {key}
    r = Reader(lex(open(path).read()))
    while r.peek() is not None:
        kw = r.take()
        if kw == "include":
            r.take("(")
            fn = r.take()[1:-1]
            names = None
            if r.peek() == ",":
                r.take(",")
                r.take("[")
                names = []
                while r.peek() != "]":
                    x = r.take()
                    if x != ",":
                        names.append(x)
                r.take("]")
            r.take(")")
            r.take(".")
            read_problem_gen(os.path.join(root, fn), root, names, out, seen)
            continue
        if kw != "cnf":
            raise SyntaxError("not CNF")
        r.take("(")
        name = r.take()
        r.take(",")
        r.take()
        r.take(",")
        vs, lits, depth = {}, [], 0
        while True:
            p = r.peek()
            if p == "(":
                depth += 1
                r.take()
                continue
            if p == ")":
                if depth == 0:
                    break
                depth -= 1
                r.take()
                continue
            if p == "|":
                r.take()
                continue
            if p == ",":
                break
            neg = False
            if p == "~":
                neg = True
                r.take()
            a = r.term(vs)
            if r.peek() in ("=", "!="):
                ne = r.take() == "!="
                a = ("=", a, r.term(vs))
                neg = neg != ne
            lits.append((not neg, a))
        d = 0
        while not (r.peek() == "." and d <= 0):
            x = r.take()
            d += x == "("
            d -= x == ")"
        r.take(".")
        if sel is not None and name not in sel:
            continue
        if any((a[0] == "$true" and s) or (a[0] == "$false" and not s) for s, a in lits):
            continue
        out[name] = [(s, a) for s, a in lits if a[0] not in ("$true", "$false")]
    return out


def lit_json(l):
    return (bool(l[0]), from_json(l[1]))


def flip(a):
    return ("=", a[2], a[1]) if a[0] == "=" else a


def gen_variant(c, d):
    """clauses (lists of (sign, atom)) equal as sets under a bijective variable renaming, each
    equation read either way round"""
    c, d = list(dict.fromkeys(c)), list(dict.fromkeys(d))
    # an equation and its flip are the same literal: drop such duplicates too
    def dedupe(x):
        out = []
        for s, a in x:
            if not any(s == s2 and (a == a2 or (a[0] == "=" and flip(a) == a2)) for s2, a2 in out):
                out.append((s, a))
        return out
    c, d = dedupe(c), dedupe(d)
    if len(c) != len(d):
        return False

    def go(m, inv, x, y):
        if x[0] == "?" or y[0] == "?":
            if x[0] != "?" or y[0] != "?":
                return None
            if m.get(x, y) != y or inv.get(y, x) != x:
                return None
            m2, i2 = dict(m), dict(inv)
            m2[x], i2[y] = y, x
            return m2, i2
        if x[0] != y[0] or len(x) != len(y):
            return None
        for p, q in zip(x[1:], y[1:]):
            r = go(m, inv, p, q)
            if r is None:
                return None
            m, inv = r
        return m, inv

    def match(m, inv, rest, avail):
        if not rest:
            return True
        s, a = rest[0]
        for j, (s2, b) in enumerate(avail):
            if s2 != s:
                continue
            for bb in ([b, flip(b)] if b[0] == "=" else [b]):
                r = go(m, inv, a, bb)
                if r is not None and match(r[0], r[1], rest[1:], avail[:j] + avail[j + 1:]):
                    return True
        return False
    # most constrained literals first keeps the matching short
    c.sort(key=lambda l: -len(json.dumps(l[1])))
    return match({}, {}, c, d)


def match1(g, t, m):
    """one-way match of g onto t extending m (variables of t are constants here); None if none"""
    if g[0] == "?":
        if g in m:
            return m if m[g] == t else None
        m2 = dict(m)
        m2[g] = t
        return m2
    if g[0] != t[0] or len(g) != len(t):
        return None
    for a, b in zip(g[1:], t[1:]):
        m = match1(a, b, m)
        if m is None:
            return None
    return m


def subsumes(c, d):
    """c subsumes d: one substitution sends every literal of c to some literal of d (equations either
    way round). Then d follows from c (an instance, weakened)."""
    c = sorted(dict.fromkeys(c), key=lambda l: -len(json.dumps(l[1])))
    d = list(dict.fromkeys(d))

    def go(k, m):
        if k == len(c):
            return True
        s, a = c[k]
        for s2, b in d:
            if s2 != s:
                continue
            for bb in ([b, flip(b)] if b[0] == "=" else [b]):
                m2 = match1(a, bb, m)
                if m2 is not None and go(k + 1, m2):
                    return True
        return False
    return go(0, {})


def put(t, p, x):
    if not p:
        return x
    return t[:1 + p[0]] + (put(t[1 + p[0]], p[1:], x),) + t[2 + p[0]:]


def at(t, path):
    for q in path:
        if t[0] == "?" or not isinstance(q, int) or q < 0 or 1 + q >= len(t):
            return None
        t = t[1 + q]
    return t


def infer(st, have):
    """the clause this step's rule makes from its parents, or a rejection string"""
    rule, f = st.get("rule"), st.get("from")
    if not isinstance(f, list):
        return "a step needs its parents"

    def cl(i):
        if i not in have:
            raise KeyError(i)
        return have[i]
    # literal numbers, sides and positions are plain non-negative integers (no counting from the end)
    pos = {"res": (1, 3), "fact": (1, 2), "eqres": (1,), "eqfact": (1, 2, 3, 4), "sup": (1, 2, 4), "acres": (1,)}
    if rule in pos:
        if any(k >= len(f) or type(f[k]) is not int or f[k] < 0 for k in pos[rule]):
            return "a literal number must be a non-negative integer"
    try:
        if rule == "res":
            i, a, j, b = f
            A, B = [(s, rename(x, "i")) for s, x in cl(i)], [(s, rename(x, "j")) for s, x in cl(j)]
            (sa, la), (sb, lb) = A[a], B[b]
            if sa == sb:
                return "resolution needs opposite signs"
            for lb2 in ([lb, flip(lb)] if lb[0] == "=" else [lb]):
                s = unify(la, lb2, {})
                if s is not None:
                    return [(x, subst(t, s)) for k, (x, t) in enumerate(A) if k != a] + \
                           [(x, subst(t, s)) for k, (x, t) in enumerate(B) if k != b]
            return "the literals do not unify"
        if rule == "fact":
            i, a, b = f
            A = cl(i)
            (sa, la), (sb, lb) = A[a], A[b]
            if sa != sb or a == b:
                return "factoring needs two literals of one sign"
            for lb2 in ([lb, flip(lb)] if lb[0] == "=" else [lb]):
                s = unify(la, lb2, {})
                if s is not None:
                    return [(x, subst(t, s)) for k, (x, t) in enumerate(A) if k != b]
            return "the literals do not unify"
        if rule == "eqres":
            i, a = f
            A = cl(i)
            s0, e = A[a]
            if s0 or e[0] != "=":
                return "no negative equation there"
            s = unify(e[1], e[2], {})
            if s is None:
                return "the sides do not unify"
            return [(x, subst(t, s)) for k, (x, t) in enumerate(A) if k != a]
        if rule == "acres":
            i, a, ax = f[0], f[1], f[2:]
            A = cl(i)
            s0, e = A[a]
            if s0 or e[0] != "=":
                return "no negative equation there"
            comm, assoc = set(), set()
            for j in ax:
                C = cl(j)
                if len(C) != 1 or not C[0][0] or C[0][1][0] != "=":
                    return "an AC axiom must be a positive unit equation"
                l, r = C[0][1][1], C[0][1][2]
                g = ac_axiom(l, r) or ac_axiom(r, l)
                if g is None:
                    return "a cited clause is neither commutativity nor associativity"
                (comm if g[0] == "c" else assoc).add(g[1])
            acs = comm & assoc
            if not acs or acnorm(e[1], acs) != acnorm(e[2], acs):
                return "the sides are not equal modulo AC"
            return [x for k, x in enumerate(A) if k != a]
        if rule == "eqfact":
            i, a, b, d, e = f
            A = cl(i)
            (sa, ea), (sb, eb) = A[a], A[b]
            if not (sa and sb) or ea[0] != "=" or eb[0] != "=" or a == b or d not in (0, 1) or e not in (0, 1):
                return "equality factoring needs two positive equations"
            s = unify(ea[1 + d], eb[1 + e], {})
            if s is None:
                return "the sides do not unify"
            new = (False, ("=", subst(ea[2 - d], s), subst(eb[2 - e], s)))
            return [new] + [(x, subst(t, s)) for k, (x, t) in enumerate(A) if k != a]
        if rule == "sup":
            i, a, d, j, b = f
            path = st.get("path")
            if not isinstance(path, list) or not path or d not in (0, 1):
                return "superposition needs a side and a position"
            A, B = [(s, rename(x, "i")) for s, x in cl(i)], [(s, rename(x, "j")) for s, x in cl(j)]
            sa, ea = A[a]
            if not sa or ea[0] != "=":
                return "the first parent's literal is not a positive equation"
            sb, tb = B[b]
            sub = at(tb, path)
            if sub is None or sub[0] == "?":
                return "no such non-variable position"
            s = unify(ea[1 + d], sub, {})
            if s is None:
                return "the equation side and the subterm do not unify"
            nl = (sb, subst(put(tb, path, ea[2 - d]), s))
            res = [nl if k == b else (x, subst(t, s)) for k, (x, t) in enumerate(B)]
            if st.get("sim"):
                # simultaneous: every other occurrence of the rewritten instance in the second
                # parent's literals goes too (each is one more paramodulation by the same equation)
                u, v = subst(sub, s), subst(ea[2 - d], s)

                def rall(t):
                    if t == u:
                        return v
                    return t if t[0] == "?" else t[:1] + tuple(rall(x) for x in t[1:])
                res = [(x, rall(t)) for x, t in res]
            return res + [(x, subst(t, s)) for k, (x, t) in enumerate(A) if k != a]
    except (KeyError, IndexError, TypeError, ValueError):
        return "a parent or literal is not there"
    return f"unknown rule {rule}"


def ac_axiom(l, r):
    """("c", f) for f(X,Y) = f(Y,X), ("a", f) for f(f(X,Y),Z) = f(X,f(Y,Z)), with distinct variables; else None"""
    v = lambda t: t[0] == "?"
    if l[0] == "?" or r[0] == "?" or len(l) != 3 or l[0] != r[0] or len(r) != 3:
        return None
    f = l[0]
    if v(l[1]) and v(l[2]) and l[1] != l[2] and r[1:] == (l[2], l[1]):
        return ("c", f)
    a, z, x, b = l[1], l[2], r[1], r[2]
    if a[0] == f and len(a) == 3 and b[0] == f and len(b) == 3 and all(v(t) for t in (a[1], a[2], z)) \
            and len({a[1], a[2], z}) == 3 and x == a[1] and b[1] == a[2] and b[2] == z:
        return ("a", f)
    return None


def acnorm(t, acs):
    """t with the arguments of every chain of an AC symbol flattened and sorted, nested to the right"""
    if t[0] == "?":
        return t
    args = [acnorm(x, acs) for x in t[1:]]
    if t[0] in acs and len(args) == 2:
        flat = []
        for x in args:
            flat.extend(_chain(x, t[0]))
        flat.sort(key=repr)
        r = flat[-1]
        for x in reversed(flat[:-1]):
            r = (t[0], x, r)
        return r
    return (t[0],) + tuple(args)


def _chain(t, f):
    return _chain(t[1], f) + _chain(t[2], f) if t[0] == f and len(t) == 3 else [t]


def tvars(t, acc):
    if t[0] == "?":
        acc.add(t[1])
    else:
        for a in t[1:]:
            tvars(a, acc)
    return acc


def check_split(cls, st, cl, have, nest):
    if nest >= MAX_NEST:
        return "case splits nest too deep"
    if cl:
        return "a case split concludes the empty clause"
    frm, k, parts, subs = st.get("from"), st.get("split"), st.get("parts"), st.get("subs")
    if not isinstance(frm, list) or any(not isinstance(f, (str, int)) or f not in have for f in frm):
        return "a premise is not established earlier"
    if type(k) is not int or not 0 <= k < len(frm):
        return "no clause to split"
    S = have[frm[k]]
    if not isinstance(parts, list) or not isinstance(subs, list) or len(parts) != len(subs) or len(parts) < 2:
        return "a case split needs two or more parts, each with its refutation"
    if not all(isinstance(p, list) and p and all(type(i) is int for i in p) for p in parts):
        return "the parts do not divide the clause's literals"
    if sorted(i for p in parts for i in p) != list(range(len(S))):
        return "the parts do not divide the clause's literals"
    seen = set()
    for p in parts:
        vs = set()
        for i in p:
            tvars(S[i][1], vs)
        if vs & seen:
            return "two parts share a variable"
        seen |= vs
    mini0 = {f"xp{j}": have[f] for j, f in enumerate(frm)}
    for p, sub in zip(parts, subs):
        mini = dict(mini0)
        mini["xd"] = [S[i] for i in p]
        if not isinstance(sub, list) or not sub:
            return "a part has no refutation"
        err, _ = check_gen(mini, sub, 0, None, nest + 1)
        if not err and sub[-1].get("lits"):
            err = "it does not end in the empty clause"
        if err:
            return f"a case: {err}"
    return None


def syms_of(cl, acc):
    def go(t):
        if t[0] != "?":
            acc.add(t[0])
            for a in t[1:]:
                go(a)
    for _, a in cl:
        go(a)
    return acc


def check_splitdef(st, cl, have, defs):
    f, parts, repl = st.get("from"), st.get("parts"), st.get("repl")
    if not isinstance(f, list) or len(f) != 1 or f[0] not in have:
        return "a split names its one parent"
    S = have[f[0]]
    if not isinstance(parts, list) or not isinstance(repl, list) or len(parts) != len(repl) or not parts:
        return "a split needs its parts and what each becomes"
    if not all(isinstance(p, list) and p and all(type(i) is int for i in p) for p in parts):
        return "the parts do not divide the clause's literals"
    if sorted(i for p in parts for i in p) != list(range(len(S))):
        return "the parts do not divide the clause's literals"
    seen, out = set(), []
    for p, r in zip(parts, repl):
        vs = set()
        for i in p:
            tvars(S[i][1], vs)
        if vs & seen:
            return "two parts share a variable"
        seen |= vs
        part = [S[i] for i in p]
        if r is None:
            out += part
            continue
        if not isinstance(r, list) or len(r) != 2 or r[1] not in defs:
            return "a part goes to a name that is not defined"
        D = defs[r[1]]
        if r[0] is True:
            if not gen_variant(part, D):
                return "a part is not its name's definition"
        elif r[0] is False:
            if len(D) != 1 or tvars(D[0][1], set()) or not gen_variant(part, [(not D[0][0], D[0][1])]):
                return "a negated name stands only for the complement of a ground unit"
        else:
            return "a part goes to a name with no sign"
        out.append((r[0], (r[1],)))
    if not gen_variant(cl, out):
        return "not the clause the split makes"
    return None


def check_gen(cls, steps, depth=0, have=None, nest=0):
    have = {} if have is None else dict(have)
    defs = {}
    used = set()
    for c in cls.values():
        syms_of(c, used)
    for c in have.values():
        syms_of(c, used)
    for n, st in enumerate(steps):
        if not isinstance(st, dict) or not isinstance(st.get("lits"), list):
            return f"REJECTED: step {n}: malformed", have
        cl = [lit_json(l) for l in st["lits"]]
        if st.get("rule") == "define":
            nm = st.get("name")
            if depth > 0 or not isinstance(nm, str) or not re.fullmatch(r"[a-z][A-Za-z0-9_]*", nm) or nm in used or nm in defs:
                return f"REJECTED: step {n}: a definition needs a new name", have
            if not cl or syms_of(cl, set()) & (set(defs) | {nm}):   # nor itself: P := ~P would refute anything
                return f"REJECTED: step {n}: a definition is a clause without defined names", have
            defs[nm] = cl
            used.add(nm)
            continue
        if st.get("rule") == "fundef":
            nm = st.get("name")
            ok = depth == 0 and nest == 0 and isinstance(nm, str) and re.fullmatch(r"[a-z][A-Za-z0-9_]*", nm) \
                and nm not in used and nm not in defs
            ok = ok and len(cl) == 1 and cl[0][0] and cl[0][1][0] == "="
            if ok:
                lhs, rhs = cl[0][1][1], cl[0][1][2]
                if lhs[0] != nm:
                    lhs, rhs = rhs, lhs
                xs = lhs[1:]
                ok = lhs[0] == nm and all(x[0] == "?" for x in xs) and len(set(xs)) == len(xs) \
                    and nm not in syms_of([(True, rhs)], set()) and tvars(rhs, set()) <= {x[1] for x in xs}
            if not ok:
                return f"REJECTED: step {n}: a function definition needs a new symbol over distinct variables", have
            used.add(nm)
        elif st.get("rule") == "lemma":
            # a clause proved once (often on another problem) and reused here: its proof, from this
            # problem's own clauses, comes with it and is checked again now
            sub = st.get("proof")
            if depth > 0 or nest >= MAX_NEST or not isinstance(sub, list) or not sub:
                return f"REJECTED: step {n}: a lemma needs its proof, outside chains and not nested too deep", have
            if any(not isinstance(x, dict) or x.get("rule") in ("define", "fundef", "comp", "splitdef", "split") for x in sub):
                return f"REJECTED: step {n}: a lemma proof holds plain inferences from problem clauses", have
            err, _ = check_gen(cls, sub, 0, None, nest + 1)
            if err:
                return f"REJECTED: step {n}: lemma proof: {err}", have
            if not gen_variant(cl, [lit_json(l) for l in sub[-1]["lits"]]):
                return f"REJECTED: step {n}: the lemma is not what its proof proves", have
        elif "input" in st:
            src = cls.get(st["input"])
            if src is None or not gen_variant(cl, src):
                return f"REJECTED: step {n}: not a variant of problem clause {st['input']}", have
        elif st.get("rule") == "chain":
            frm, chain = st.get("from"), st.get("chain")
            if depth > 0 or not isinstance(frm, list) or not isinstance(chain, list) or not chain or len(chain) > MAX_CHAIN:
                return f"REJECTED: step {n}: a chain needs its parents and a few inferences", have
            if any(f not in have for f in frm) or any("input" in x or x.get("rule") == "chain" for x in chain if isinstance(x, dict)):
                return f"REJECTED: step {n}: a chain cites its parents and holds only inferences", have
            err, h2 = check_gen(cls, chain, depth + 1, {f: have[f] for f in frm}, nest)
            if err:
                return f"REJECTED: step {n}: in its chain: {err}", have
            last = [lit_json(l) for l in chain[-1]["lits"]]
            if not gen_variant(cl, last):
                return f"REJECTED: step {n}: its chain ends in another clause", have
        elif st.get("rule") == "comp":
            nm = st.get("name")
            if depth > 0 or nm not in defs:
                return f"REJECTED: step {n}: a component names its definition", have
            D, P = defs[nm], (nm,)
            ok = gen_variant(cl, [(False, P)] + D)
            if not ok and not any(tvars(x, set()) for _, x in D):
                ok = any(gen_variant(cl, [(True, P), (not s1, x)]) for s1, x in D)
            if not ok:
                return f"REJECTED: step {n}: not a clause of its definition", have
        elif st.get("rule") == "splitdef":
            if depth > 0:
                return f"REJECTED: step {n}: no split inside a chain", have
            why = check_splitdef(st, cl, have, defs)
            if why:
                return f"REJECTED: step {n}: {why}", have
        elif st.get("rule") == "taut":
            if not any(s1 and x[0] == "=" and x[1] == x[2] for s1, x in cl) and \
                    not any((not s1, x) in cl for s1, x in cl):
                return f"REJECTED: step {n}: not a tautology", have
        elif st.get("rule") == "split":
            if depth > 0:
                return f"REJECTED: step {n}: no case split inside a chain", have
            why = check_split(cls, st, cl, have, nest)
            if why:
                return f"REJECTED: step {n}: {why}", have
        elif st.get("rule") == "subs":
            f = st.get("from")
            if not isinstance(f, list) or len(f) != 1 or f[0] not in have:
                return f"REJECTED: step {n}: a weakening names its one parent", have
            if not subsumes(have[f[0]], cl):
                return f"REJECTED: step {n}: its parent does not subsume it", have
        else:
            got = infer(st, have)
            if isinstance(got, str):
                return f"REJECTED: step {n}: {got}", have
            if not gen_variant(cl, got):
                return f"REJECTED: step {n}: not a variant of the inference", have
        if not isinstance(st.get("id"), (str, int)):
            return f"REJECTED: step {n}: a step needs an id", have
        have[st["id"]] = cl
        syms_of(cl, used)
    return None, have


def main():
    prob, pf = sys.argv[1], sys.argv[2]
    root = sys.argv[sys.argv.index("--root") + 1] if "--root" in sys.argv else os.path.dirname(os.path.dirname(os.path.dirname(prob)))
    cls = read_problem_gen(prob, root)
    steps = json.load(open(pf))
    if not isinstance(steps, list) or not steps:
        print("REJECTED: empty proof")
        return 1
    err, _ = check_gen(cls, steps)
    if err:
        print(err)
        return 1
    if steps[-1]["lits"]:
        print("REJECTED: the last clause is not empty")
        return 1
    print("CHECKED")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (AssertionError, KeyError, IndexError, TypeError, ValueError, RecursionError) as e:
        print(f"REJECTED: malformed proof ({type(e).__name__})")
        sys.exit(1)
