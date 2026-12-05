#!/usr/bin/env python3
"""Independent checker for the term engine's refutations: hyperresolution (engine hyper) and binary
ordered resolution with superposition and equality resolution (engine res, clause steps, see
check_resolution) over Horn CNF. Equations are atoms =(l, r); superposition and equality
resolution are sound for the theory of equality, so a checked proof refutes the problem in
first-order logic with equality.

Hyperresolution of Horn CNF with function symbols (engine hyper).

The proof is a JSON list of steps. A step {"id", "atom", "rule", "parents"} claims that atom is a
positive unit derived from problem clause `rule`: with no parents, the atom must be a variant of
that clause (a positive unit clause); otherwise the clause's body literals, in file order, are
unified simultaneously with the parents' atoms (each renamed apart), and the atom must be a variant
of the clause head under that most general unifier, or an instance of it (a derived unit holds for
every instance, so instantiating one is sound). A step may carry "unfold", a list of problem
equations that define function symbols; the clause is then first rewritten with them (see
unfold_clause). The last step has atom null: the rule must be
a clause without a positive literal whose body unifies with its parents. Unification has an occurs
check. Hyperresolution is sound, so a proof that checks is a refutation.

This file has its own TPTP reader and unification; nothing is shared with the engine.

Usage: check_hyp.py PROBLEM.p PROOF.json [--root TPTP_ROOT]   (exit 0 iff the proof checks)
"""
import json
import os
import re
import sys

sys.setrecursionlimit(100000)
TOK = re.compile(r"\s+|%[^\n]*|/\*.*?\*/|'(?:[^'\\]|\\.)*'|\"(?:[^\"\\]|\\.)*\"|[A-Za-z0-9_$]+|!=|.", re.S)


def lex(text):
    return [t for t in TOK.findall(text) if t.strip() and not t.startswith("%") and not t.startswith("/*")]


class Reader:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self, want=None):
        x = self.t[self.i]
        if want is not None and x != want:
            raise SyntaxError(f"expected {want}, got {x}")
        self.i += 1
        return x

    def term(self, vs):
        x = self.take()
        if x[0].isupper() or x[0] == "_":
            return ("?", vs.setdefault(x, len(vs)))
        args = []
        if self.peek() == "(":
            self.take("(")
            args.append(self.term(vs))
            while self.peek() == ",":
                self.take(",")
                args.append(self.term(vs))
            self.take(")")
        return (x,) + tuple(args)


def read_problem(path, root, sel=None, out=None):
    out = {} if out is None else out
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
            read_problem(os.path.join(root, fn), root, names, out)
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
            if r.peek() in ("=", "!="):   # an equation is the atom =(l, r); != negates it
                ne = r.take() == "!="
                a = ("=", a, r.term(vs))
                neg = neg != ne
            lits.append((neg, a))
        d = 0
        while not (r.peek() == "." and d <= 0):
            x = r.take()
            d += x == "("
            d -= x == ")"
        r.take(".")
        if sel is not None and name not in sel:
            continue
        taut = any((a[0] == "$true" and not n) or (a[0] == "$false" and n) for n, a in lits)
        if taut:
            continue
        lits = [(n, a) for n, a in lits if a[0] not in ("$true", "$false")]
        heads = [a for n, a in lits if not n]
        if len(heads) > 1:
            raise SyntaxError("non-Horn")
        out[name] = (heads[0] if heads else None, [a for n, a in lits if n])
    return out


def walk(t, s):
    while t[0] == "?" and t in s:
        t = s[t]
    return t


def occurs(v, t, s):
    t = walk(t, s)
    if t == v:
        return True
    return t[0] != "?" and any(occurs(v, a, s) for a in t[1:])


def unify(a, b, s):
    stack = [(a, b)]
    while stack:
        x, y = stack.pop()
        x, y = walk(x, s), walk(y, s)
        if x == y:
            continue
        if x[0] == "?":
            if occurs(x, y, s):
                return None
            s[x] = y
        elif y[0] == "?":
            if occurs(y, x, s):
                return None
            s[y] = x
        elif x[0] != y[0] or len(x) != len(y):
            return None
        else:
            stack.extend(zip(x[1:], y[1:]))
    return s


def subst(t, s):
    t = walk(t, s)
    return t if t[0] == "?" else (t[0],) + tuple(subst(a, s) for a in t[1:])


def rename(t, tag):
    return ("?", (tag, t[1])) if t[0] == "?" else (t[0],) + tuple(rename(a, tag) for a in t[1:])


def variant(a, b):
    m, inv = {}, {}

    def go(x, y):
        if x[0] == "?" or y[0] == "?":
            if x[0] != "?" or y[0] != "?":
                return False
            if m.setdefault(x, y) != y or inv.setdefault(y, x) != x:
                return False
            return True
        return x[0] == y[0] and len(x) == len(y) and all(go(p, q) for p, q in zip(x[1:], y[1:]))
    return go(a, b)


def instance(a, g):
    """a is g with its variables replaced by terms (one-way match of g onto a)"""
    m = {}

    def go(x, y):
        if y[0] == "?":
            if y in m:
                return m[y] == x
            m[y] = x
            return True
        return x[0] == y[0] and len(x) == len(y) and all(go(p, q) for p, q in zip(x[1:], y[1:]))
    return go(a, g)


def from_json(j):
    if isinstance(j, str):
        assert j.startswith("?")
        return ("?", int(j[1:]))
    return (j[0],) + tuple(from_json(a) for a in j[1:])


def clause_variant(c, d):
    """clauses (head, body) equal under a bijective renaming of variables, bodies as sets"""
    (h1, b1), (h2, b2) = c, d
    b1, b2 = list(dict.fromkeys(b1)), list(dict.fromkeys(b2))
    if (h1 is None) != (h2 is None) or len(b1) != len(b2):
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

    def body(m, inv, rest, avail):
        if not rest:
            return True
        for j, y in enumerate(avail):
            r = go(m, inv, rest[0], y)
            if r is not None and body(r[0], r[1], rest[1:], avail[:j] + avail[j + 1:]):
                return True
        return False
    start = ({}, {}) if h1 is None else go({}, {}, h1, h2)
    return start is not None and body(start[0], start[1], b1, b2)


def unfold_clause(cls, cl, defs):
    """rewrite clause cl to normal form with the problem equations named in defs, each a pair
    [name, side]: the equation's side `side` must be f(X1..Xn) with distinct variables and the other
    side may use only those variables; f terms are replaced by the instance of the other side.
    Rewriting a clause with problem equations yields a clause that follows from the problem, so
    accepting the rewritten clause as an input step is sound. Returns None if a definition is
    malformed or rewriting does not terminate."""
    rules = {}
    for name, side in defs:
        c = cls.get(name)
        if c is None or c[1] or c[0] is None or c[0][0] != "=" or side not in (0, 1):
            return None
        lhs, rhs = c[0][1 + side], c[0][2 - side]
        if lhs[0] == "?" or any(a[0] != "?" for a in lhs[1:]) or len({a[1] for a in lhs[1:]}) != len(lhs) - 1:
            return None
        lv = {a[1] for a in lhs[1:]}

        def vs(t):
            return {t[1]} if t[0] == "?" else set().union(*[vs(a) for a in t[1:]])
        if not vs(rhs) <= lv or (lhs[0], len(lhs) - 1) in rules:
            return None
        rules[(lhs[0], len(lhs) - 1)] = ([a[1] for a in lhs[1:]], rhs)
    budget = [200000]

    def put(t, m):
        return m[t[1]] if t[0] == "?" else (t[0],) + tuple(put(a, m) for a in t[1:])

    def nf(t):
        budget[0] -= 1
        if budget[0] < 0:
            raise RecursionError
        if t[0] == "?":
            return t
        t = (t[0],) + tuple(nf(a) for a in t[1:])
        r = rules.get((t[0], len(t) - 1))
        if r is None:
            return t
        return nf(put(r[1], dict(zip(r[0], t[1:]))))

    def atom(a):
        return None if a is None else (a[0],) + tuple(nf(x) for x in a[1:])
    try:
        return (atom(cl[0]), [atom(b) for b in cl[1]])
    except RecursionError:
        return None


def problem_symbols(cls):
    out = set()

    def go(t):
        if t[0] != "?":
            out.add(t[0])
            for a in t[1:]:
                go(a)
    for h, b in cls.values():
        if h is not None:
            go(h)
        for a in b:
            go(a)
    return out


def tgt_def(cls, name, cl, tgt):
    try:
        k = int(name[len("$tgt_"):])
    except ValueError:
        return "bad goal-naming step name"
    if "syms" not in tgt:
        tgt["syms"] = problem_symbols(cls)
    c = f"$tgtc{k}"
    h, b = cl
    if b or h is None or h[0] != "=" or len(h) != 3:
        return "a goal-naming step must be a unit equation"
    lhs = h[1] if h[2] == (c,) else h[2] if h[1] == (c,) else None
    if lhs is None:
        return f"a goal-naming step must have the constant {c} on one side"
    if c in tgt["syms"]:
        return f"{c} occurs in the problem"

    def ok(t):
        if t[0] == "?":
            return False
        if t[0].startswith("$tgtc"):
            try:
                j = int(t[0][len("$tgtc"):])
            except ValueError:
                return False
            return j < k and len(t) == 1 and t[0] in tgt["def"]
        return t[0] in tgt["syms"] and all(ok(a) for a in t[1:])
    if not ok(lhs) or len(lhs) == 1:
        return "the named term must be a ground compound term over problem symbols and earlier names"
    if tgt["def"].get(c, lhs) != lhs:
        return f"{c} named twice"
    tgt["def"][c] = lhs
    return None


def ep_axiom(cl):
    """an input clause $ep_K of the equality-as-predicate mode (--ep) must be one of these clauses,
    each valid in first-order logic with equality: reflexivity X=X, symmetry Y=X <- X=Y,
    transitivity X=Z <- X=Y, Y=Z, function congruence f(..X..)=f(..Y..) <- X=Y, and predicate
    congruence p(..Y..) <- p(..X..), X=Y, where the other arguments are distinct variables"""
    h, b = cl
    isv = lambda t: t[0] == "?"
    if h is None or (h[0] == "=" and len(h) != 3) or any(a[0] == "=" and len(a) != 3 for a in b):
        return "not an equality axiom"
    if h[0] == "=" and isv(h[1]) and h[1] == h[2] and not b:
        return None
    if h[0] == "=" and len(b) == 1 and b[0][0] == "=" and all(isv(x) for x in (h[1], h[2], b[0][1], b[0][2])):
        if h[1] == b[0][2] and h[2] == b[0][1] and h[1] != h[2]:
            return None
    if h[0] == "=" and len(b) == 2 and all(x[0] == "=" for x in b):
        x, y, z = b[0][1], b[0][2], b[1][2]
        if all(isv(v) for v in (x, y, z)) and len({x, y, z}) == 3 and b[1][1] == y and h[1] == x and h[2] == z:
            return None

    def cong(l, r, e):   # l and r differ in exactly one argument: e's left side in l, right side in r
        if l[0] != r[0] or len(l) != len(r) or l[0] == "?" or len(l) < 2:
            return False
        if not all(isv(a) for a in l[1:] + r[1:]) or len(set(l[1:])) != len(l) - 1:
            return False
        diff = [i for i in range(1, len(l)) if l[i] != r[i]]
        return len(diff) == 1 and l[diff[0]] == e[1] and r[diff[0]] == e[2] and e[2] not in l[1:] and e[1] != e[2]
    if h[0] == "=" and len(b) == 1 and b[0][0] == "=" and cong(h[1], h[2], b[0]):
        return None
    if h[0] != "=" and len(b) == 2 and b[1][0] == "=" and cong(b[0], h, b[1]):
        return None
    return "not an equality axiom"


def check_ext(st, cl, have, depth):
    """parents |= C when parents and the Skolemized negation of C are refuted: the head of C becomes a
    goal, each body literal a fact, every variable of C a constant that occurs in no parent"""
    if depth > MAX_NEST:
        return "replayed steps nest too deep"
    frm, sub, sk = st.get("from"), st.get("sub"), st.get("sk", {})
    if not isinstance(frm, list) or not isinstance(sub, list) or not sub or not isinstance(sk, dict):
        return "a replayed step needs its parents and its refutation"
    if any(f not in have for f in frm):
        return "a premise is not established earlier"
    mini = {f"xp{k}": have[f] for k, f in enumerate(frm)}
    h, b = cl
    # a constant standing for a variable must occur nowhere else: not in a parent, and not in the
    # clause itself (else "p($sk0) <- p(X)" would pass by refuting p($sk0) with p($sk0))
    used = problem_symbols(dict(mini, xself=cl))

    def vars_of(t, acc):
        if t[0] == "?":
            acc.add(t[1])
        else:
            for a in t[1:]:
                vars_of(a, acc)
        return acc
    vs = set()
    for t in ([h] if h is not None else []) + list(b):
        vars_of(t, vs)
    sigma = {}
    for v in vs:
        c = sk.get(str(v))
        if not isinstance(c, str) or not c.startswith("$sk") or c in used or c in sigma.values():
            return "each variable of the clause needs its own fresh constant"
        sigma[v] = c

    def ground(t):
        return (sigma[t[1]],) if t[0] == "?" else (t[0],) + tuple(ground(a) for a in t[1:])
    for i, a in enumerate(b):
        mini[f"xnb{i}"] = (ground(a), [])
    if h is not None:
        mini["xnh"] = (None, [ground(h)])
    if any(str(x.get("input", "")).startswith("$lem_") for x in sub):
        return "a replayed step may not use lemmas"
    if "atom" in sub[0]:   # the sub-proof came from the hyperresolution engine
        err = check_hyper(mini, sub)
        return f"its refutation: {err}" if err else None
    err, _ = check_steps(mini, sub, {"def": {}}, depth + 1)
    if err:
        return f"its refutation: {err}"
    last = sub[-1]
    if last["head"] is not None or last["body"]:
        return "its refutation does not end in the empty clause"
    return None


MAX_NEST = 64


def vars_in(t, acc):
    if t[0] == "?":
        acc.add(t[1])
    else:
        for a in t[1:]:
            vars_in(a, acc)
    return acc


def check_split(st, cl, have, depth):
    """parents |= false by cases: one parent S is split into parts that share no variable, so S says
    that one of the parts holds for all values of its variables; each part, assumed as a clause with the
    parents, has its own refutation, carried in the step and checked here"""
    if depth > MAX_NEST:
        return "case splits nest too deep"
    if cl[0] is not None or cl[1]:
        return "a case split concludes the empty clause"
    frm, k, parts, subs = st.get("from"), st.get("split"), st.get("parts"), st.get("subs")
    if not isinstance(frm, list) or any(f not in have for f in frm):
        return "a premise is not established earlier"
    if not isinstance(k, int) or not 0 <= k < len(frm):
        return "no clause to split"
    h, b = have[frm[k]]
    lits = ([(False, h)] if h is not None else []) + [(True, a) for a in b]
    if not isinstance(parts, list) or not isinstance(subs, list) or len(parts) != len(subs) or len(parts) < 2:
        return "a case split needs two or more parts, each with its refutation"
    flat = [i for p in parts for i in p] if all(isinstance(p, list) and p for p in parts) else None
    if flat is None or sorted(flat) != list(range(len(lits))) or any(not isinstance(i, int) for i in flat):
        return "the parts do not divide the clause's literals"
    seen = set()
    for p in parts:
        vs = set()
        for i in p:
            vars_in(lits[i][1], vs)
        if vs & seen:
            return "two parts share a variable"
        seen |= vs
    mini0 = {f"xp{j}": have[f] for j, f in enumerate(frm)}
    for p, sub in zip(parts, subs):
        pos = [lits[i][1] for i in p if not lits[i][0]]
        mini = dict(mini0)
        mini["xd"] = (pos[0] if pos else None, [lits[i][1] for i in p if lits[i][0]])
        if not isinstance(sub, list) or not sub:
            return "a part has no refutation"
        if any(str(x.get("input", "")).startswith("$lem_") for x in sub):
            return "a case may not use lemmas"
        if "atom" in sub[0]:
            err = check_hyper(mini, sub)
        else:
            err, _ = check_steps(mini, sub, {"def": {}}, depth + 1)
            if not err and (sub[-1]["head"] is not None or sub[-1]["body"]):
                err = "it does not end in the empty clause"
        if err:
            return f"a case: {err}"
    return None


def check_resolution(cls, steps):
    """steps are clauses: {"input": name} must be a variant of that problem clause; {"from": [i, j, k]}
    must be a variant of the binary resolvent of clause i's head with body literal k of clause j"""
    err, _ = check_steps(cls, steps, {"def": {}})
    if err:
        print(err)
        return 1
    last = steps[-1]
    if last["head"] is None and not last["body"]:
        print("CHECKED")
        return 0
    print("REJECTED: the last clause is not empty")
    return 1


def check_chain(st, cl, have, depth):
    """a clause from earlier clauses by a short list of single inferences (resolution, superposition,
    equality resolution), each checked directly with no search: the substitution is the unifier of the
    named literal and position. Replayed steps use it where the other prover's step is such a list."""
    if depth > MAX_NEST:
        return "chains nest too deep"
    frm, chain = st.get("from"), st.get("chain")
    if not isinstance(frm, list) or not isinstance(chain, list) or not chain:
        return "a chain needs its parents and its inferences"
    if any(f not in have for f in frm):
        return "a premise is not established earlier"
    for x in chain:
        if not isinstance(x, dict) or "input" in x or x.get("rule") not in (None, "sup", "eqres"):
            return "a chain holds only resolution, superposition and equality resolution"
    err, h2 = check_steps({}, chain, {"def": {}}, depth + 1, have={f: have[f] for f in frm})
    if err:
        return f"its inferences: {err}"
    last = chain[-1]
    got = (from_json(last["head"]) if last["head"] is not None else None, [from_json(a) for a in last["body"]])
    if not clause_variant(cl, got):
        return "its last inference is not the clause"
    return None


def check_steps(cls, steps, tgt, depth=0, have=None):
    """check the steps in order; returns (None or the rejection, the established clauses by id)"""
    have = {} if have is None else dict(have)
    for n, st in enumerate(steps):
        cl = (from_json(st["head"]) if st["head"] is not None else None, [from_json(a) for a in st["body"]])
        if st.get("rule") == "ext":
            # a step carried over from another prover's proof: the clause follows from earlier clauses
            # because those clauses, with the clause's negation (each variable replaced by a fresh
            # constant), have a refutation, which is carried in the step and checked here
            why = check_ext(st, cl, have, depth)
            if why:
                return f"REJECTED: step {n}: {why}", have
        elif st.get("rule") == "split":
            why = check_split(st, cl, have, depth)
            if why:
                return f"REJECTED: step {n}: {why}", have
        elif st.get("rule") == "chain":
            why = check_chain(st, cl, have, depth)
            if why:
                return f"REJECTED: step {n}: {why}", have
        elif "input" in st and st["input"].startswith("$lem_") and st["input"] not in cls:
            # a lemma reused from an earlier problem: its own proof, from this problem's clauses, is
            # carried in the step and replayed here; the lemma must be a variant of its last clause
            sub = st.get("lemma_proof")
            if not isinstance(sub, list) or not sub or depth > 0:
                return f"REJECTED: step {n}: a lemma needs its proof", have
            if any(str(x.get("input", "")).startswith(("$tgt_", "$lem_", "$ep_")) for x in sub):
                return f"REJECTED: step {n}: a lemma proof may cite only problem clauses", have
            e2, h2 = check_steps(cls, sub, {"def": {}}, depth + 1)
            if e2:
                return f"REJECTED: step {n}: lemma proof: {e2}", have
            lc = sub[-1]
            lcl = (from_json(lc["head"]) if lc["head"] is not None else None, [from_json(x) for x in lc["body"]])
            if not clause_variant(cl, lcl):
                return f"REJECTED: step {n}: the lemma is not what its proof proves", have
        elif "input" in st and st["input"].startswith("$ep_") and st["input"] not in cls:
            why = ep_axiom(cl)
            if why:
                return f"REJECTED: step {n}: {why}", have
        elif "input" in st and st["input"].startswith("$tgt_") and st["input"] not in cls:
            # goal naming: the K-th definition of the fresh constant $tgtcK by a ground term over
            # problem symbols and earlier names (acyclic, so a conservative extension)
            why = tgt_def(cls, st["input"], cl, tgt)
            if why:
                return f"REJECTED: step {n}: {why}", have
        elif "input" in st:
            src = cls.get(st["input"])
            if src is not None and "unfold" in st:
                src = unfold_clause(cls, src, st["unfold"])
            if src is None or not clause_variant(cl, src):
                return f"REJECTED: step {n}: not a variant of problem clause {st['input']}", have
        elif st.get("rule") == "sup":
            f, i, slot = st["from"]
            d, path = st["dir"], st["path"]
            if f not in have or i not in have:
                return f"REJECTED: step {n}: a premise is not established earlier", have
            (hf, bf), (hi, bi) = have[f], have[i]
            if hf is None or hf[0] != "=" or d not in (0, 1):
                return f"REJECTED: step {n}: the first premise has no equation head", have
            lhs, rhs = hf[1 + d], hf[2 - d]
            target = hi if slot == -1 else (bi[slot] if 0 <= slot < len(bi) else None)
            if target is None or not path:
                return f"REJECTED: step {n}: no such literal or position", have
            if not isinstance(path, list) or any(not isinstance(q, int) or q < 0 for q in path):
                # a negative index would reach the symbol name itself, not an argument
                return f"REJECTED: step {n}: a position is a list of argument numbers", have
            try:
                sub = target
                for q in path:
                    sub = sub[1 + q]
            except (IndexError, TypeError):
                return f"REJECTED: step {n}: no such position", have
            if sub[0] == "?":
                return f"REJECTED: step {n}: superposition into a variable", have
            s = unify(rename(lhs, "f"), rename(sub, "i"), {})
            if s is None:
                return f"REJECTED: step {n}: the equation side and the subterm do not unify", have

            def put(t, p, x):
                if not p:
                    return x
                return t[:1 + p[0]] + (put(t[1 + p[0]], p[1:], x),) + t[2 + p[0]:]
            newlit = put(rename(target, "i"), path, rename(rhs, "f"))
            head = subst(newlit, s) if slot == -1 else (subst(rename(hi, "i"), s) if hi is not None else None)
            body = [subst(newlit if q == slot else rename(a, "i"), s) for q, a in enumerate(bi)] + [subst(rename(a, "f"), s) for a in bf]
            if st.get("sim"):
                # simultaneous superposition: every other occurrence of the rewritten instance in the
                # target clause goes too; the equation's own conditions stay as they are
                u, v = subst(rename(sub, "i"), s), subst(rename(rhs, "f"), s)

                def rall(t):
                    if t == u:
                        return v
                    if t[0] == "?":
                        return t
                    return t[:1] + tuple(rall(a) for a in t[1:])
                head = rall(head) if head is not None else None
                body = [rall(a) for a in body[:len(bi)]] + body[len(bi):]
            if not clause_variant(cl, (head, body)):
                return f"REJECTED: step {n}: not a variant of the superposition", have
        elif st.get("rule") == "eqres":
            c, k = st["from"]
            if c not in have:
                return f"REJECTED: step {n}: a premise is not established earlier", have
            hc, bc = have[c]
            if not 0 <= k < len(bc) or bc[k][0] != "=":
                return f"REJECTED: step {n}: no negative equation there", have
            s = unify(bc[k][1], bc[k][2], {})
            if s is None:
                return f"REJECTED: step {n}: the sides do not unify", have
            res = (subst(hc, s) if hc is not None else None, [subst(a, s) for q, a in enumerate(bc) if q != k])
            if not clause_variant(cl, res):
                return f"REJECTED: step {n}: not a variant of the equality resolvent", have
        else:
            i, j, k = st["from"]
            if i not in have or j not in have:
                return f"REJECTED: step {n}: a premise is not established earlier", have
            (hi, bi), (hj, bj) = have[i], have[j]
            if hi is None or not 0 <= k < len(bj):
                return f"REJECTED: step {n}: no such head or body literal", have
            good = False
            # an equation head may be read either way round (l = r gives r = l)
            for h in [hi] + ([("=", hi[2], hi[1])] if hi[0] == "=" else []):
                s = unify(rename(h, "i"), rename(bj[k], "j"), {})
                if s is None:
                    continue
                res = (subst(rename(hj, "j"), s) if hj is not None else None,
                       [subst(rename(a, "j"), s) for q, a in enumerate(bj) if q != k] + [subst(rename(a, "i"), s) for a in bi])
                if clause_variant(cl, res):
                    good = True
                    break
            if not good:
                return f"REJECTED: step {n}: not a variant of the resolvent of the head and the body literal", have
        have[st["id"]] = cl
    return None, have


def check_hyper(cls, steps):
    """a hyperresolution proof: each step instantiates a clause's head from parents for its body
    literals; returns None when it ends in the empty conclusion, else the rejection"""
    have = {}
    for n, st in enumerate(steps):
        rule = cls.get(st["rule"])
        if rule is not None and "unfold" in st:
            rule = unfold_clause(cls, rule, st["unfold"])
        if rule is None:
            return f"REJECTED: step {n}: no clause {st['rule']}"
        head, body = rule
        par = st["parents"]
        if any(p not in have for p in par):
            return f"REJECTED: step {n}: a parent is not established earlier"
        if len(par) != len(body):
            return f"REJECTED: step {n}: {len(par)} parents for {len(body)} body literals of {st['rule']}"
        s = {}
        for k, (lit, p) in enumerate(zip(body, par)):
            s = unify(rename(lit, "r"), rename(have[p], k), s)
            if s is None:
                return f"REJECTED: step {n}: body literal {k} of {st['rule']} does not unify with its parent"
        last = n == len(steps) - 1
        if st["atom"] is None:
            if head is not None or not last:
                return f"REJECTED: step {n}: an empty conclusion needs a clause without a head, as the last step"
            return None
        if head is None:
            return f"REJECTED: step {n}: {st['rule']} has no head"
        atom = from_json(st["atom"])
        if not instance(atom, subst(rename(head, "r"), s)):
            return f"REJECTED: step {n}: atom is not an instance of the head of {st['rule']} under the unifier"
        have[st["id"]] = atom
    return "REJECTED: no empty conclusion"


def main():
    prob, pf = sys.argv[1], sys.argv[2]
    root = sys.argv[sys.argv.index("--root") + 1] if "--root" in sys.argv else os.path.dirname(os.path.dirname(os.path.dirname(prob)))
    cls = read_problem(prob, root)
    steps = json.load(open(pf))
    if steps and ("input" in steps[0] or "from" in steps[0]):
        return check_resolution(cls, steps)
    err = check_hyper(cls, steps)
    print(err or "CHECKED")
    return 1 if err else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (AssertionError, KeyError, IndexError, TypeError, ValueError, RecursionError) as e:
        print(f"REJECTED: malformed proof ({type(e).__name__})")
        sys.exit(1)
