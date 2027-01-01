"""Checks that a clause set from fof2cnf.py is unsatisfiable only if the first-order problem is.

usage: python3 check_fof.py PROBLEM.p OUT.p CERT.json --root TPTP_DIR     (last line: CHECKED or FAILED: why)

This file shares only the TPTP reader with fof2cnf.py. For each source formula in the certificate it
  - builds the formula itself from the problem (the conjecture, or the conjunction of several, negated),
  - puts it in negation normal form by its own copy of the rules,
  - expands the certificate's named subformulas back (each name fresh, its arguments exactly the free
    variables of the subformula it names, used once) and matches the result node for node against the
    normal form: universal variables are renamed apart, and every existential variable is replaced
    everywhere by one term f(args) with f a fresh function used for nothing else and args distinct
    universal variables in scope that include every variable the existential subformula depends on.
Then every clause of OUT.p must follow propositionally from the formula or definition the certificate
names as its source: making the clause's literals false must make that formula false in three-valued
(Kleene) evaluation. Given a model of the problem, interpreting each Skolem function as a choice and each
name as its subformula gives a model of every clause, so a refutation of OUT.p refutes the problem.
A clause the converter simplified is checked in two parts: its clause before simplification must follow from
its source as above, and replaying the recorded steps (equality resolution, dropping t != t, unit resolution
and constant rewriting with certified ground units, each unit itself checked against its own source first)
must give exactly the clause in OUT.p. Each step keeps a consequence of what it starts from and the units it
uses, so every clause of OUT.p still holds in the model above.
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fofparse  # noqa: E402


class Bad(Exception):
    pass


def norm(f, pos):
    t = f[0]
    if t == "atom" or t == "eq":
        return f if pos else ("not", f)
    if t == "true" or t == "false":
        if pos:
            return f
        return ("false",) if t == "true" else ("true",)
    if t == "not":
        return norm(f[1], not pos)
    if t == "and" or t == "or":
        same = t if pos else {"and": "or", "or": "and"}[t]
        return (same, [norm(g, pos) for g in f[1]])
    if t == "all" or t == "ex":
        same = t if pos else {"all": "ex", "ex": "all"}[t]
        return (same, list(f[1]), norm(f[2], pos))
    a, b = f[1], f[2]
    if t == "imp":
        return norm(("or", [("not", a), b]), pos)
    if t == "nand":
        return norm(("or", [("not", a), ("not", b)]), pos)
    if t == "nor":
        return norm(("and", [("not", a), ("not", b)]), pos)
    if t == "xor":
        return norm(("iff", a, b), not pos)
    if t == "iff":
        if pos:
            return ("and", [("or", [norm(a, False), norm(b, True)]), ("or", [norm(a, True), norm(b, False)])])
        return ("and", [("or", [norm(a, True), norm(b, True)]), ("or", [norm(a, False), norm(b, False)])])
    raise Bad("unknown connective " + t)


def frz(t):
    return (t[1],) if t[0] == "var" else (t[1], tuple(frz(a) for a in t[2]), 0)


def tv(t, out):
    if t[0] == "var":
        out.add(t[1])
    else:
        for a in t[2]:
            tv(a, out)
    return out


def free(f, bound=frozenset(), out=None):
    out = set() if out is None else out
    t = f[0]
    if t == "atom":
        for a in f[2]:
            out |= tv(a, set()) - bound
    elif t == "eq":
        out |= (tv(f[1], set()) | tv(f[2], set())) - bound
    elif t == "not":
        free(f[1], bound, out)
    elif t in ("and", "or"):
        for g in f[1]:
            free(g, bound, out)
    elif t in ("all", "ex"):
        free(f[2], bound | set(f[1]), out)
    return out


def syms(f, out):
    def ts(t):
        if t[0] == "fn":
            out.add(t[1])
            for a in t[2]:
                ts(a)
    t = f[0]
    if t == "atom":
        out.add(f[1])
        for a in f[2]:
            ts(a)
    elif t == "eq":
        ts(f[1]); ts(f[2])
    elif t == "not":
        syms(f[1], out)
    elif t in ("and", "or"):
        for g in f[1]:
            syms(g, out)
    elif t in ("all", "ex"):
        syms(f[2], out)
    elif t in ("imp", "iff", "xor", "nand", "nor"):
        syms(f[1], out); syms(f[2], out)
    return out


class Cell:                       # an existential variable of the normal form
    def __init__(self, scope, owner):
        self.term, self.scope, self.owner = None, scope, owner


class Matcher:
    def __init__(self, sig, sk_owner, bound_names):
        self.sig, self.sk, self.bound = sig, sk_owner, bound_names
        self.cells = []           # (cell, the existential subformula, env at that point)

    def term(self, n, s, env):
        if n[0] == "var":
            img = env.get(n[1])
            if img is None:
                raise Bad("free variable " + n[1])
            if isinstance(img, Cell):
                if img.term is None:
                    if s[0] != "fn" or s[1] in self.sig:
                        raise Bad("existential variable not replaced by a fresh function")
                    if self.sk.setdefault(s[1], img.owner) is not img.owner:
                        raise Bad("Skolem function used twice: " + s[1])
                    names = [a[1] if a[0] == "var" else None for a in s[2]]
                    if None in names or len(set(names)) != len(names) or not set(names) <= img.scope:
                        raise Bad("Skolem arguments must be distinct universal variables in scope: " + s[1])
                    img.term = s
                    return
                img = img.term
            if frz(img) != frz(s):
                raise Bad("term mismatch")
            return
        if s[0] != "fn" or s[1] != n[1] or len(s[2]) != len(n[2]):
            raise Bad(f"symbol mismatch {n[1]}")
        for a, b in zip(n[2], s[2]):
            self.term(a, b, env)

    def form(self, n, s, env, scope):
        t = n[0]
        if t == "ex":
            env = dict(env)
            for v in n[1]:
                c = Cell(scope, object())
                env[v] = c
                self.cells.append((c, n, env))
            return self.form(n[2], s, env, scope)
        if s[0] != t:
            raise Bad(f"shape mismatch {t} vs {s[0]}")
        if t in ("true", "false"):
            return
        if t == "atom":
            if s[1] != n[1] or len(s[2]) != len(n[2]):
                raise Bad("predicate mismatch " + n[1])
            for a, b in zip(n[2], s[2]):
                self.term(a, b, env)
            return
        if t == "eq":
            self.term(n[1], s[1], env); self.term(n[2], s[2], env)
            return
        if t == "not":
            return self.form(n[1], s[1], env, scope)
        if t in ("and", "or"):
            if len(n[1]) != len(s[1]):
                raise Bad("arity mismatch")
            for a, b in zip(n[1], s[1]):
                self.form(a, b, env, scope)
            return
        if t == "all":
            if len(n[1]) != len(s[1]):
                raise Bad("quantifier mismatch")
            env = dict(env)
            for v, w in zip(n[1], s[1]):
                if w in self.bound:
                    raise Bad("bound variable not renamed apart: " + w)
                self.bound.add(w)
                env[v] = ("var", w)
            return self.form(n[2], s[2], env, scope | set(s[1]))
        raise Bad("unexpected " + t)

    def finish(self):
        for c, n, env in self.cells:
            if c.term is None:
                continue
            need = set()
            for w in free(n):
                img = env[w]
                if isinstance(img, Cell):
                    if img.term is not None:
                        tv(img.term, need)
                else:
                    tv(img, need)
            have = {a[1] for a in c.term[2]}
            if not need <= have:
                raise Bad(f"Skolem function {c.term[1]} misses arguments {sorted(need - have)}")


def kleene(f, val):
    t = f[0]
    if t in ("atom", "eq"):
        return val.get(frz_atom(f))
    if t == "not":
        v = kleene(f[1], val)
        return None if v is None else not v
    if t == "true":
        return True
    if t == "false":
        return False
    if t == "all":
        return kleene(f[2], val)
    if t == "and":
        res = True
        for g in f[1]:
            v = kleene(g, val)
            if v is False:
                return False
            if v is None:
                res = None
        return res
    if t == "or":
        res = False
        for g in f[1]:
            v = kleene(g, val)
            if v is True:
                return True
            if v is None:
                res = None
        return res
    raise Bad("unexpected " + t)


def frz_atom(a):
    if a[0] == "eq":
        return ("=", frz(a[1]), frz(a[2]))
    return (a[1], tuple(frz(x) for x in a[2]))


def lits(f):
    if f[0] == "all":
        f = f[2]
    if f[0] == "false":
        return []
    out = []
    for g in (f[1] if f[0] == "or" else [f]):
        if g[0] == "not":
            out.append((False, g[1]))
        elif g[0] in ("atom", "eq"):
            out.append((True, g))
        elif g[0] == "false":
            continue
        else:
            raise Bad("not a clause")
    return out


def parse_formula(text):
    p = fofparse._P(fofparse.tokens(text))
    f = p.formula()
    if p.peek() is not None:
        raise Bad("trailing text in certificate formula")
    return f


# ---- simplification steps the converter may apply after clause form (each keeps a consequence) ----
def t_sub(t, x, r):
    if t[0] == "var":
        return r if t[1] == x else t
    return ("fn", t[1], [t_sub(a, x, r) for a in t[2]])


def t_rw(t, c, d):
    if t[0] == "var":
        return t
    if t[1] == c and not t[2]:
        return ("fn", d, [])
    return ("fn", t[1], [t_rw(a, c, d) for a in t[2]])


def a_map(a, fn):
    if a[0] == "eq":
        return ("eq", fn(a[1]), fn(a[2]))
    return ("atom", a[1], [fn(x) for x in a[2]])


def replay(ls, steps, units):
    """ls: [(sign, atom)]; each step is equality resolution on x != t (x a variable not in t), dropping
    t != t literals, or rewriting a constant by a checked ground unit equation; all keep consequences."""
    i = 0
    while i < len(steps):
        st = steps[i]
        i += 1
        if st[0] == "ur":
            # a run of unit resolutions is replayed in one pass over the clause (one at a time, each pass
            # would rebuild the clause: quadratic in the clause's length); each unit must still remove a literal
            run = [st]
            while i < len(steps) and steps[i][0] == "ur":
                run.append(steps[i]); i += 1
            drop = set()
            for r in run:
                u = units.get(r[1])
                if u is None:
                    raise Bad("unit resolution with an unknown unit: " + str(r[1]))
                drop.add((not u[0], u[1]))
            keys = [(sg, frz_atom(a)) for sg, a in ls]
            present = set(keys)
            for r in run:
                usg, ua = units[r[1]]
                if (not usg, ua) not in present:
                    raise Bad("unit resolution removes no literal")
            ls = [l for l, k in zip(ls, keys) if k not in drop]
        elif st[0] == "eqres":
            x, t = st[1], parse_term(st[2])
            hit = None
            for k, (sg, a) in enumerate(ls):
                if not sg and a[0] == "eq":
                    for u, v in ((a[1], a[2]), (a[2], a[1])):
                        if u[0] == "var" and u[1] == x and frz(v) == frz(t):
                            hit = k
            if hit is None:
                raise Bad(f"no literal {x} != {st[2]} to resolve")
            if x in tv(t, set()):
                raise Bad("equality resolution with a variable that occurs in its term")
            ls = [(sg, a_map(a, lambda q: t_sub(q, x, t))) for k, (sg, a) in enumerate(ls) if k != hit]
        elif st[0] == "refl":
            ls = [(sg, a) for sg, a in ls if sg or a[0] != "eq" or frz(a[1]) != frz(a[2])]
        elif st[0] == "rw":
            u = units.get(st[1])
            if u is None or st[2] not in (0, 1) or u[0] is not True or u[1][0] != "=" \
                    or any(len(x) != 3 or x[1] for x in u[1][1:]):
                raise Bad("rewrite with an unknown unit or one that does not equate two constants: " + str(st[1]))
            c, d = u[1][1][0], u[1][2][0]
            if st[2]:
                c, d = d, c
            ls = [(sg, a_map(a, lambda q: t_rw(q, c, d))) for sg, a in ls]
        else:
            raise Bad("unknown simplification step " + str(st[0]))
        seen, out = set(), []          # a clause is a set: literals that a step made equal are one literal
        for sg, a in ls:
            k = (sg, frz_atom(a))
            if k not in seen:
                seen.add(k); out.append((sg, a))
        ls = out
    return ls


def parse_term(text):
    p = fofparse._P(fofparse.tokens(text))
    t = p.term()
    if p.peek() is not None:
        raise Bad("trailing text in a certificate term")
    return t


def check(prob, out_p, cert, root):
    entries = fofparse.read(prob, root)
    if os.path.relpath(prob, root) != cert["problem"]:
        raise Bad("certificate is for another problem")
    sig = set()
    for _, _, f in entries:
        syms(f, sig)
    conj = [(n, f) for n, r, f in entries if r == "conjecture"]
    cname = "+".join(n for n, _ in conj)
    defs = {}
    for d in cert["defs"]:
        p = d["pred"]
        if p in sig or p in defs:
            raise Bad("definition name not fresh: " + p)
        args = d["args"]
        if len(set(args)) != len(args):
            raise Bad("repeated definition argument")
        psi = parse_formula(d["formula"])
        if not free(psi) <= set(args):
            raise Bad("definition has free variables outside its arguments: " + p)
        defs[p] = [args, psi, 0]
    used = set(defs)

    def expand(f, depth=0):
        if depth > 10000:
            raise Bad("definitions nest too deep")
        t = f[0]
        if t == "atom" and f[1] in defs:
            d = defs[f[1]]
            if [a[1] if a[0] == "var" else None for a in f[2]] != d[0]:
                raise Bad("name used with other arguments: " + f[1])
            d[2] += 1
            if d[2] > 1:
                raise Bad("name used twice: " + f[1])
            return expand(d[1], depth + 1)
        if t == "not":
            return ("not", expand(f[1], depth + 1))
        if t in ("and", "or"):
            return (t, [expand(g, depth + 1) for g in f[1]])
        if t == "all":
            return ("all", f[1], expand(f[2], depth + 1))
        if t == "ex":
            raise Bad("existential quantifier left in a certificate formula")
        return f

    sk_owner = {}
    matrices = []
    known = sig | used               # built once (per source it made checking quadratic in the problem's size)
    for s in cert["sources"]:
        nm, ix = s["name"], s["index"]
        if ix == -1 and conj and nm == cname:
            g = conj[0][1] if len(conj) == 1 else ("and", [f for _, f in conj])
            want = ("not", g)
        elif 0 <= ix < len(entries) and entries[ix][0] == nm and entries[ix][1] != "conjecture":
            want = entries[ix][2]
        else:
            raise Bad("unknown source formula " + nm)
        sab = parse_formula(s["formula"])
        sfull = expand(sab)
        m = Matcher(known, sk_owner, set())
        m.form(norm(want, True), sfull, {}, frozenset())
        m.finish()
        if free(sfull):
            raise Bad("source formula not closed")
        matrices.append(sab)
    if set(sk_owner) & used:
        raise Bad("a Skolem function shares a name with a definition")
    dmat = []
    for d in cert["defs"]:
        args, psi, _ = defs[d["pred"]]
        bound = []

        def bnames(f):
            if f[0] == "all":
                bound.extend(f[1]); bnames(f[2])
            elif f[0] == "not":
                bnames(f[1])
            elif f[0] in ("and", "or"):
                for g in f[1]:
                    bnames(g)
        bnames(psi)
        if len(set(bound)) != len(bound) or set(bound) & set(args):
            raise Bad("definition's bound variables clash: " + d["pred"])
        dmat.append(("or", [("not", ("atom", d["pred"], [("var", a) for a in args])), psi]))

    with open(out_p) as fh:
        has_include = "include(" in fh.read()
    if has_include:
        raise Bad("the clause file includes another file")
    got = fofparse.read(out_p, os.path.dirname(out_p) or ".")
    clauses = {n: f for n, r, f in got}
    if len(clauses) != len(got):
        raise Bad("two clauses share a name")
    def follows(ls, kind, i, nm):
        if kind not in ("src", "def") or not isinstance(i, int) or not 0 <= i < len(matrices if kind == "src" else dmat):
            raise Bad(f"clause {nm} names an unknown source")
        mat = matrices[i] if kind == "src" else dmat[i]
        val = {}
        taut = False
        for sgn, a in ls:
            k = frz_atom(a)
            if val.get(k, not sgn) != (not sgn):
                taut = True
            val[k] = not sgn
        if not taut and kleene(mat, val) is not False:
            raise Bad(f"clause {nm} does not follow from its source")

    def derived(entry, nm):
        """the literals an entry stands for: its clause, or its clause before simplification checked against
        the source and then every step replayed"""
        kind, i = entry[1], entry[2]
        if len(entry) == 3:
            return None, kind, i
        pre = lits(parse_formula(entry[3]))
        follows(pre, kind, i, nm)
        return pre, kind, i

    units = {}
    for u in cert.get("units", []):
        nm = u[0]
        if nm in units:
            raise Bad("two units share a name")
        pre, kind, i = derived(u, nm)
        ls = replay(pre, u[4], units)   # a unit may itself come from earlier units
        if len(ls) != 1:
            raise Bad(f"unit {nm} is not a unit clause")
        sg, a = ls[0]
        if free(a if a[0] == "atom" else a):
            raise Bad(f"unit {nm} is not ground")
        units[nm] = (sg, frz_atom(a))
    src_of = {c[0]: c for c in cert["clauses"]}
    if len(src_of) != len(cert["clauses"]):
        raise Bad("certificate lists a clause twice")
    if set(clauses) != set(src_of):
        raise Bad("certificate and clause file list different clauses")
    for nm, f in clauses.items():
        e = src_of[nm]
        pre, kind, i = derived(e, nm)
        if pre is None:
            follows(lits(f), kind, i, nm)
        else:
            got_l = {(sg, frz_atom(a)) for sg, a in replay(pre, e[4], units)}
            if got_l != {(sg, frz_atom(a)) for sg, a in lits(f)}:
                raise Bad(f"clause {nm} is not what its simplification steps give")
    return len(clauses)


def main(argv):
    import threading
    root = argv[argv.index("--root") + 1] if "--root" in argv else "."
    pos = [a for i, a in enumerate(argv) if a != "--root" and (i == 0 or argv[i - 1] != "--root")]
    prob, out_p, cert_p = pos
    sys.setrecursionlimit(200000)
    threading.stack_size(1 << 29)
    res = []

    def run():
        try:
            with open(cert_p) as fh:
                cert = json.load(fh)
            n = check(prob, out_p, cert, root)
            res.append(f"CHECKED {n} clauses")
        except Bad as e:
            res.append(f"FAILED: {e}")
        except Exception as e:   # noqa: BLE001
            res.append(f"FAILED: {type(e).__name__}: {e}")
    th = threading.Thread(target=run)
    th.start(); th.join()
    print(res[0] if res else "FAILED: crashed")
    sys.exit(0 if res and res[0].startswith("CHECKED") else 1)


if __name__ == "__main__":
    main(sys.argv[1:])
