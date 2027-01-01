"""First-order problem (TPTP fof) to clause form, with a certificate that check_fof.py checks.

usage: python3 fof2cnf.py PROBLEM.p --root TPTP_DIR OUT.p CERT.json

Steps, per input formula (the conjecture is negated first):
  1. negation normal form, by the fixed rules in nnf() below (check_fof.py has its own copy of them);
  2. Skolemization: every bound variable gets a fresh name X<n>; every existential variable becomes a fresh
     function sK<n> applied to the universal variables that the existential subformula depends on;
  3. clause form by distribution, with a fresh predicate sP<n>(free vars) naming a subformula whenever a
     disjunction would multiply out to too many clauses; the name gets the clauses of  ~sP<n>(..) | subformula.
Clauses that are tautologies are dropped and repeated literals merged; dropping a clause never makes an
unsatisfiable set satisfiable, so the output is unsatisfiable only if the input problem is.

The certificate holds, for each formula, the Skolemized formula with named subformulas replaced by their
predicates, the definitions, and the source of every output clause. check_fof.py rebuilds the normal form
from the problem itself and checks the Skolem functions, the definitions and every clause against it.
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fofparse  # noqa: E402

LIMIT = 48          # a disjunction that multiplies out past this many clauses names its largest parts
NNF_CAP = 400_000    # nodes; past this the conversion gives up rather than run out of memory


class TooBig(Exception):
    pass


# ---------- negation normal form (same rules as check_fof.nnf) ----------
def nnf(f, pos, budget):
    budget[0] -= 1
    if budget[0] < 0:
        raise TooBig("negation normal form too large")
    k = f[0]
    if k in ("atom", "eq"):
        return f if pos else ("not", f)
    if k == "true":
        return f if pos else ("false",)
    if k == "false":
        return f if pos else ("true",)
    if k == "not":
        return nnf(f[1], not pos, budget)
    if k in ("and", "or"):
        kk = k if pos else ("or" if k == "and" else "and")
        return (kk, [nnf(g, pos, budget) for g in f[1]])
    if k in ("all", "ex"):
        kk = k if pos else ("ex" if k == "all" else "all")
        return (kk, list(f[1]), nnf(f[2], pos, budget))
    a, b = f[1], f[2]
    if k == "imp":
        return ("or", [nnf(a, False, budget), nnf(b, True, budget)]) if pos else \
               ("and", [nnf(a, True, budget), nnf(b, False, budget)])
    if k == "nand":
        return nnf(("not", ("and", [a, b])), pos, budget)
    if k == "nor":
        return nnf(("not", ("or", [a, b])), pos, budget)
    if k == "xor":
        k, pos = "iff", not pos
    if k == "iff":
        if pos:
            return ("and", [("or", [nnf(a, False, budget), nnf(b, True, budget)]),
                            ("or", [nnf(a, True, budget), nnf(b, False, budget)])])
        return ("and", [("or", [nnf(a, True, budget), nnf(b, True, budget)]),
                        ("or", [nnf(a, False, budget), nnf(b, False, budget)])])
    raise ValueError(k)


# ---------- terms ----------
def tvars(t, acc):
    if t[0] == "var":
        acc.setdefault(t[1], None)
    else:
        for a in t[2]:
            tvars(a, acc)
    return acc


def subst(t, env):
    if t[0] == "var":
        return env.get(t[1], t)
    return ("fn", t[1], tuple(subst(a, env) for a in t[2]))


def fvars(f, acc, bound=frozenset()):
    """free variables of f in order of first occurrence"""
    k = f[0]
    if k == "atom":
        for a in f[2]:
            for v in tvars(a, {}):
                if v not in bound:
                    acc.setdefault(v, None)
    elif k == "eq":
        for a in (f[1], f[2]):
            for v in tvars(a, {}):
                if v not in bound:
                    acc.setdefault(v, None)
    elif k == "not":
        fvars(f[1], acc, bound)
    elif k in ("and", "or"):
        for g in f[1]:
            fvars(g, acc, bound)
    elif k in ("all", "ex"):
        fvars(f[2], acc, bound | set(f[1]))
    return acc


class Conv:
    def __init__(self, signature):
        self.sig = signature
        self.n = 0
        self.defs = []       # (pred, [vars], abstracted formula)
        self.clauses = []    # (literals, source)

    def fresh(self, stem):
        while True:
            self.n += 1
            s = f"{stem}{self.n}"
            if s not in self.sig:
                return s

    # ---- Skolemization with renaming apart: f is in NNF; env maps old var -> term ----
    def sk(self, f, env, univ):
        k = f[0]
        if k == "atom":
            return ("atom", f[1], tuple(subst(a, env) for a in f[2]))
        if k == "eq":
            return ("eq", subst(f[1], env), subst(f[2], env))
        if k in ("true", "false"):
            return f
        if k == "not":
            return ("not", self.sk(f[1], env, univ))
        if k in ("and", "or"):
            return (k, [self.sk(g, env, univ) for g in f[1]])
        if k == "all":
            env = dict(env); new = []
            for v in f[1]:
                x = self.fresh("X"); env[v] = ("var", x); new.append(x)
            return ("all", new, self.sk(f[2], env, univ + new))
        # ex: the universal variables the subformula depends on
        dep = {}
        for v in fvars(f, {}):
            if v in env:
                tvars(env[v], dep)
        args = tuple(("var", x) for x in univ if x in dep)
        env = dict(env)
        for v in f[1]:
            env[v] = ("fn", self.fresh("sK"), args)
        return self.sk(f[2], env, univ)

    # ---- clause form: returns (clauses, abstracted formula) ----
    def cnf(self, f, src):
        k = f[0]
        if k in ("atom", "eq"):
            return [frozenset([(True, f)])], f
        if k == "not":
            return [frozenset([(False, f[1])])], f
        if k == "true":
            return [], f
        if k == "false":
            return [frozenset()], f
        if k == "all":
            cs, g = self.cnf(f[2], src)
            return cs, ("all", f[1], g)
        if k == "and":
            out, parts = [], []
            for g in f[1]:
                cs, ga = self.cnf(g, src); out += cs; parts.append(ga)
            return out, ("and", parts)
        parts = [list(self.cnf(g, src)) for g in f[1]]
        prod = 1
        for cs, _ in parts:
            prod *= max(1, len(cs))
        order = sorted(range(len(parts)), key=lambda i: -len(parts[i][0]))
        for i in order:
            if prod <= LIMIT:
                break
            cs, ga = parts[i]
            if len(cs) <= 1:
                break
            p = self.fresh("sP")
            ys = list(fvars(ga, {}))
            atom = ("atom", p, tuple(("var", y) for y in ys))
            did = len(self.defs)
            self.defs.append((p, ys, ga))
            for c in cs:
                self.clauses.append((c | {(False, atom)}, ("def", did)))
            prod //= len(cs)
            parts[i] = [[frozenset([(True, atom)])], atom]
        out = [frozenset()]
        for cs, _ in parts:
            if not cs:          # a part that is true makes the whole disjunction true
                return [], ("or", [ga for _, ga in parts])
            out = [a | b for a in out for b in cs]
        return out, ("or", [ga for _, ga in parts])


def symbols(f, acc):
    def ts(t):
        if t[0] == "fn":
            acc.add(t[1])
            for a in t[2]:
                ts(a)
    k = f[0]
    if k == "atom":
        acc.add(f[1])
        for a in f[2]:
            ts(a)
    elif k == "eq":
        ts(f[1]); ts(f[2])
    elif k == "not":
        symbols(f[1], acc)
    elif k in ("and", "or"):
        for g in f[1]:
            symbols(g, acc)
    elif k in ("all", "ex"):
        symbols(f[2], acc)
    elif k in ("imp", "iff", "xor", "nand", "nor"):
        symbols(f[1], acc); symbols(f[2], acc)
    return acc


# ---------- printing ----------
def pt(t):
    if t[0] == "var":
        return t[1]
    return t[1] + ("(" + ",".join(pt(a) for a in t[2]) + ")" if t[2] else "")


def pf(f):
    k = f[0]
    if k == "atom":
        return pt(("fn", f[1], f[2]))
    if k == "eq":
        return f"{pt(f[1])} = {pt(f[2])}"
    if k == "true":
        return "$true"
    if k == "false":
        return "$false"
    if k == "not":
        if f[1][0] == "eq":
            return f"{pt(f[1][1])} != {pt(f[1][2])}"
        return "~ " + pf(f[1])
    if k in ("and", "or"):
        op = " & " if k == "and" else " | "
        return "(" + op.join(pf(g) for g in f[1]) + ")"
    if k in ("all", "ex"):
        return ("! [" if k == "all" else "? [") + ",".join(f[1]) + "] : " + pf(f[2])
    raise ValueError(k)


def plit(l):
    s, a = l
    if a[0] == "eq":
        return f"{pt(a[1])} {'=' if s else '!='} {pt(a[2])}"
    return ("" if s else "~ ") + pf(a)


def sine(items, tol, depth):
    """SInE axiom selection (Hoder and Voronkov 2011): a symbol triggers a formula when it is at most tol times
    as common as the formula's rarest symbol; start from the conjecture's symbols and follow triggers depth
    times. Leaving formulas out never makes an unsatisfiable problem satisfiable, so the clauses stay sound."""
    syms = [symbols(f, set()) for _, _, f, _ in items]
    occ = {}
    for ss in syms:
        for x in ss:
            occ[x] = occ.get(x, 0) + 1
    trig = {}
    for i, ss in enumerate(syms):
        if not ss:
            continue
        lo = min(occ[x] for x in ss)
        for x in ss:
            if occ[x] <= tol * lo:
                trig.setdefault(x, []).append(i)
    keep = {i for i, it in enumerate(items) if it[1] in ("conjecture", "negated_conjecture", "hypothesis")}
    if not keep:
        return set(range(len(items)))
    keep |= {i for i, ss in enumerate(syms) if not ss}
    frontier = set().union(*[syms[i] for i in keep])
    seen = set(frontier)
    for _ in range(depth):
        new = set()
        for x in frontier:
            for i in trig.get(x, ()):
                if i not in keep:
                    keep.add(i); new |= syms[i]
        frontier = new - seen
        seen |= new
        if not frontier:
            break
    return keep


def convert(path, root, sine_opt=None):
    entries = fofparse.read(path, root)
    sig = set()
    for _, _, f in entries:
        symbols(f, sig)
    cv = Conv(sig)
    sources = []
    budget = [NNF_CAP]
    conj = [f for _, role, f in entries if role == "conjecture"]
    items = [(n, r, f, i) for i, (n, r, f) in enumerate(entries) if r != "conjecture"]
    if conj:   # several conjectures: their conjunction is what is negated
        items.append(("+".join(n for n, r, _ in entries if r == "conjecture"), "conjecture",
                      conj[0] if len(conj) == 1 else ("and", conj), -1))
    if sine_opt:
        kept = sine(items, *sine_opt)
        items = [it for i, it in enumerate(items) if i in kept]
    for name, role, f, idx in items:
        neg = role == "conjecture"
        g = ("not", f) if neg else f
        s = cv.sk(nnf(g, True, budget), {}, [])
        sid = len(sources)
        cs, sa = cv.cnf(s, sid)
        for c in cs:
            cv.clauses.append((c, ("src", sid)))
        sources.append({"name": name, "index": idx, "role": role, "negated": neg, "formula": pf(sa)})
    out, seen, cert_cl = [], set(), []
    for lits, src in cv.clauses:
        if any((not s, a) in lits for s, a in lits):
            continue                      # tautology
        key = frozenset(lits)
        if key in seen:
            continue
        seen.add(key)
        lits = sorted(lits, key=lambda l: (pf(l[1]), l[0]))
        nm = f"c{len(out) + 1}"
        if src[0] == "src":
            role = "negated_conjecture" if sources[src[1]]["negated"] else "axiom"
        else:
            role = "plain"
        body = " | ".join(plit(l) for l in lits) if lits else "$false"
        out.append(f"cnf({nm},{role},( {body} )).")
        cert_cl.append([nm, src[0], src[1]])
    cert = {"problem": os.path.relpath(path, root), "sources": sources,
            "defs": [{"pred": p, "args": ys, "formula": pf(g)} for p, ys, g in cv.defs],
            "clauses": cert_cl}
    return "\n".join(out) + "\n", cert


def main(argv):
    path = argv[0]
    root = argv[argv.index("--root") + 1] if "--root" in argv else os.path.dirname(path)
    sine_opt = None
    if "--sine" in argv:   # --sine TOL:DEPTH
        t, _, d = argv[argv.index("--sine") + 1].partition(":")
        sine_opt = (float(t), int(d or 1000))
    rest = [a for i, a in enumerate(argv[1:], 1) if a not in ("--root", "--sine") and argv[i - 1] not in ("--root", "--sine")]
    out_p, cert_p = rest[0], rest[1]
    import threading
    sys.setrecursionlimit(200000)
    threading.stack_size(1 << 29)
    res = []
    th = threading.Thread(target=lambda: res.append(convert(path, root, sine_opt)))
    th.start(); th.join()
    if not res:
        sys.exit(2)
    txt, cert = res[0]
    with open(out_p, "w") as fh:
        fh.write(txt)
    with open(cert_p, "w") as fh:
        json.dump(cert, fh)
    print(f"% clauses {len(cert['clauses'])} definitions {len(cert['defs'])}")


if __name__ == "__main__":
    main(sys.argv[1:])
