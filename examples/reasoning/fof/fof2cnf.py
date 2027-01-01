"""First-order problem (TPTP fof) to clause form, with a certificate that check_fof.py checks.

usage: python3 fof2cnf.py PROBLEM.p --root TPTP_DIR OUT.p CERT.json [--sine TOL:DEPTH[:GEN]] [--no-simp]

Steps, per input formula (the conjecture is negated first):
  1. negation normal form, by the fixed rules in nnf() below (check_fof.py has its own copy of them);
  2. Skolemization: every bound variable gets a fresh name X<n>; every existential variable becomes a fresh
     function sK<n> applied to the universal variables that the existential subformula depends on;
  3. clause form by distribution, with a fresh predicate sP<n>(free vars) naming a subformula whenever a
     disjunction would multiply out to too many clauses; the name gets the clauses of  ~sP<n>(..) | subformula.
Clauses that are tautologies are dropped and repeated literals merged; dropping a clause never makes an
unsatisfiable set satisfiable, so the output is unsatisfiable only if the input problem is.
Then (unless --no-simp) the clauses are simplified: equality resolution on X != t (X not in t), constants made
equal by ground unit equations rewritten to one representative, unit resolution with ground units (clauses a
unit subsumes left out), axioms that only define an otherwise unused predicate left out, and clauses with a
pure predicate left out. Each step keeps a consequence or leaves clauses out; the certificate records every
kept clause's clause before simplification and its steps, and check_fof.py replays them. The work is capped:
a clause that would grow past SIMP_NODES keeps its earlier form, and the passes over the whole clause set
share a budget of SIMP_WORK term nodes, past which a pass stops (constants are merged only if all of their
rewriting fits), so no input makes this step quadratic or worse.

The certificate holds, for each formula, the Skolemized formula with named subformulas replaced by their
predicates, the definitions, and the source of every output clause. check_fof.py rebuilds the normal form
from the problem itself and checks the Skolem functions, the definitions and every clause against it.
"""
import itertools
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
        if any(not cs for cs, _ in parts):   # a part that is true makes the whole disjunction true
            return [], ("or", [ga for _, ga in parts])
        # one union per output clause (folding part by part rebuilt the growing clause at every part: quadratic
        # in the number of disjuncts)
        out = [frozenset().union(*combo) for combo in itertools.product(*(cs for cs, _ in parts))]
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


def sine(items, tol, depth, gen=0):
    """SInE axiom selection (Hoder and Voronkov 2011): a symbol triggers a formula when it is at most tol times
    as common as the formula's rarest symbol, or (Vampire's generality threshold) occurs in fewer than gen
    formulas; start from the conjecture's symbols and follow triggers depth times. Leaving formulas out never
    makes an unsatisfiable problem satisfiable, so the clauses stay sound."""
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
            if occ[x] <= tol * lo or occ[x] < gen:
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


# ---------- simplification after clause form (check_fof.py replays every step) ----------
def asub(a, env):
    if a[0] == "eq":
        return ("eq", subst(a[1], env), subst(a[2], env))
    return ("atom", a[1], tuple(subst(x, env) for x in a[2]))


def crw_t(t, c, d):
    if t[0] == "var":
        return t
    if t[1] == c and not t[2]:
        return ("fn", d, ())
    return ("fn", t[1], tuple(crw_t(x, c, d) for x in t[2]))


def crw_a(a, c, d):
    if a[0] == "eq":
        return ("eq", crw_t(a[1], c, d), crw_t(a[2], c, d))
    return ("atom", a[1], tuple(crw_t(x, c, d) for x in a[2]))


def consts_t(t, acc):
    if t[0] == "fn":
        if not t[2]:
            acc.add(t[1])
        for x in t[2]:
            consts_t(x, acc)
    return acc


def consts(lits):
    acc = set()
    for _, a in lits:
        for x in ((a[1], a[2]) if a[0] == "eq" else a[2]):
            consts_t(x, acc)
    return acc


SIMP_NODES = 20_000   # a simplified clause larger than this (term nodes) keeps its earlier form
SIMP_WORK = 4_000_000 # term nodes visited by the passes over the whole clause set; past it a pass stops early


class Budget:
    """Work counted in term nodes visited. Every pass that rescans the clause set charges it and stops (keeping
    what it has, which is always a sound clause set) once it is spent, so no input makes simplification
    quadratic or worse."""
    def __init__(self, n=None):
        self.left = SIMP_WORK if n is None else n

    def take(self, n):
        self.left -= n
        return self.left >= 0


def tsize(t):
    return 1 if t[0] == "var" else 1 + sum(tsize(x) for x in t[2])


def tsize_sub(t, x, n):
    """the size of t with the variable x replaced by a term of n nodes (without building it)"""
    if t[0] == "var":
        return n if t[1] == x else 1
    return 1 + sum(tsize_sub(a, x, n) for a in t[2])


def lsize_sub(lits, x, n):
    return sum(sum(tsize_sub(y, x, n) for y in ((a[1], a[2]) if a[0] == "eq" else a[2])) + 1 for _, a in lits)


def lsize(lits):
    return sum(sum(tsize(x) for x in ((a[1], a[2]) if a[0] == "eq" else a[2])) + 1 for _, a in lits)


def eqres(lits, steps, budget):
    """x != t with x a variable not in t: the clause holds with x := t and the literal dropped (equality
    resolution); t != t literals are dropped (they are false). Returns None for a tautology (t = t).
    Each step rescans the clause, and that work is charged to the budget: once it is spent, the clause stays
    as it is."""
    while budget.take(lsize(lits) + len(lits)):
        hit = None
        for sg, a in sorted(lits, key=lambda l: (pf(l[1]), l[0])):   # a fixed order, so the output is the same every run
            if not sg and a[0] == "eq":
                for x, t in ((a[1], a[2]), (a[2], a[1])):
                    if x[0] == "var" and x[1] not in tvars(t, {}):
                        hit = (sg, a, x[1], t)
                        break
            if hit:
                break
        if not hit:
            break
        sg, a, x, t = hit
        rest = [(s2, b) for s2, b in lits if (s2, b) != (sg, a)]
        nt = tsize(t)
        if sum(lsize_sub([l], x, nt) for l in rest) > SIMP_NODES:   # size after x := t, counted first:
            break                        # chained X != f(Y, Y) literals can grow a term exponentially, stop here
        nxt = frozenset((s2, asub(b, {x: t})) for s2, b in rest)
        lits = nxt
        steps.append(["eqres", x, pt(t)])
    if any(not sg and a[0] == "eq" and a[1] == a[2] for sg, a in lits):
        lits = frozenset(l for l in lits if not (not l[0] and l[1][0] == "eq" and l[1][1] == l[1][2]))
        steps.append(["refl"])
    if any(sg and a[0] == "eq" and a[1] == a[2] for sg, a in lits):
        return None
    return lits


def simplify(clauses):
    """clauses: [(lits, src)] -> (kept [(lits, src, pre_lits, steps)], units [(name, src, lits)])"""
    budget = Budget()
    work = []
    for lits, src in clauses:
        steps = []
        out = eqres(lits, steps, budget)
        if out is not None:
            work.append([out, src, lits, steps])
    # constants made equal by ground unit clauses c = d: rewrite each to one representative and drop the unit
    occ = {}
    for w in work:
        for c in consts(w[0]):
            occ[c] = occ.get(c, 0) + 1
    sizes = [lsize(w[0]) for w in work]
    budget.take(sum(sizes))
    cand = []
    for k, w in enumerate(work):
        if len(w[0]) == 1:
            (sg, a), = w[0]
            if sg and a[0] == "eq" and all(t[0] == "fn" and not t[2] for t in (a[1], a[2])) and a[1] != a[2]:
                cand.append(k)
    adj = {}
    for j, k in enumerate(cand):
        (_, a), = work[k][0]
        c, d = a[1][1], a[2][1]
        adj.setdefault(c, []).append((d, j, 0))
        adj.setdefault(d, []).append((c, j, 1))
    parent, depth, seen = {}, {}, set()
    for c in sorted(adj, key=lambda x: (-occ.get(x, 0), x)):
        if c in seen:
            continue
        seen.add(c); depth[c] = 0; queue = [c]
        while queue:
            n = queue.pop(0)
            for m, j, di in adj[n]:
                if m not in seen:
                    seen.add(m); parent[m] = (n, j, 1 - di); depth[m] = depth[n] + 1; queue.append(m)   # rewrite m -> n
    # each rewrite step rebuilds its clause, and a constant k hops from its representative takes k steps:
    # if that work would pass the budget, merge nothing (the unit clauses then stay as ordinary clauses)
    cost = 0
    for k, w in enumerate(work):
        hops = sum(depth[c] for c in consts(w[0]) if c in parent)
        cost += hops * sizes[k]
    if not budget.take(cost):
        cand, parent = [], {}
    units, unit_ix, uname = [], set(), {}
    for j, k in enumerate(cand):
        w = work[k]
        nm = f"u{len(units) + 1}"
        units.append((nm, w[1], w[0], w[2], list(w[3])))
        unit_ix.add(k); uname[j] = nm
    parent = {m: (n, uname[j], di) for m, (n, j, di) in parent.items()}
    kept = []
    for k, w in enumerate(work):
        if k in unit_ix:
            continue
        lits, steps = w[0], w[3]
        while True:
            todo = sorted(c for c in consts(lits) if c in parent)
            if not todo:
                break
            c = todo[0]; n, nm, di = parent[c]
            lits = frozenset((sg, crw_a(a, c, n)) for sg, a in lits)
            steps.append(["rw", nm, di])
        if steps and steps[-1][0] == "rw":
            lits = eqres(lits, steps, budget)
            if lits is None:
                continue
        kept.append((lits, w[1], w[2], steps))
    # ground unit clauses: a clause with the same literal is subsumed (left out), and the opposite literal is
    # resolved away (unit resolution); repeated while new units appear
    ulit = {}          # (sign, atom) -> unit name
    def is_ground(a):
        return not (tvars(a[1], {}) or tvars(a[2], {})) if a[0] == "eq" else not any(tvars(x, {}) for x in a[2])
    changed = True
    while changed and budget.take(sum(lsize(k[0]) for k in kept)):
        changed = False
        for k, (lits, src, pre, steps) in enumerate(kept):
            if len(lits) == 1:
                (l,) = lits
                if l not in ulit and is_ground(l[1]):
                    nm = f"u{len(units) + 1}"
                    units.append((nm, src, lits, pre, list(steps)))
                    ulit[l] = nm
                    changed = True
        nxt = []
        for lits, src, pre, steps in kept:
            if len(lits) > 1 and any(l in ulit for l in lits):
                changed = True
                continue                  # subsumed by a unit
            opp = sorted((ulit[(not sg, a)], (sg, a)) for sg, a in lits if (not sg, a) in ulit)
            if opp:                       # all at once: one copy of the clause, not one per unit
                lits = lits - {l for _, l in opp}
                steps = steps + [["ur", nm] for nm, _ in opp]
                changed = True
            nxt.append((lits, src, pre, steps))
        kept = nxt
    # pure predicates: a clause with a predicate that occurs with one sign only can be left out
    # (leaving clauses out never makes an unsatisfiable set satisfiable)
    while budget.take(sum(len(k[0]) for k in kept) + 1):
        pol = {}
        for lits, *_ in kept:
            for sg, a in lits:
                if a[0] == "atom":
                    pol.setdefault(a[1], set()).add(sg)
        pure = {p for p, v in pol.items() if len(v) == 1}
        if not pure:
            break
        kept = [k for k in kept if not any(a[0] == "atom" and a[1] in pure for _, a in k[0])]
    return kept, [(u[0], u[1], u[2], u[3], u[4]) for u in units]


def unused_definitions(items):
    """Indices of axioms  ! [X..] : (p(X..) <=> phi)  whose predicate p occurs in no other formula and not in phi.
    Leaving such a formula out keeps the problem's satisfiability either way (p can be read as phi), and leaving
    formulas out never makes an unsatisfiable problem satisfiable. Repeated until none is left."""
    def body(f):
        vs = []
        while f[0] == "all":
            vs += f[1]; f = f[2]
        return vs, f
    def head(f, vs):
        if f[0] != "atom":
            return None
        args = [a[1] if a[0] == "var" else None for a in f[2]]
        if None in args or len(set(args)) != len(args) or set(args) != set(vs):
            return None
        return f[1]
    drop = set()
    budget = Budget()
    size = sum(fnodes(it[2]) for it in items)
    while budget.take(size):
        cnt = {}
        syms_of = {}
        for i, it in enumerate(items):
            if i in drop:
                continue
            ps = preds(it[2], set())
            syms_of[i] = ps
            for q in ps:
                cnt[q] = cnt.get(q, 0) + 1
        new = set()
        for i, it in enumerate(items):
            if i in drop or it[1] in ("conjecture", "negated_conjecture"):
                continue
            vs, f = body(it[2])
            if f[0] != "iff":
                continue
            for a, b in ((f[1], f[2]), (f[2], f[1])):
                p = head(a, vs)
                if p and cnt.get(p) == 1 and p not in preds(b, set()) and free_ok(b, vs):
                    new.add(i)
                    break
        if not new:
            return drop
        drop |= new
    return drop


def preds(f, acc):
    k = f[0]
    if k == "atom":
        acc.add(f[1])
    elif k in ("not",):
        preds(f[1], acc)
    elif k in ("and", "or"):
        for g in f[1]:
            preds(g, acc)
    elif k in ("all", "ex"):
        preds(f[2], acc)
    elif k in ("imp", "iff", "xor", "nand", "nor"):
        preds(f[1], acc); preds(f[2], acc)
    return acc


def fnodes(f):
    """formula size in nodes, terms included (what one scan of the formula visits)"""
    k = f[0]
    if k == "atom":
        return 1 + sum(tsize(a) for a in f[2])
    if k == "eq":
        return 1 + tsize(f[1]) + tsize(f[2])
    if k == "not":
        return 1 + fnodes(f[1])
    if k in ("and", "or"):
        return 1 + sum(fnodes(g) for g in f[1])
    if k in ("all", "ex"):
        return 1 + fnodes(f[2])
    if k in ("imp", "iff", "xor", "nand", "nor"):
        return 1 + fnodes(f[1]) + fnodes(f[2])
    return 1


def free_ok(f, vs):
    return set(fvars_any(f, set(), frozenset())) <= set(vs)


def fvars_any(f, acc, bound):
    k = f[0]
    if k in ("atom",):
        for a in f[2]:
            acc |= set(tvars(a, {})) - bound
    elif k == "eq":
        acc |= (set(tvars(f[1], {})) | set(tvars(f[2], {}))) - bound
    elif k == "not":
        fvars_any(f[1], acc, bound)
    elif k in ("and", "or"):
        for g in f[1]:
            fvars_any(g, acc, bound)
    elif k in ("all", "ex"):
        fvars_any(f[2], acc, bound | set(f[1]))
    elif k in ("imp", "iff", "xor", "nand", "nor"):
        fvars_any(f[1], acc, bound); fvars_any(f[2], acc, bound)
    return acc


def convert(path, root, sine_opt=None, simp=True):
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
    if simp:
        gone = unused_definitions(items)
        items = [it for i, it in enumerate(items) if i not in gone]
    for name, role, f, idx in items:
        neg = role == "conjecture"
        g = ("not", f) if neg else f
        s = cv.sk(nnf(g, True, budget), {}, [])
        sid = len(sources)
        cs, sa = cv.cnf(s, sid)
        for c in cs:
            cv.clauses.append((c, ("src", sid)))
        sources.append({"name": name, "index": idx, "role": role, "negated": neg, "formula": pf(sa)})
    def body(lits):
        lits = sorted(lits, key=lambda l: (pf(l[1]), l[0]))
        return " | ".join(plit(l) for l in lits) if lits else "$false"
    base = [(frozenset(lits), src) for lits, src in cv.clauses
            if not any((not s, a) in lits for s, a in lits)]          # tautologies dropped
    if simp:
        kept, units = simplify(base)
    else:
        kept, units = [(lits, src, lits, []) for lits, src in base], []
    out, seen, cert_cl = [], set(), []
    for lits, src, pre, steps in kept:
        if any((not s, a) in lits for s, a in lits) or lits in seen:
            continue                      # tautology or repeated clause
        seen.add(lits)
        nm = f"c{len(out) + 1}"
        if src[0] == "src":
            role = "negated_conjecture" if sources[src[1]]["negated"] else "axiom"
        else:
            role = "plain"
        out.append(f"cnf({nm},{role},( {body(lits)} )).")
        cert_cl.append([nm, src[0], src[1]] + ([body(pre), steps] if steps else []))
    cert = {"problem": os.path.relpath(path, root), "sources": sources,
            "defs": [{"pred": p, "args": ys, "formula": pf(g)} for p, ys, g in cv.defs],
            "clauses": cert_cl,
            "units": [[nm, src[0], src[1], body(pre), steps] for nm, src, lits, pre, steps in units]}
    return "\n".join(out) + "\n", cert


def main(argv):
    path = argv[0]
    root = argv[argv.index("--root") + 1] if "--root" in argv else os.path.dirname(path)
    sine_opt = None
    if "--sine" in argv:   # --sine TOL:DEPTH[:GEN]
        parts = argv[argv.index("--sine") + 1].split(":")
        sine_opt = (float(parts[0]), int(parts[1]) if len(parts) > 1 and parts[1] else 1000,
                    int(parts[2]) if len(parts) > 2 else 0)
    rest = [a for i, a in enumerate(argv[1:], 1) if a not in ("--root", "--sine", "--no-simp") and argv[i - 1] not in ("--root", "--sine")]
    out_p, cert_p = rest[0], rest[1]
    import threading
    sys.setrecursionlimit(200000)
    threading.stack_size(1 << 29)
    res = []
    simp = "--no-simp" not in argv
    th = threading.Thread(target=lambda: res.append(convert(path, root, sine_opt, simp)))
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
