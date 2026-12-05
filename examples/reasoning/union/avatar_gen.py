"""Vampire's AVATAR proofs in general clause form, as case analysis check_gen.py accepts.

The general counterpart of replay.Avatar (which works on Horn clauses). Each Vampire clause is C under a
set A of assumptions; it prints as C | ~a for each a in A. An assumption is a component of some split
clause (a part of a clause that shares no variable with the rest), named by a propositional symbol. The
translation searches the cases: in a branch, a set T of assumed components; when some clause derived
under assumptions within T is empty, the branch is closed by replaying that derivation (each step one
inference, or a short chain, found between the named parents only); else a split clause whose guard is
within T is split with a "split" step, one branch per component, each branch carrying its refutation.
A pair of named complementary ground literals with no clause to split is split as the tautology
L | ~L."""
import re
import time

from check_gen import read_problem_gen, gen_variant
from replay import Bad, parse_clause, unfold, symbols, tptp_entries, closes, SPL, neg

import replay_gen


def tvars(t, acc):
    if t[0] == "?":
        acc.add(t[1])
    else:
        for a in t[1:]:
            tvars(a, acc)
    return acc


def sub_clause(lits, idx):
    """the clause of the literals at idx, each written once"""
    out = []
    for i in idx:
        if lits[i] not in out:
            out.append(lits[i])
    return out


class AvatarGen:
    def __init__(self, prob, root, out_text, deadline):
        self.cls = read_problem_gen(prob, root)
        self.psyms = {"="}
        for c in self.cls.values():
            for _, a in c:
                symbols(a, self.psyms)
        self.deadline = deadline
        body = out_text.split("SZS output start", 1)[1].split("SZS output end", 1)[0]
        self.order, self.ent, self.defs = [], {}, {}
        self.comp, self.splits = {}, []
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
                    clean.append((not n, unfold(a, self.defs) if self.defs else a))
            e = {"kind": "clause", "rule": rule, "A": frozenset(A), "parents": parents,
                 "input": mf.group(1).strip() if mf else None}
            if rule == "avatar_split_clause":
                src = next((p for p in parents if self.ent.get(p, {}).get("kind") == "clause"), None)
                if src is None:
                    raise Bad(f"split {name} has no source clause")
                comps = [neg(a) for a in A if a not in self.ent[src]["A"]]
                self.splits.append({"src": src, "guard": self.ent[src]["A"], "comps": comps})
                self.ent[name] = {"kind": "split"}
                continue
            if rule == "avatar_contradiction_clause":
                self.ent[name] = {"kind": "sat"}
                continue
            if any(s and a[0] == "=" and a[1] == a[2] for s, a in clean) or \
                    any((not s, a) in clean for s, a in clean):
                e["kind"] = "taut"
            else:
                syms = set()
                for _, a in clean:
                    symbols(a, syms)
                if not syms <= self.psyms:
                    raise Bad(f"clause {name} has a symbol of the other prover's own")
                e["cl"] = replay_gen.norm(list(dict.fromkeys(clean)))
            if rule == "avatar_component_clause" and e["kind"] == "clause":
                (a,) = e["A"]
                self.comp[a] = name
            self.ent[name] = e
            self.order.append(name)
        # a case no proof clause states: its clause from the definition of its name
        for sp in self.splits:
            for a in sp["comps"]:
                if a in self.comp or a[1:] not in avdef:
                    continue
                f = [(not n, unfold(x, self.defs) if self.defs else x) for n, x in parse_clause(avdef[a[1:]])]
                if a[0] == "-":
                    if len(f) != 1 or tvars(f[0][1], set()):
                        continue
                    f = [(not f[0][0], f[0][1])]
                name = "case" + a
                self.ent[name] = {"kind": "clause", "rule": "avatar_component_clause", "A": frozenset([a]),
                                  "parents": [], "input": None, "cl": replay_gen.norm(f)}
                self.comp[a] = name
                self.order.append(name)
        for sp in self.splits:
            if any(a not in self.comp for a in sp["comps"]):
                raise Bad("a case has no clause")
        self.cache, self.nodes = {}, 0

    def left(self):
        if self.deadline is not None and time.time() > self.deadline:
            raise Bad("out of time")

    def emit(self, lv, e):
        """step id of entry e at level lv (emitting its derivation if needed), or None for a tautology"""
        if e in lv["ids"]:
            return lv["ids"][e]
        x = self.ent.get(e, {})
        if x.get("kind") in ("taut", "def"):
            return None
        if x.get("kind") != "clause" or not x["A"] <= lv["T"]:
            raise Bad(f"clause {e} is not available in this case")
        c = x["cl"]
        st = {"id": e, "lits": replay_gen.lits_json(c)}
        if e in lv["ctx"]:   # passed in from the enclosing case, as that case wrote it
            st["input"], c = lv["ctx"][e]
            st["lits"] = replay_gen.lits_json(c)
        elif x["rule"] == "avatar_component_clause" and lv["new"] is not None and self.comp.get(lv["new"]) == e:
            st["input"] = "xd"
            c = lv["xd"]   # the part as the split clause writes it
            st["lits"] = replay_gen.lits_json(c)
        elif x["input"] is not None:
            if not lv["top"]:
                raise Bad(f"input {e} was not passed into this case")
            if x["input"] in self.cls and gen_variant(c, self.cls[x["input"]]):
                st["input"] = x["input"]
            else:
                src = next((n for n, d in self.cls.items() if gen_variant(c, d)), None)
                if src is None:
                    raise Bad(f"input {e} is no problem clause")
                st["input"] = src
        else:
            frm = []
            for p in x["parents"]:
                i = self.emit(lv, p)
                if i is not None and i not in frm:
                    frm.append(i)
            same = next((f for f in frm if gen_variant(c, lv["cl"][f])), None)
            if same is not None:
                lv["ids"][e] = same
                return same
            key = (e, tuple((f, tuple(lv["cl"][f])) for f in frm))
            if key not in self.cache:
                self.left()
                got = replay_gen.direct(e, c, frm, {f: lv["cl"][f] for f in frm})
                if got is None:
                    raise Bad(f"step {e}: no direct inference from its parents")
                self.cache[key] = got
            st = dict(self.cache[key])
        lv["steps"].append(st)
        lv["ids"][e] = e
        lv["cl"][e] = c
        return e

    def build(self, T, ctx, new, top=False, xd=None):
        self.nodes += 1
        if self.nodes > 4000:
            raise Bad("too many cases")
        self.left()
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
                        lv["cl"].setdefault(i, self.ent[self.comp[a]]["cl"])
                    grew = True
            if not grew:
                break
        T = lv["T"]
        # a clause derived empty under assumptions within T closes the case
        for e in self.order:
            x = self.ent[e]
            if x.get("kind") == "clause" and x["A"] <= T and x["cl"] == []:
                if top or e not in ctx:
                    self.emit(lv, e)
                    return self.finish(lv, e)
        for a in T:   # a component and its complement
            if neg(a) in T and a in self.comp and neg(a) in self.comp:
                i, j = self.emit(lv, self.comp[a]), self.emit(lv, self.comp[neg(a)])
                st = replay_gen.direct("contra", [], [i, j], {i: lv["cl"][i], j: lv["cl"][j]})
                if st is None:
                    raise Bad("a component and its complement do not clash")
                lv["steps"].append(st)
                return lv["steps"]
        cands = [sp for sp in self.splits if len(sp["comps"]) > 1 and sp["guard"] <= T and not any(a in T for a in sp["comps"])]
        if cands:
            sp = self.choose(T, cands)
            src = self.emit(lv, sp["src"])
        else:
            # a named ground literal holds or fails: split L | ~L, preferring a literal whose one case
            # closes at once
            ems = [a for a in self.comp if a[0] == "+" and neg(a) in self.comp and a not in T and neg(a) not in T
                   and self.ground_pair(a)]
            if not ems:
                raise Bad("the cases do not close")

            def closes_one(a):
                return any(x.get("kind") == "clause" and x.get("cl") == [] and (x["A"] - T) in ({a}, {neg(a)})
                           for x in self.ent.values())
            a = max(ems, key=closes_one)
            pos = self.ground_pair(a)
            sid = "em_" + a[1:]
            taut = [(True, pos), (False, pos)]
            lv["steps"].append({"id": sid, "lits": replay_gen.lits_json(taut), "rule": "taut"})
            lv["ids"][sid] = sid
            lv["cl"][sid] = taut
            src = sid
            sp = {"comps": [a, neg(a)] if self.ent[self.comp[a]]["cl"][0][0] else [neg(a), a]}
        if top:   # pass every problem clause the proof uses into the cases
            for e in self.order:
                if self.ent[e].get("input") is not None and not self.ent[e]["A"]:
                    self.emit(lv, e)
        for e in self.order:   # and every clause available here, so the cases need not derive it again
            x = self.ent[e]
            if x.get("kind") == "clause" and x["A"] <= T and x["cl"] != [] and x["rule"] != "avatar_component_clause":
                try:
                    self.emit(lv, e)
                except Bad:
                    pass
        frm = [s["id"] for s in lv["steps"]]
        posn = {i: k for k, i in enumerate(frm)}
        ctx2 = {e: (f"xp{posn[i]}", lv["cl"][i]) for e, i in lv["ids"].items() if i in posn}
        S = lv["cl"][src]
        parts = self.partition(S, [self.ent[self.comp[a]]["cl"] for a in sp["comps"]])
        subs = [self.build(T | {a}, ctx2, a, xd=sub_clause(S, part)) for a, part in zip(sp["comps"], parts)]
        lv["steps"].append({"id": "split", "lits": [], "rule": "split", "from": frm,
                            "split": frm.index(src), "parts": parts, "subs": subs})
        return lv["steps"]

    def closure(self, T):
        key = frozenset(T)
        if not hasattr(self, "_clos"):
            self._clos = {}
        got = self._clos.get(key)
        if got is not None:
            return got
        self._clos[key] = got = self._closure(T)
        return got

    def _closure(self, T):
        T = set(T)
        while True:
            grew = False
            for sp in self.splits:
                if len(sp["comps"]) == 1 and sp["guard"] <= T and sp["comps"][0] not in T:
                    T.add(sp["comps"][0])
                    grew = True
            if not grew:
                return frozenset(T)

    def closed(self, T):
        if any(K <= T for K in self.confl):
            return True
        return False

    def plan(self, T, cap):
        """the fewest cases that close T by the propositional structure alone (split clauses and the
        conflicts, the assumption sets of Vampire's empty clauses), at most cap, else cap + 1"""
        if self.closed(T):
            return 1
        if cap <= 1:
            return cap + 1
        got = self.memo.get(T)
        if got is not None:
            mc = self.memo_cap[T]
            if got <= mc:   # exact
                return got if got <= cap else cap + 1
            if cap <= mc:   # known to need more than mc >= cap
                return cap + 1
        self.work += 1
        if self.work > 200000:
            return cap + 1
        best = cap + 1
        for sp in self.cands(T):
            tot = 1
            for a in sp["comps"]:
                tot += self.plan(self.closure(T | {a}), best - tot - 1)
                if tot >= best:
                    break
            if tot < best:
                best = tot
        self.memo[T] = best
        self.memo_cap[T] = cap
        return best

    def cands(self, T):
        out = [sp for sp in self.splits if len(sp["comps"]) > 1 and sp["guard"] <= T and not any(a in T for a in sp["comps"])]
        if not hasattr(self, "_em"):
            self._em = [a for a in self.comp if a[0] == "+" and neg(a) in self.comp and self.ground_pair(a)]
        out += [{"comps": [a, neg(a)], "em": True} for a in self._em if a not in T and neg(a) not in T]
        return out

    def choose(self, T, cands):
        """the split whose cases close soonest, planned propositionally before any step is emitted"""
        if not hasattr(self, "confl"):
            self.confl = [x["A"] for x in self.ent.values() if x.get("kind") == "clause" and x.get("cl") == []]
            self.confl += [frozenset([a, neg(a)]) for a in self.comp if a[0] == "+" and neg(a) in self.comp]
            self.memo, self.memo_cap, self.work = {}, {}, 0
        T = frozenset(T)
        best, pick = None, None
        for cap in (8, 32, 128, 512, 2048):
            for sp in cands:
                tot = 1
                for a in sp["comps"]:
                    tot += self.plan(self.closure(T | {a}), cap)
                if best is None or tot < best:
                    best, pick = tot, sp
            if best is not None and best <= cap:
                break
        return pick if pick is not None else min(cands, key=lambda s: len(s["comps"]))

    def ground_pair(self, a):
        """the atom L when the components of a and its complement are the ground literals L and ~L"""
        c1, c2 = self.ent[self.comp[a]].get("cl"), self.ent[self.comp[neg(a)]].get("cl")
        if not c1 or not c2 or len(c1) != 1 or len(c2) != 1:
            return None
        (s1, l1), (s2, l2) = c1[0], c2[0]
        if s1 != s2 and l1 == l2 and not tvars(l1, set()):
            return l1
        return None

    def finish(self, lv, e):
        i = lv["ids"][e]
        k = next(n for n, s in enumerate(lv["steps"]) if s["id"] == i)
        return lv["steps"][:k + 1]   # the empty clause may be an earlier step: the case ends there

    @staticmethod
    def partition(S, comps):
        groups = []   # literals connected by shared variables, or written twice
        for i, (sg, a) in enumerate(S):
            vs = tvars(a, set())
            hit = [g for g in groups if g[1] & vs or any(S[j] == (sg, a) for j in g[0])]
            g = ([i], set(vs))
            for o in hit:
                g[0].extend(o[0])
                g[1].update(o[1])
                groups.remove(o)
            groups.append(g)
        parts, used = [], set()
        for d in comps:
            best = None
            for k, (idx, _) in enumerate(groups):
                if k not in used and gen_variant(sub_clause(S, idx), d):
                    best = [k]
                    break
            if best is None:
                rest = [k for k in range(len(groups)) if k not in used]
                idx = sorted(i for k in rest for i in groups[k][0])
                if rest and gen_variant(sub_clause(S, idx), d):
                    best = rest
            if best is None:
                raise Bad("a component is not part of its split clause")
            used.update(best)
            parts.append(sorted(i for k in best for i in groups[k][0]))
        if len(used) != len(groups):
            raise Bad("the components do not cover the split clause")
        return parts


def replay_avatar_gen(prob, root, out_text, deadline=None):
    return AvatarGen(prob, root, out_text, deadline).build(set(), {}, None, top=True)


# ---------------------------------------------------------------------------------------------------
# AVATAR read as definitions: no case analysis at all.
#
# Each split name P is a new 0-ary symbol defined as "the component D holds for all values of its
# variables". Then every clause Vampire prints is a plain clause of the extended signature: a clause C
# under assumptions reads C | ~P1 | ... (exactly as Vampire prints it); a component clause ~P | D comes
# from the definition; a split clause from its source clause by replacing each component with its name;
# and Vampire's final SAT step is a propositional refutation, found here by a small CDCL solver whose
# learned clauses are written out as resolution steps. The definitions are a conservative extension
# (any model of the problem extends to them), so a refutation here refutes the problem. The proof is as
# long as Vampire's, not as long as a case tree.

def satisfy(cid_lits, prefix):
    """a resolution refutation of propositional clauses {id: [(sign, (name,)), ...]}, as check_gen
    steps; Bad if they are satisfiable"""
    cls = {i: list(dict.fromkeys(c)) for i, c in cid_lits.items()}
    steps, cnt = [], [0]

    def res(i, j, v):
        """resolve clause i and j on variable v; a new clause id"""
        if j is None or j not in cls:
            raise Bad("a propositional literal has no reason clause")
        A, B = cls[i], cls[j]
        a = next(k for k, (s, x) in enumerate(A) if x == v)
        b = next(k for k, (s, x) in enumerate(B) if x == v)
        if A[a][0] == B[b][0]:
            raise Bad("propositional resolution on one sign")
        out = list(dict.fromkeys([l for k, l in enumerate(A) if k != a] + [l for k, l in enumerate(B) if k != b]))
        cnt[0] += 1
        nid = f"{prefix}{cnt[0]}"
        steps.append({"id": nid, "rule": "res", "from": [i, a, j, b], "lits": replay_gen.lits_json(out)})
        cls[nid] = out
        return nid

    val, level, reason, trail = {}, {}, {}, []

    def lit_val(l):
        s, x = l
        if x not in val:
            return None
        return val[x] == s

    def propagate():
        while True:
            changed = False
            for i, c in list(cls.items()):
                if any(lit_val(l) for l in c):
                    continue
                free = [l for l in c if lit_val(l) is None]
                if not free:
                    return i
                if len(free) == 1:
                    s, x = free[0]
                    val[x], level[x], reason[x] = s, dlev[0], i
                    trail.append(x)
                    changed = True
            if not changed:
                return None

    dlev = [0]
    names = sorted({x for c in cls.values() for _, x in c})
    for _ in range(100000):
        confl = propagate()
        if confl is not None:
            cur = confl
            if dlev[0] == 0:
                # resolve the conflict back through the reasons to the empty clause
                # every literal of a level-0 conflict was set by propagation (level 0 has no
                # decisions), so each has a reason clause
                while cls[cur]:
                    if any(y not in val for _, y in cls[cur]):
                        raise Bad("a level-0 conflict holds an unset literal")
                    x = max((y for _, y in cls[cur]), key=lambda y: trail.index(y))
                    cur = res(cur, reason[x], x)
                return steps
            # first-UIP learning
            while True:
                here = [y for _, y in cls[cur] if level[y] == dlev[0]]
                if len(here) <= 1:
                    break
                x = max(here, key=lambda y: trail.index(y))
                if reason[x] is None:
                    break
                cur = res(cur, reason[x], x)
            back = max([level[y] for _, y in cls[cur] if level[y] < dlev[0]], default=0)
            while trail and level[trail[-1]] > back:
                y = trail.pop()
                del val[y], level[y], reason[y]
            dlev[0] = back
            continue
        free = [x for x in names if x not in val]
        if not free:
            raise Bad("the split and conflict clauses are satisfiable")
        dlev[0] += 1
        x = free[0]
        val[x], level[x], reason[x] = False, dlev[0], None
        trail.append(x)
    raise Bad("the propositional refutation did not finish")


def replay_avatar_def(prob, root, out_text, deadline=None):
    cls = read_problem_gen(prob, root)
    psyms = {"="}
    for c in cls.values():
        for _, a in c:
            symbols(a, psyms)
    body = out_text.split("SZS output start", 1)[1].split("SZS output end", 1)[0]
    raw = tptp_entries(body)
    fdefs = {}
    for name, role, form, ann in raw:
        if ann.startswith("introduced(definition") and "function_definition" in ann:
            (n, a), = parse_clause(form)
            if not n and a[0] == "=" and a[1][0].startswith("sF") and all(x[0] == "?" for x in a[1][1:]):
                fdefs[a[1][0]] = ([x[1] for x in a[1][1:]], a[2])
    names = {}       # avatar definition entry -> its split name
    have, alias, proof, defs, sleaves = {}, {}, [], {}, {}

    def lits_of(form):
        return [(not n, unfold(a, fdefs) if fdefs else a) for n, a in parse_clause(form)]

    def pid(p):
        while p in alias and alias[p] is not None and alias[p] != p:
            p = alias[p]
        return p

    def known(t):
        syms = set()
        symbols(t, syms)
        return all(x in psyms or x in defs for x in syms)

    for name, role, form, ann in raw:
        if deadline is not None and time.time() > deadline:
            raise Bad("out of time")
        if ann.startswith("introduced("):
            if "avatar_definition" in ann and "<=>" in form:
                f = form.strip()
                while f.startswith("(") and f.endswith(")") and closes(list(f)) == len(f) - 1:
                    f = f[1:-1].strip()
                lhs, rhs = f.split("<=>", 1)
                p = lhs.strip()
                D = replay_gen.norm(list(dict.fromkeys(lits_of(rhs.strip()))))
                if not all(known(a) for _, a in D):
                    raise Bad(f"definition {name} uses a symbol of the other prover's own")
                proof.append({"id": name, "rule": "define", "name": p, "lits": replay_gen.lits_json(D)})
                defs[p] = D
                names[name] = p
            elif "function_definition" in ann:
                alias[name] = None
            else:
                raise Bad(f"an introduced formula {name} is not read")
            continue
        mf = re.match(r"file\([^,]*,\s*'?([^')]+)'?\)", ann)
        mi = re.match(r"inference\((\w+)", ann)
        rule = mi.group(1) if mi else ("input" if mf else "?")
        mp = re.search(r"\[([^\[\]]*)\]\)\s*$", ann)
        parents = re.findall(r"\b[fs]\d+\b", mp.group(1)) if mp and not mf else []
        cl = replay_gen.norm(list(dict.fromkeys(lits_of(form)))) if form.strip() != "$false" else []
        if any(s and a[0] == "=" and a[1] == a[2] for s, a in cl) or any((not s, a) in cl for s, a in cl):
            alias[name] = None   # a tautology needs no parent
            continue
        if not all(known(a) for _, a in cl):
            raise Bad(f"clause {name} has a symbol of the other prover's own")

        if rule in ("rat", "sat_conversion"):
            # Vampire's own SAT proof: only its leaves are kept; the propositional refutation is
            # found again below by resolution (a RAT step need not follow from its parents)
            lv = set()
            for p in parents:
                lv |= sleaves.get(p, {pid(p)} if pid(p) in have else set())
            sleaves[name] = lv
            continue
        frm = [pid(p) for p in parents if p not in names and alias.get(p, 0) is not None]
        frm = [p for p in dict.fromkeys(frm) if p in have]
        if mf:
            src = mf.group(1).strip()
            src = src if src in cls and gen_variant(cl, cls[src]) else next((n for n, c in cls.items() if gen_variant(cl, c)), None)
            if src is None:
                raise Bad(f"input {name} is no problem clause")
            st = {"id": name, "input": src}
        elif rule == "avatar_component_clause":
            ps = [names[p] for p in parents if p in names]
            if len(ps) != 1:
                raise Bad(f"component {name} names no definition")
            st = {"id": name, "rule": "comp", "name": ps[0]}
        elif rule == "avatar_split_clause":
            src = next((p for p in frm if p in have), None)
            if src is None:
                raise Bad(f"split {name} has no source clause")
            st = split_step(name, cl, src, have[src], [names[p] for p in parents if p in names], defs)
        elif rule == "avatar_contradiction_clause":
            same = next((f for f in frm if gen_variant(cl, have[f])), None)
            if same is None:
                raise Bad(f"contradiction {name} is not its parent's clause")
            alias[name] = same
            continue
        elif rule == "avatar_sat_refutation":
            if cl:
                raise Bad("the SAT step does not end in the empty clause")
            prop = {}
            for p in parents:
                for f in sleaves.get(p, ()):
                    frm.append(f)
            for f in dict.fromkeys(frm):
                if any(len(a) != 1 or a[0] not in defs for _, a in have[f]):
                    raise Bad(f"the SAT step cites a clause that is not propositional: {f}")
                prop[f] = have[f]
            proof += satisfy(prop, name + "~")
            return proof
        else:
            same = next((f for f in frm if gen_variant(cl, have[f])), None)
            if same is not None:
                alias[name] = same
                continue
            st = replay_gen.direct(name, cl, frm, have)
            if st is None:
                raise Bad(f"step {name}: no direct inference from its parents")
        st = dict(st, lits=replay_gen.lits_json(cl))
        proof.append(st)
        have[name] = cl
        if not cl:
            return proof
    raise Bad("the proof does not end in the empty clause")


def split_step(sid, cl, src, S, pnames, defs):
    """the splitdef step making split clause cl from its source clause S"""
    groups = []
    for i, (sg, a) in enumerate(S):
        vs = tvars(a, set())
        hit = [g for g in groups if g[1] & vs or any(S[j] == (sg, a) for j in g[0])]
        g = ([i], set(vs))
        for o in hit:
            g[0].extend(o[0])
            g[1].update(o[1])
            groups.remove(o)
        groups.append(g)
    parts, repl, used = [], [], set()
    for p in pnames:
        D = defs[p]
        hit = None
        for k, (idx, _) in enumerate(groups):
            if k in used:
                continue
            part = sub_clause(S, idx)
            if gen_variant(part, D):
                hit = (k, [True, p])
                break
            if len(D) == 1 and not tvars(D[0][1], set()) and gen_variant(part, [(not D[0][0], D[0][1])]):
                hit = (k, [False, p])
                break
        if hit is None:
            continue   # a name the split clause only keeps (the guard of an earlier split)
        used.add(hit[0])
        parts.append(sorted(groups[hit[0]][0]))
        repl.append(hit[1])
    for k, (idx, _) in enumerate(groups):
        if k not in used:
            parts.append(sorted(idx))
            repl.append(None)
    return {"id": sid, "rule": "splitdef", "from": [src], "parts": parts, "repl": repl}
