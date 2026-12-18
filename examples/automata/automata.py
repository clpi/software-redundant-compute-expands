#!/usr/bin/env python3
"""Automata synthesized from idol-lib string checks, composed in one residual store.

Sources: eight predicates over byte strings, each answered by the compiled
Idol code of an idol-lib function (the pinned compiler's C route), never by a
reimplementation:
  run2/run8/run10/run16  toml runok(t, 1, #t, base)  (digit runs with single underscores)
  lti                    toml when({}, t) returns a local time node
  lda                    toml when({}, t) returns a local date node
  b64std / b64url        base64 decode(t, plus / dash) is not nil

Synthesis: Angluin-style learning (Maler-Pnueli counterexample handling) over
the full byte alphabet, membership answered by the Idol harness. Equivalence
is bounded, never a proof: a conformance suite of every state's access word,
then every word of up to two symbols over the learned byte classes, then
every distinguishing suffix (W-method with two extra states over class
representatives), plus seeded random words over all 256 bytes. The premise
under which the result is exact is printed with every result.

Store: one append-only store of residual nodes shared by every automaton
(Automata.lean: resid_eq_iff, toCanon). A new automaton is minimized and
matched into the store by greatest bisimulation; only unmatched states are
appended. Products are memoized by (op, node, node) (prod_resid). The store is
checked after every admission against a from-scratch joint minimization of
every automaton admitted so far.

Usage: automata.py <idol-lib> <idol> <out-dir>
"""
import hashlib, json, os, random, subprocess, sys, tempfile

SIGMA = 256

READER = """
qin = io.stdin:read("a")
qn = qin:len()
qi = 1
qcur = stream()
qv = 0
qhas = false
while qi <= qn
    qc = qin:byte(qi)
    if qc == 10
        if qhas
            push(qcur, qv)
        print(qpred(qcur))
        qcur = stream()
        qv = 0
        qhas = false
    else
        if qc == 32
            if qhas
                push(qcur, qv)
            qv = 0
            qhas = false
        else
            qv = qv * 10 + qc - 48
            qhas = true
    qi = qi + 1
"""

def runok_pred(base):
    return f"qpred = (t)\n    runok(t, 1, t[0], {base})\n"

WHEN = "qpred = (t)\n    r = when({{}}, t)\n    if r == nil\n        return false\n    r.k == \"{k}\"\n"
B64 = "qpred = (t)\n    decode(t, {m}) != nil\n"

RUNS = ["0", "1", "7", "9", "1_0", "10_01", "7_7_7", "ff", "F_a", "_1", "1_", "1__0", "0b1", "Z"]
SOURCES = [
    ("run2", "toml/toml.id", runok_pred(2), RUNS),
    ("run8", "toml/toml.id", runok_pred(8), RUNS),
    ("run10", "toml/toml.id", runok_pred(10), RUNS),
    ("run16", "toml/toml.id", runok_pred(16), RUNS),
    ("lti", "toml/toml.id", WHEN.format(k="lti"),
     ["07:32:00", "00:00:00.999999", "23:59:59.1", "24:00:00", "07:32", "12:60:00", "12:00:00."]),
    ("lda", "toml/toml.id", WHEN.format(k="lda"),
     ["1979-05-27", "2000-02-29", "1900-02-29", "2024-02-29", "2023-02-29", "0000-01-01", "0001-01-01",
      "1999-12-31", "2023-04-31", "2023-04-30", "2023-13-01"]),
    ("b64std", "base64/base64.id", B64.format(m="plus"),
     ["", "TWFu", "TWE=", "TQ==", "TQ=", "T===", "YWJj+/8=", "YWJj-_8=", "TR==", "TWF="]),
    ("b64url", "base64/base64.id", B64.format(m="dash"),
     ["", "TWFu", "TWE=", "TQ==", "TQ=", "T===", "YWJj+/8=", "YWJj-_8=", "TR==", "TWF="]),
]

# compositions with an idol-lib meaning; each runs once both operands are admitted
COMPOSE = [
    ("diff", "run2", "run8"), ("diff", "run8", "run10"), ("diff", "run10", "run16"),
    ("diff", "run2", "run16"), ("diff", "run16", "run10"),
    ("or", "lti", "lda"), ("and", "b64std", "b64url"), ("xor", "b64std", "b64url"),
    ("or", "run2", "run8"), ("or", "run8", "run10"),
]
OPS = {"and": lambda a, b: a & b, "or": lambda a, b: a | b,
       "diff": lambda a, b: a & (1 - b), "xor": lambda a, b: a ^ b}


class Oracle:
    """Membership answered by the compiled Idol predicate; every answer cached."""
    def __init__(self, name, lib, unit, pred, idol, work):
        self.name, self.cache, self.queries, self.batches = name, {}, 0, 0
        src = open(os.path.join(lib, unit)).read() + "\n" + pred + READER
        self.harness_sha = hashlib.sha256((pred + READER).encode()).hexdigest()
        d = os.path.join(work, name); os.makedirs(d, exist_ok=True)
        open(os.path.join(d, "u.id"), "w").write(src)
        c = subprocess.run([idol, "dump-c", "u.id"], cwd=d, capture_output=True, text=True)
        if c.returncode:
            raise SystemExit(f"{name}: dump-c failed {c.stderr[-300:]}")
        open(os.path.join(d, "u.c"), "w").write(c.stdout)
        subprocess.run(["cc", "-O2", "-w", "-o", "u", "u.c", "-lm"], cwd=d, check=True, capture_output=True)
        self.exe = os.path.join(d, "u")

    def run(self, words):
        """Answer without caching (large exhaustive families)."""
        res = []
        for k in range(0, len(words), 200000):
            chunk = words[k:k + 200000]
            data = "".join(" ".join(map(str, w)) + "\n" for w in chunk)
            out = subprocess.run([self.exe], input=data, capture_output=True, text=True, check=True).stdout.split()
            assert len(out) == len(chunk) and set(out) <= {"true", "false"}
            res += [1 if v == "true" else 0 for v in out]
            self.queries += len(chunk); self.batches += 1
        return res

    def ask(self, words):
        need = [w for w in dict.fromkeys(words) if w not in self.cache]
        for k in range(0, len(need), 200000):
            chunk = need[k:k + 200000]
            data = "".join(" ".join(map(str, w)) + "\n" for w in chunk)
            out = subprocess.run([self.exe], input=data, capture_output=True, text=True, check=True).stdout.split()
            assert len(out) == len(chunk), (self.name, len(out), len(chunk))
            for w, v in zip(chunk, out):
                assert v in ("true", "false")
                self.cache[w] = 1 if v == "true" else 0
            self.queries += len(chunk); self.batches += 1
        return [self.cache[w] for w in words]


def learn(orc, seed, seeds, fam=None):
    """L* with suffix-adding counterexamples. Returns (dfa, stats)."""
    S, E = [()], [()]
    rng = random.Random(seed)
    tests_run = 0
    rounds = 0
    while True:
        rounds += 1
        while True:  # close the table
            words = [s + (a,) + e for s in S for a in range(SIGMA) for e in E] + [s + e for s in S for e in E]
            ans = dict(zip(words, orc.ask(words)))
            row = lambda u: tuple(ans[u + e] for e in E)
            rows = {row(s): i for i, s in enumerate(S)}
            new = None
            for s in S:
                for a in range(SIGMA):
                    if row(s + (a,)) not in rows:
                        new = s + (a,); break
                if new: break
            if new is None:
                break
            S.append(new)
        n = len(S)
        trans = [[rows[row(s + (a,))] for a in range(SIGMA)] for s in S]
        out = [ans[s] for s in S]
        dfa = {"init": 0, "out": out, "trans": trans}
        cex, nt = conformance(orc, dfa, S, E, rng, seeds)
        w_extra = conformance.extra
        tests_run += nt
        if cex is None and fam is not None:
            _, cex = family_mismatches(dfa, fam[0], fam[1])
            tests_run += len(fam[0])
        if cex is None:
            return dfa, {"states": n, "suffixes": len(E), "rounds": rounds, "tests": tests_run,
                         "w_method_extra_states": w_extra,
                         "classes": len(byte_classes(dfa))}
        for k in range(len(cex) + 1):
            suf = cex[k:]
            if suf not in E:
                E.append(suf)


def run_dfa(dfa, w):
    q = dfa["init"]
    for a in w:
        q = dfa["trans"][q][a]
    return dfa["out"][q]


def byte_classes(dfa):
    cols = {}
    for a in range(SIGMA):
        cols.setdefault(tuple(t[a] for t in dfa["trans"]), []).append(a)
    return sorted(cols.values())


def conformance(orc, dfa, S, E, rng, seeds, n_random=40000, budget=1500000):
    """Bounded equivalence: W-method layers, seed mutations, random words. Shortest counterexample first."""
    reps = [c[0] for c in byte_classes(dfa)]
    sig = list(range(SIGMA))
    layers = [[()], [(a,) for a in sig]]
    extra = 0  # extra source states the W-method layers that ran cover (under the byte-class premise)
    if len(S) * len(E) * SIGMA * len(reps) <= budget:
        layers.append([(a, b) for a in sig for b in reps]); extra = 1
        if len(S) * len(E) * len(reps) ** 3 <= budget:
            layers.append([(a, b, c) for a in reps for b in reps for c in reps]); extra = 2
    conformance.extra = extra
    words = {s + m + e for layer in layers for m in layer for s in S for e in E}
    seedw = [tuple(x.encode()) for x in seeds]
    for w in seedw:
        words.add(w)
        for i in range(len(w) + 1):
            if i < len(w):
                words.add(w[:i] + w[i + 1:])
                for a in sig:
                    words.add(w[:i] + (a,) + w[i + 1:])
            for a in reps:
                words.add(w[:i] + (a,) + w[i:])
        for v in seedw:
            words.add(w + v)
    for _ in range(n_random):
        if seedw and rng.random() < 0.5:
            w = list(rng.choice(seedw))
            for _ in range(rng.randint(1, 3)):
                if w and rng.random() < 0.7:
                    w[rng.randrange(len(w))] = rng.randrange(SIGMA) if rng.random() < 0.3 else rng.choice(reps)
                else:
                    w.insert(rng.randint(0, len(w)), rng.choice(reps))
            words.add(tuple(w))
        else:
            words.add(tuple(rng.randrange(SIGMA) if rng.random() < 0.3 else rng.choice(reps)
                            for _ in range(rng.randint(0, 30))))
    words = sorted(words, key=lambda w: (len(w), w))
    got = orc.ask(words)
    for w, g in zip(words, got):
        if run_dfa(dfa, w) != g:
            return w, len(words)
    return None, len(words)


# ---------------- the one residual store ----------------

class Store:
    def __init__(self):
        self.out, self.trans = [], []
        self.index = {}            # (out, succ-out tuple) -> [node]
        self.memo = {}             # (op, x, y) -> node
        self.work = {"cand_checks": 0, "appended": 0, "matched": 0, "pairs_explored": 0,
                     "memo_hits": 0, "refine_steps": 0}

    def key1(self, out, succ_out):
        return (out, succ_out)

    def insert(self, out, trans, ext=None):
        """Insert an automaton whose transitions are local ids or ('s', node) store refs.
        Minimizes locals modulo the store, matches by greatest bisimulation, appends the rest.
        Returns the map local -> store node."""
        n = len(out)
        rep = lambda t: t  # local or ('s', node)
        cur = list(range(n))  # local -> current target (local id or store ref)
        while True:
            # minimize locals (store refs are fixed distinct classes)
            cls, k = minimize_local(out, trans, self.work)
            # one representative automaton per class
            reps = {}
            for i in range(n):
                reps.setdefault(cls[i], i)
            K = len(reps)
            cout = [out[reps[c]] for c in range(K)]
            ctrans = [[(t if isinstance(t, tuple) else cls[t]) for t in trans[reps[c]]] for c in range(K)]
            match = self.bisim(cout, ctrans)
            if not match:
                break
            # replace matched classes by store refs and repeat
            newout, newtrans, remap = [], [], {}
            for c in range(K):
                if c not in match:
                    remap[c] = len(newout); newout.append(cout[c])
            for c in range(K):
                if c in match:
                    continue
                newtrans.append([t if isinstance(t, tuple) else (("s", match[t]) if t in match else remap[t])
                                 for t in ctrans[c]])
            final = {}
            for i in range(n):
                c = cls[i]
                final[i] = ("s", match[c]) if c in match else remap[c]
            self.work["matched"] += len(match)
            if not newout:
                return {i: final[i][1] for i in range(n)}
            sub = self.insert(newout, newtrans)
            return {i: (final[i][1] if isinstance(final[i], tuple) else sub[final[i]]) for i in range(n)}
        # no match: append all classes
        base = len(self.out)
        for c in range(K):
            self.out.append(cout[c])
        for c in range(K):
            self.trans.append([t[1] if isinstance(t, tuple) else base + t for t in ctrans[c]])
        for c in range(K):
            node = base + c
            self.index.setdefault(self.key1(self.out[node], tuple(self.out[x] for x in self.trans[node])), []).append(node)
        self.work["appended"] += K
        return {i: base + cls[i] for i in range(n)}

    def bisim(self, out, trans):
        """Greatest bisimulation between the (locally minimal) automaton and the store."""
        n = len(out)
        def tout(t):
            return self.out[t[1]] if isinstance(t, tuple) else out[t]
        cand = [set(self.index.get(self.key1(out[s], tuple(tout(t) for t in trans[s])), ())) for s in range(n)]
        changed = True
        while changed:
            changed = False
            for s in range(n):
                for m in list(cand[s]):
                    self.work["cand_checks"] += 1
                    ok = True
                    for a in range(SIGMA):
                        t = trans[s][a]; tm = self.trans[m][a]
                        if isinstance(t, tuple):
                            if tm != t[1]: ok = False; break
                        elif tm not in cand[t]:
                            ok = False; break
                    if not ok:
                        cand[s].discard(m); changed = True
        match = {}
        for s in range(n):
            assert len(cand[s]) <= 1, "store not minimal"
            if cand[s]:
                match[s] = next(iter(cand[s]))
        return match

    def product(self, op, x, y):
        f = OPS[op]
        key = lambda p: (op, p[0], p[1])
        if key((x, y)) in self.memo:
            self.work["memo_hits"] += 1
            return self.memo[key((x, y))]
        loc, order, todo = {}, [], [(x, y)]
        while todo:
            p = todo.pop()
            if p in loc:
                continue
            if key(p) in self.memo:
                continue
            loc[p] = len(order); order.append(p)
            self.work["pairs_explored"] += 1
            for a in range(SIGMA):
                q = (self.trans[p[0]][a], self.trans[p[1]][a])
                if q not in loc and key(q) not in self.memo:
                    todo.append(q)
        out = [f(self.out[p[0]], self.out[p[1]]) for p in order]
        trans = []
        for p in order:
            row = []
            for a in range(SIGMA):
                q = (self.trans[p[0]][a], self.trans[p[1]][a])
                if q in loc:
                    row.append(loc[q])
                else:
                    self.work["memo_hits"] += 1
                    row.append(("s", self.memo[key(q)]))
            trans.append(row)
        m = self.insert(out, trans)
        for p, i in loc.items():
            self.memo[key(p)] = m[i]
        return self.memo[key((x, y))]

    def empty(self, x):
        seen, todo = set(), [x]
        while todo:
            q = todo.pop()
            if q in seen: continue
            seen.add(q)
            if self.out[q]: return False
            todo += self.trans[q]
        return True

    def canon(self, x):
        """Canonical form of the residual at x: BFS numbering by byte order, hashed."""
        num, order = {x: 0}, [x]
        i = 0
        while i < len(order):
            q = order[i]; i += 1
            for a in range(SIGMA):
                t = self.trans[q][a]
                if t not in num:
                    num[t] = len(order); order.append(t)
        h = hashlib.sha256()
        for q in order:
            h.update(bytes([self.out[q]]) + b"".join(num[t].to_bytes(4, "big") for t in self.trans[q]))
        return h.hexdigest(), len(order)


def minimize_local(out, trans, work):
    """Moore refinement of local states; store refs are fixed distinct classes."""
    n = len(out)
    cls = list(out)
    while True:
        sig = {}
        new = []
        for i in range(n):
            work["refine_steps"] += 1
            k = (cls[i], tuple(t if isinstance(t, tuple) else cls[t] for t in trans[i]))
            new.append(sig.setdefault(k, len(sig)))
        if len(sig) == len(set(cls)):
            # stable: renumber canonically
            ren = {}
            res = [ren.setdefault(c, len(ren)) for c in new]
            return res, len(ren)
        cls = new


def scratch_classes(automata):
    """From-scratch joint minimization of every admitted automaton (disjoint union)."""
    out, trans, roots, off = [], [], {}, 0
    for name, d in automata:
        k = len(d["out"])
        out += d["out"]; trans += [[off + t for t in row] for row in d["trans"]]
        roots[name] = off + d["init"]; off += k
    work = {"refine_steps": 0}
    cls, K = minimize_local(out, trans, work)
    return K, {nm: cls[r] for nm, r in roots.items()}, work["refine_steps"], cls, out, trans


def main():
    lib, idol, outdir = sys.argv[1], sys.argv[2], sys.argv[3]
    os.makedirs(outdir, exist_ok=True)
    work = tempfile.mkdtemp()
    import atexit, shutil
    atexit.register(shutil.rmtree, work, True)
    learned, stats, oracles, fams_data = {}, {}, {}, {}
    FAMS = families()
    for i, (name, unit, pred, seeds) in enumerate(SOURCES):
        orc = Oracle(name, lib, unit, pred, idol, work)
        desc, gen = FAMS[name]
        fw = [tuple(w.encode("latin-1")) for w in gen()]
        fa = orc.run(fw)
        fams_data[name] = (desc, fw, fa)
        dfa, st = learn(orc, seed=100 + i, seeds=seeds, fam=(fw, fa))
        st.update({"queries": orc.queries, "batches": orc.batches, "harness_sha256": orc.harness_sha})
        learned[name], stats[name], oracles[name] = dfa, st, orc
        print(f"learned {name}: {st}", flush=True)

    # products checked against the Idol predicates on a fresh bounded suite
    seeds_of = {s[0]: s[3] for s in SOURCES}

    def suite(names, seed, n=20000):
        """Fresh bounded suite for a product: short words over classes, all single-byte
        edits of both operands' seeds, and seeded random mutations (seed differs from learning)."""
        rng = random.Random(seed)
        reps = sorted({c[0] for nm in names for c in byte_classes(learned[nm])})
        ws = {()} | {(a,) for a in reps} | {(a, b) for a in reps for b in reps}
        sw = [tuple(x.encode()) for nm in names for x in seeds_of[nm]]
        for w in sw:
            for i in range(len(w)):
                for a in range(SIGMA):
                    ws.add(w[:i] + (a,) + w[i + 1:])
        for _ in range(n):
            w = list(rng.choice(sw))
            for _ in range(rng.randint(1, 4)):
                if w and rng.random() < 0.7:
                    w[rng.randrange(len(w))] = rng.randrange(SIGMA) if rng.random() < 0.3 else rng.choice(reps)
                else:
                    w.insert(rng.randint(0, len(w)), rng.choice(reps))
            ws.add(tuple(w))
        return sorted(ws)

    ids = [s[0] for s in SOURCES]
    orders = {"listed": ids, "reverse": list(reversed(ids))}
    for seed in (1, 2, 3):
        o = list(ids); random.Random(seed).shuffle(o); orders[f"shuffle{seed}"] = o

    steps, summary, finals = [], {}, {}
    for oname, order in orders.items():
        st = Store()
        roots, admitted, done = {}, [], set()
        reach = set()
        scratch_total = 0
        for k, name in enumerate(order):
            w0 = dict(st.work)
            m = st.insert(learned[name]["out"], learned[name]["trans"])
            roots[name] = m[learned[name]["init"]]
            admitted.append((name, learned[name]))
            comp_now = []
            for (op, a, b) in COMPOSE:
                if (op, a, b) not in done and a in roots and b in roots:
                    r = st.product(op, roots[a], roots[b])
                    roots[f"{op}({a},{b})"] = r; done.add((op, a, b)); comp_now.append(f"{op}({a},{b})")
            # every residual node stays (append-only) and every root keeps its canonical residual
            names = sorted(roots)
            cur = {nm: st.canon(roots[nm])[0] for nm in names}
            new_reach = reach | set(cur.items())
            assert reach <= new_reach
            reach = new_reach
            # from scratch: joint minimization of the admitted automata (sources only) and of the store
            K, _, rs, *_ = scratch_classes(admitted)
            scratch_total += rs
            Kst, *_ = scratch_classes([("store", {"init": 0, "out": st.out, "trans": st.trans})])
            assert Kst == len(st.out), "store is not minimal"
            steps.append({"order": oname, "step": k + 1, "admit": name, "composed": comp_now,
                          "store_nodes": len(st.out), "states_learned": len(learned[name]["out"]),
                          "appended": st.work["appended"] - w0["appended"], "matched": st.work["matched"] - w0["matched"],
                          "cand_checks": st.work["cand_checks"] - w0["cand_checks"],
                          "pairs_explored": st.work["pairs_explored"] - w0["pairs_explored"],
                          "memo_hits": st.work["memo_hits"] - w0["memo_hits"],
                          "refine_steps": st.work["refine_steps"] - w0["refine_steps"],
                          "scratch_refine_steps": rs, "scratch_sources_classes": K, "reach": len(reach)})
        canon = {nm: st.canon(r) for nm, r in roots.items()}
        finals[oname] = {"store_nodes": len(st.out), "canon": {nm: c[0] for nm, c in canon.items()}}
        # associativity and commutativity, executed on the canonical store
        a1 = st.product("or", st.product("or", roots["run2"], roots["run8"]), roots["run10"])
        a2 = st.product("or", roots["run2"], st.product("or", roots["run8"], roots["run10"]))
        c1 = st.product("and", roots["b64std"], roots["b64url"]); c2 = st.product("and", roots["b64url"], roots["b64std"])
        summary[oname] = {"order": order, "store_nodes_before_checks": finals[oname]["store_nodes"],
                          "work": dict(st.work), "scratch_refine_steps_total": scratch_total,
                          "assoc_same_node": a1 == a2, "comm_same_node": c1 == c2,
                          "emptiness": {nm: st.empty(r) for nm, r in roots.items() if "(" in nm},
                          "sizes": {nm: c[1] for nm, c in canon.items()}}
        last = st
        last_roots = roots
    ref = finals["listed"]
    for o, v in finals.items():
        assert v == ref, f"order {o} differs"

    # products against the Idol predicates
    prod_checks = []
    for (op, a, b) in COMPOSE:
        ws = suite([a, b], seed=7)
        ga, gb = oracles[a].ask(ws), oracles[b].ask(ws)
        f = OPS[op]; r = last_roots[f"{op}({a},{b})"]
        bad = 0
        for w, x, y in zip(ws, ga, gb):
            q = r
            for s in w:
                q = last.trans[q][s]
            if last.out[q] != f(x, y):
                bad += 1
        prod_checks.append({"product": f"{op}({a},{b})", "tests": len(ws), "mismatches": bad})

    exh = []
    for nm in ids:
        desc, fw, fa = fams_data[nm]
        bad, _ = family_mismatches(learned[nm], fw, fa)
        exh.append({"language": nm, "family": desc, "words": len(fw), "accepted": sum(fa), "mismatches": bad})
    ctl = controls(learned, oracles)
    # C-d: bounded conformance alone (no family) on the date check, same seed as above
    nm = "lda"; i = ids.index(nm)
    alone, _ = learn(oracles[nm], seed=100 + i, seeds=SOURCES[i][3], fam=None)
    bad, first = family_mismatches(alone, fams_data[nm][1], fams_data[nm][2])
    ctl.append({"control": "date-conformance-alone-insufficient", "states": len(alone["out"]),
                "family_mismatches": bad, "first": bytes(first).decode() if first else None, "ok": bad > 0})
    res = {"exhaustive_checks": exh,"learned": stats, "orders": summary, "final_store_nodes": ref["store_nodes"],
           "final_canon": ref["canon"], "product_checks": prod_checks, "controls": ctl,
           "premise": {nm: ("bounded: agrees with the compiled Idol predicate on every query, conformance test "
                            "and family word listed; outside its family it is exact only if the source language has "
                            f"at most {stats[nm]['w_method_extra_states']} more states than the learned automaton "
                            "and splits no learned byte class beyond what the random tests reached")
                       for nm in ids}}
    json.dump(res, open(os.path.join(outdir, "automata-summary.json"), "w"), indent=1, sort_keys=True)
    with open(os.path.join(outdir, "automata-steps.jsonl"), "w") as f:
        for s in steps:
            f.write(json.dumps(s, sort_keys=True) + "\n")
    with open(os.path.join(outdir, "face-automata.jsonl"), "w") as f:
        names = {}
        for nm, r in last_roots.items():
            names.setdefault(r, []).append(nm)
        cn = [last.canon(q)[0] for q in range(len(last.out))]
        for q in range(len(last.out)):
            ranges = []  # [lo, hi, target]: every byte lo..hi goes to target; the ranges cover 0..255 exactly
            for a in range(SIGMA):
                t = cn[last.trans[q][a]]
                if ranges and ranges[-1][2] == t and ranges[-1][1] == a - 1:
                    ranges[-1][1] = a
                else:
                    ranges.append([a, a, t])
            f.write(json.dumps({"edge": "state", "id": cn[q], "accept": last.out[q], "color": "automaton",
                                "level": "byte", "step": ranges}, sort_keys=True) + "\n")
        unit = {s[0]: s[1] for s in SOURCES}
        for nm in ids:
            f.write(json.dumps({"edge": "denotes", "fn": nm, "unit": unit[nm], "node": cn[last_roots[nm]],
                                "color": "automaton:bounded", "level": "byte"}, sort_keys=True) + "\n")
        for (op, a, b) in COMPOSE:
            f.write(json.dumps({"edge": "product", "op": op, "of": [cn[last_roots[a]], cn[last_roots[b]]],
                                "node": cn[last_roots[f"{op}({a},{b})"]], "empty": last.empty(last_roots[f"{op}({a},{b})"]),
                                "color": "automaton:composed", "level": "byte"}, sort_keys=True) + "\n")
    # learned automata in canonical numbering (BFS from the initial state, bytes in order)
    canon_dfas = {}
    for nm in ids:
        d = learned[nm]
        num, order = {d["init"]: 0}, [d["init"]]
        i = 0
        while i < len(order):
            q = order[i]; i += 1
            for a in range(SIGMA):
                t = d["trans"][q][a]
                if t not in num:
                    num[t] = len(order); order.append(t)
        canon_dfas[nm] = {"out": [d["out"][q] for q in order],
                          "trans": [[num[d["trans"][q][a]] for a in range(SIGMA)] for q in order]}
    json.dump(canon_dfas, open(os.path.join(outdir, "learned.json"), "w"), sort_keys=True)
    ok = all(e["mismatches"] == 0 for e in exh) and all(c["ok"] for c in ctl) and all(p["mismatches"] == 0 for p in prod_checks) and \
        all(s["assoc_same_node"] and s["comm_same_node"] for s in summary.values())
    for o, s in summary.items():
        print(o, json.dumps({k: s[k] for k in ("store_nodes_before_checks", "work", "scratch_refine_steps_total",
                                               "assoc_same_node", "comm_same_node")}, sort_keys=True))
    print("emptiness", json.dumps(summary["listed"]["emptiness"], sort_keys=True))
    for p in prod_checks: print("product", json.dumps(p, sort_keys=True))
    for e in exh: print("exhaustive", json.dumps(e, sort_keys=True))
    for c in ctl: print("control", json.dumps(c, sort_keys=True))
    print("AUTOMATA", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


def families():
    """Declared finite word families, each compared word by word with the compiled Idol predicate."""
    import itertools
    d2 = [f"{i:02d}" for i in range(100)]
    fams = {
        "lda": ("YYYY-MM-DD, YYYY 0000..9999, MM 00..13, DD 00..32",
                lambda: (f"{y:04d}-{m:02d}-{d:02d}" for y in range(10000) for m in range(14) for d in range(33))),
        "lti": ("HH:MM:SS and HH:MM:SS.5, each field 00..99",
                lambda: (f"{h}:{m}:{x}{t}" for t in ("", ".5") for h in d2 for m in d2 for x in d2)),
    }
    al_run = "0127 89afAFg_x"
    for nm in ("run2", "run8", "run10", "run16"):
        fams[nm] = ("all words of length 0..5 over '0127 89afAFg_x'",
                    lambda: ("".join(p) for k in range(6) for p in itertools.product(al_run, repeat=k)))
    al4 = "AQBgw+/-_=*\x80"
    for nm in ("b64std", "b64url"):
        fams[nm] = ("all words of length 0..4 over 'AQBgw+/-_=*' and byte 0x80, and length 8 over 'AQ=+-'",
                    lambda: itertools.chain(("".join(p) for k in range(5) for p in itertools.product(al4, repeat=k)),
                                            ("".join(p) for p in itertools.product("AQ=+-", repeat=8))))
    return fams


def family_mismatches(dfa, words, ans):
    """Hypothesis vs recorded Idol answers over a family; reuses the shared prefix of consecutive words."""
    prev, states, bad, first = (), [dfa["init"]], 0, None
    for w, g in zip(words, ans):
        k = 0
        while k < len(prev) and k < len(w) and prev[k] == w[k]:
            k += 1
        del states[k + 1:]
        q = states[-1]
        for a in w[k:]:
            q = dfa["trans"][q][a]; states.append(q)
        prev = w
        if dfa["out"][q] != g:
            bad += 1
            if first is None:
                first = w
    return bad, first


def controls(learned, oracles):
    res = []
    # C-a: a learned automaton with one accepting bit flipped is caught by the conformance suite
    d = learned["run16"]
    bad = {"init": d["init"], "out": list(d["out"]), "trans": d["trans"]}
    q = d["trans"][d["init"]][ord("7")]
    bad["out"][q] ^= 1
    cex, _ = conformance(oracles["run16"], bad, [()], [()], random.Random(5), RUNS)
    res.append({"control": "flipped-accept-caught", "ok": cex is not None})
    # C-b: matching without the successor check (output only) breaks minimality or meaning
    st = Store()
    r1 = st.insert(learned["run10"]["out"], learned["run10"]["trans"])[0]
    saved = st.bisim
    def weak(out, trans):
        m = {}
        for s in range(len(out)):
            c = [n for n in range(len(st.out)) if st.out[n] == out[s]]
            if c: m[s] = c[0]
        return m
    st.bisim = weak
    r2 = st.insert(learned["run16"]["out"], learned["run16"]["trans"])[0]
    st.bisim = saved
    w = tuple(b"ff")
    got = st.out[run_store(st, r2, w)]
    res.append({"control": "match-by-output-only-wrong", "word": "ff", "store_says": got,
                "idol_says": oracles["run16"].ask([w])[0], "ok": got != oracles["run16"].ask([w])[0]})
    # C-c: a product memo keyed without the op returns a stale node for another op
    st = Store()
    a = st.insert(learned["run2"]["out"], learned["run2"]["trans"])[0]
    b = st.insert(learned["run8"]["out"], learned["run8"]["trans"])[0]
    x = st.product("or", a, b)
    st.memo[("diff", a, b)] = st.memo[("or", a, b)]  # what a key without op would do
    y = st.product("diff", a, b)
    w = tuple(b"7")
    res.append({"control": "memo-key-needs-op", "or_7": st.out[run_store(st, x, w)],
                "diff_7_stale": st.out[run_store(st, y, w)], "ok": st.out[run_store(st, y, w)] == 1})
    return res


def run_store(st, q, w):
    for a in w:
        q = st.trans[q][a]
    return q


if __name__ == "__main__":
    main()
