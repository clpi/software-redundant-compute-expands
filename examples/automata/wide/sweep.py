"""SAT sweeping (fraiging) into one append-only store, incrementally.

Every AND of the source graph is rebuilt into the store by structural hashing; the store keeps
a bit-parallel simulation signature per node. A new node whose signature (up to complement)
matches an existing node, or a constant, is checked by SAT (pysat CaDiCaL 1.5.3, incremental,
assumption calls); if proved equal it is replaced by that node; if refuted, the solver's counterexample is
simulated on every node and splits the classes (counterexample-guided refinement).
Nothing in the store is ever removed or renumbered, so adding a function later only sweeps
the nodes that function adds: incremental = scratch by construction when the order is the same.
"""
import random
from pysat.solvers import Solver
from aig import AIG, F, T

NSIM = 1024  # simulation patterns per input (bit-parallel ints)


class Store:
    def __init__(self, seed=20261219):
        self.g = AIG()
        self.rng = random.Random(seed)
        self.mask = (1 << NSIM) - 1
        self.sig = [0]                     # node -> simulation pattern
        self.inputs = {}                   # input name -> store literal
        self.classes = {}                  # normalised signature -> [node, ...]
        self.members = []                  # nodes that are class representatives
        self.sig2 = [0]                    # node -> values on the counterexamples found so far
        self.ncex = 0
        self.repl = {}                     # merged node -> representative literal
        self.sat = Solver(name="cadical153")
        self.var = {0: 1}
        self.sat.add_clause([-1])
        self.stats = {"sat_calls": 0, "proved": 0, "refuted": 0, "strash_hits": 0, "nodes_seen": 0}

    def _v(self, n):
        if n not in self.var:
            self.var[n] = len(self.var) + 1
        return self.var[n]

    def _lit(self, l):
        v = self._v(l >> 1)
        return -v if l & 1 else v

    def _s(self, l):
        s = self.sig[l >> 1]
        return s ^ self.mask if l & 1 else s

    def input(self, name):
        if name not in self.inputs:
            l = self.g.input(name)
            # pattern 0: all inputs 0, pattern 1: all inputs 1, the rest random
            self.sig.append(self.rng.getrandbits(NSIM) & ~0b11 | 0b10)
            self.sig2.append(0)
            self.inputs[name] = l
        return self.inputs[name]

    def _and(self, a, b):
        before = len(self.g.fanin)
        l = self.g.AND(a, b)
        if len(self.g.fanin) == before:
            self.stats["strash_hits"] += 1
            r = self.repl.get(l >> 1)
            return l if r is None else r ^ (l & 1)
        n = l >> 1
        self.sig.append(self._s(a) & self._s(b))
        m2 = (1 << self.ncex) - 1
        s2 = lambda q: self.sig2[q >> 1] ^ (m2 if q & 1 else 0)
        self.sig2.append(s2(a) & s2(b))
        o = self._v(n)
        x, y = self._lit(a), self._lit(b)
        self.sat.add_clause([-o, x]); self.sat.add_clause([-o, y]); self.sat.add_clause([o, -x, -y])
        while True:  # each refutation adds its counterexample to every signature, splitting the class
            key, phase = self._key(n)
            if key == (0, 0):
                if self._const(o, phase):
                    self.repl[n] = T if phase else F
                    return self.repl[n]
                continue
            for m in self.classes.get(key, []):
                rel = phase ^ (self.sig[m] & 1)       # 1: n == not m
                vm = self._v(m)
                if self._equal(o, -vm if rel else vm):
                    self.repl[n] = 2 * m + rel
                    return self.repl[n]
                break  # refuted: signatures changed, recompute the key
            else:
                break
        self.classes.setdefault(key, []).append(n)
        self.members.append(n)
        return l

    def _key(self, n):
        s, s2, ph = self.sig[n], self.sig2[n], self.sig[n] & 1
        if ph:
            s, s2 = s ^ self.mask, s2 ^ ((1 << self.ncex) - 1)
        return (s, s2), ph

    def _cex(self):
        """Add the solver's model as one more simulation pattern and re-split the classes."""
        pos = {l for l in self.sat.get_model() if l > 0}
        val = [0] * len(self.g.fanin)
        for n in range(1, len(self.g.fanin)):
            if self.g.kind[n] == "input":
                val[n] = 1 if self.var.get(n) in pos else 0
            else:
                a, b = self.g.fanin[n]
                val[n] = (val[a >> 1] ^ (a & 1)) & (val[b >> 1] ^ (b & 1))
            self.sig2[n] = (self.sig2[n] << 1) | val[n]
        self.ncex += 1
        self.classes = {}
        for m in self.members:
            self.classes.setdefault(self._key(m)[0], []).append(m)

    def _const(self, o, phase):
        """Is solver literal o constant (true if phase else false)? One UNSAT call."""
        self.stats["sat_calls"] += 1
        res = self.sat.solve(assumptions=[-o] if phase else [o])
        self.stats["refuted" if res else "proved"] += 1
        if res:
            self._cex()
        return not res

    def _equal(self, a, b):
        """Solver literals a, b equal? Two UNSAT calls."""
        self.stats["sat_calls"] += 1
        res = self.sat.solve(assumptions=[a, -b])
        if not res:
            self.stats["sat_calls"] += 1
            res = self.sat.solve(assumptions=[-a, b])
        self.stats["refuted" if res else "proved"] += 1
        if res:
            self._cex()
        return not res

    def add(self, src, roots):
        """Sweep the cone of `roots` (literals of AIG `src`) into the store; returns store literals."""
        m = {0: F}
        for n in src._cone([l >> 1 for l in roots]):
            k = src.kind[n]
            if k == "input":
                m[n] = self.input(src.names[n])
            elif k == "and":
                self.stats["nodes_seen"] += 1
                a, b = src.fanin[n]
                m[n] = self._and(m[a >> 1] ^ (a & 1), m[b >> 1] ^ (b & 1))
        return [m[l >> 1] ^ (l & 1) for l in roots]
