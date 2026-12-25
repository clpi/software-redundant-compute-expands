"""One shared and-inverter graph (AIG) store with 64-bit two's-complement word operations.

Literal = 2*node + complement. Node 0 is constant false, so literal 0 is false, 1 is true.
Inputs are nodes with no fanin; AND nodes are hash-consed on their (ordered) fanin pair,
so the same structure is one node however many functions reach it (append only).
"""
import random

W = 64
F, T = 0, 1


class AIG:
    def __init__(self):
        self.fanin = [None]          # node -> None (const/input) or (a, b) literals
        self.kind = ["const"]        # "const", "input", "and"
        self.names = {}              # input node -> name
        self.table = {}              # (a, b) -> node
        self.mk_calls = 0

    # ---- primitives ----
    def input(self, name):
        self.fanin.append(None); self.kind.append("input")
        n = len(self.fanin) - 1
        self.names[n] = name
        return 2 * n

    def AND(self, a, b):
        self.mk_calls += 1
        if a > b:
            a, b = b, a
        if a == F or a == (b ^ 1):
            return F
        if a == T:
            return b
        if a == b:
            return a
        n = self.table.get((a, b))
        if n is None:
            self.fanin.append((a, b)); self.kind.append("and")
            n = len(self.fanin) - 1
            self.table[(a, b)] = n
        return 2 * n

    def OR(self, a, b):
        return self.AND(a ^ 1, b ^ 1) ^ 1

    def XOR(self, a, b):
        return self.OR(self.AND(a, b ^ 1), self.AND(a ^ 1, b))

    def MUX(self, s, a, b):
        """s ? a : b"""
        if a == b:
            return a
        return self.OR(self.AND(s, a), self.AND(s ^ 1, b))

    def ands(self):
        return sum(1 for k in self.kind if k == "and")

    # ---- words (LSB first, length W) ----
    def const(self, v):
        v &= (1 << W) - 1
        return [T if (v >> i) & 1 else F for i in range(W)]

    def word_input(self, name, bits, signed=False):
        """An input of `bits` bits zero-extended (or sign-extended) to W."""
        xs = [self.input(f"{name}[{i}]") for i in range(bits)]
        ext = xs[-1] if signed else F
        return xs + [ext] * (W - bits)

    def bnot(self, x):
        return [l ^ 1 for l in x]

    def band(self, x, y):
        return [self.AND(a, b) for a, b in zip(x, y)]

    def bor(self, x, y):
        return [self.OR(a, b) for a, b in zip(x, y)]

    def bxor(self, x, y):
        return [self.XOR(a, b) for a, b in zip(x, y)]

    def add(self, x, y, cin=F):
        out, c = [], cin
        for a, b in zip(x, y):
            t = self.XOR(a, b)
            out.append(self.XOR(t, c))
            c = self.OR(self.AND(a, b), self.AND(t, c))
        return out

    def neg(self, x):
        return self.add(self.bnot(x), self.const(0), T)

    def sub(self, x, y):
        return self.add(x, self.bnot(y), T)

    def mul(self, x, y):
        """Shift-add, low W bits (wraps)."""
        acc = self.const(0)
        for i, b in enumerate(y):
            if b == F:
                continue
            part = [F] * i + [self.AND(b, a) for a in x[:W - i]]
            acc = self.add(acc, part)
        return acc

    def mux_word(self, s, x, y):
        return [self.MUX(s, a, b) for a, b in zip(x, y)]

    def shl_const(self, x, k):
        return ([F] * k + x)[:W]

    def lshr_const(self, x, k):
        return x[k:] + [F] * k

    def ashr_const(self, x, k):
        return x[k:] + [x[-1]] * k

    def _shift(self, x, amt, f):
        """Barrel shifter on the low 6 bits of amt (shift amount mod 64)."""
        for i in range(6):
            x = self.mux_word(amt[i], f(x, 1 << i), x)
        return x

    def shl(self, x, amt):
        return self._shift(x, amt, self.shl_const)

    def lshr(self, x, amt):
        return self._shift(x, amt, self.lshr_const)

    def ashr(self, x, amt):
        return self._shift(x, amt, self.ashr_const)

    def eq(self, x, y):
        d = F
        for a, b in zip(x, y):
            d = self.OR(d, self.XOR(a, b))
        return d ^ 1

    def ult(self, x, y):
        """x < y unsigned: borrow out of x - y."""
        lt = F
        for a, b in zip(x, y):          # LSB to MSB: higher bits decide
            lt = self.OR(self.AND(a ^ 1, b), self.AND(self.XOR(a, b) ^ 1, lt))
        return lt

    def slt(self, x, y):
        """x < y signed: flip the sign bits and compare unsigned."""
        return self.ult(x[:-1] + [x[-1] ^ 1], y[:-1] + [y[-1] ^ 1])

    def bool_word(self, b):
        return [b] + [F] * (W - 1)

    def is_neg(self, x):
        return x[-1]

    # signed division and remainder by 2^k with C truncation toward zero
    def sdiv_pow2(self, x, k):
        bias = self.mux_word(x[-1], self.const((1 << k) - 1), self.const(0))
        return self.ashr_const(self.add(x, bias), k)

    def srem_pow2(self, x, k):
        q = self.sdiv_pow2(x, k)
        return self.sub(x, self.shl_const(q, k))

    # floor division and modulo by a positive constant power of two (Idol // and %)
    def fdiv_pow2(self, x, k):
        return self.ashr_const(x, k)

    def fmod_pow2(self, x, k):
        return self.band(x, self.const((1 << k) - 1))

    # ---- evaluation ----
    def simulate(self, assign, lits):
        """assign: input node -> int bit-pattern (arbitrary width, bit-parallel). Returns ints for lits."""
        val = [0] * len(self.fanin)
        mask = assign.get("_mask", -1)
        val[0] = 0
        need = self._cone([l >> 1 for l in lits])
        for n in need:
            k = self.kind[n]
            if k == "input":
                val[n] = assign.get(n, 0)
            elif k == "and":
                a, b = self.fanin[n]
                va = val[a >> 1] ^ (mask if a & 1 else 0)
                vb = val[b >> 1] ^ (mask if b & 1 else 0)
                val[n] = va & vb & mask
        return [(val[l >> 1] ^ (mask if l & 1 else 0)) & mask for l in lits]

    def _cone(self, roots):
        seen, stack = set(), list(roots)
        while stack:
            n = stack.pop()
            if n in seen:
                continue
            seen.add(n)
            if self.kind[n] == "and":
                a, b = self.fanin[n]
                stack += [a >> 1, b >> 1]
        return sorted(seen)

    def cone_size(self, lits):
        return sum(1 for n in self._cone([l >> 1 for l in lits]) if self.kind[n] == "and")

    def eval_word(self, inputs_by_name, word):
        """Evaluate one word for one concrete assignment {input-name-prefix: int}."""
        assign = {"_mask": 1}
        for n, nm in self.names.items():
            base, idx = nm[:-1].split("[")
            if base in inputs_by_name:
                assign[n] = (inputs_by_name[base] >> int(idx)) & 1
        bits = self.simulate(assign, word)
        v = sum(b << i for i, b in enumerate(bits))
        return v - (1 << W) if v >> (W - 1) else v

    # ---- SAT ----
    def cnf(self, roots, var_of=None):
        """Tseitin clauses for the cone of the given literals. Returns (clauses, lit)."""
        var_of = {} if var_of is None else var_of
        def v(n):
            if n not in var_of:
                var_of[n] = len(var_of) + 1
            return var_of[n]
        def lit(l):
            x = v(l >> 1)
            return -x if l & 1 else x
        cls = [[-v(0)]]
        for n in self._cone([l >> 1 for l in roots]):
            if self.kind[n] == "and":
                a, b = self.fanin[n]
                o = v(n)
                cls += [[-o, lit(a)], [-o, lit(b)], [o, -lit(a), -lit(b)]]
        return cls, lit


def write_aig(g, path, outs):
    """Binary AIGER of the cone of `outs` (literals of g): inputs in node order, with names."""
    cone = g._cone([l >> 1 for l in outs])
    ins = [n for n in cone if g.kind[n] == "input"]
    ands = [n for n in cone if g.kind[n] == "and"]
    var = {0: 0}
    for n in ins + ands:
        var[n] = len(var)
    L = lambda l: 2 * var[l >> 1] + (l & 1)
    head = f"aig {len(var) - 1} {len(ins)} 0 {len(outs)} {len(ands)}\n" + "".join(f"{L(l)}\n" for l in outs)
    body = bytearray()
    def enc(x):
        while x >= 0x80:
            body.append((x & 0x7F) | 0x80); x >>= 7
        body.append(x)
    for n in ands:
        lhs = 2 * var[n]
        a, b = sorted((L(g.fanin[n][0]), L(g.fanin[n][1])), reverse=True)
        enc(lhs - a); enc(a - b)
    sym = "".join(f"i{i} {g.names[n]}\n" for i, n in enumerate(ins))
    open(path, "wb").write(head.encode() + bytes(body) + sym.encode())
    return [g.names[n] for n in ins]


def parse_aig(path):
    """Binary AIGER -> (num inputs, output literals, [(lhs, rhs0, rhs1)], input names or None)."""
    data = open(path, "rb").read()
    pos = data.index(b"\n")
    M, I, Lt, O, A = map(int, data[:pos].split()[1:6])
    if Lt:
        raise ValueError("latches not expected")
    outs = []
    for _ in range(O):
        nxt = data.index(b"\n", pos + 1)
        outs.append(int(data[pos + 1:nxt])); pos = nxt
    pos += 1
    def dec():
        nonlocal pos
        x, sh = 0, 0
        while True:
            c = data[pos]; pos += 1
            x |= (c & 0x7F) << sh
            if not c & 0x80:
                return x
            sh += 7
    ands = []
    for k in range(A):
        lhs = 2 * (I + 1 + k)
        a = lhs - dec(); b = a - dec()
        ands.append((lhs, a, b))
    names = {}
    for line in data[pos:].decode(errors="replace").split("\n"):
        if line.startswith("i") and " " in line:
            k, nm = line.split(" ", 1)
            if k[1:].isdigit():
                names[int(k[1:])] = nm
    return I, outs, ands, ([names.get(i) for i in range(I)] if len(names) == I else None)


def read_aig(g, path, input_lits=None, by_name=None):
    """Read a binary AIGER file into g. Inputs bind by position to input_lits, or by the file's
    symbol table to by_name (name -> literal). Returns the output literals in g."""
    I, outs, ands, names = parse_aig(path)
    if by_name is not None:
        if names is None:
            raise ValueError(f"{path}: no input names")
        input_lits = [by_name[n] for n in names]
    if I != len(input_lits):
        raise ValueError(f"{path}: {I} inputs, expected {len(input_lits)}")
    lit = {0: F, 1: T}
    for i in range(I):
        lit[2 * (i + 1)], lit[2 * (i + 1) + 1] = input_lits[i], input_lits[i] ^ 1
    for lhs, a, b in ands:
        r = g.AND(lit[a], lit[b])
        lit[lhs], lit[lhs + 1] = r, r ^ 1
    return [lit[o] for o in outs]


def selftest(n=300, seed=1):
    """Random word ops against Python integer arithmetic (64-bit two's complement)."""
    rng = random.Random(seed)
    M = (1 << W) - 1
    s64 = lambda v: (v & M) - (1 << W) if (v & M) >> (W - 1) else v & M
    g = AIG()
    x = g.word_input("x", W); y = g.word_input("y", W)
    ops = {
        "add": (g.add(x, y), lambda a, b: a + b), "sub": (g.sub(x, y), lambda a, b: a - b),
        "mul": (g.mul(x, y), lambda a, b: a * b),
        "shl": (g.shl(x, y), lambda a, b: (a & M) << (b & 63)),
        "lshr": (g.lshr(x, y), lambda a, b: (a & M) >> (b & 63)),
        "ashr": (g.ashr(x, y), lambda a, b: a >> (b & 63)),
        "slt": (g.bool_word(g.slt(x, y)), lambda a, b: int(a < b)),
        "ult": (g.bool_word(g.ult(x, y)), lambda a, b: int((a & M) < (b & M))),
        "eq": (g.bool_word(g.eq(x, y)), lambda a, b: int(a == b)),
        "sdiv16": (g.sdiv_pow2(x, 4), lambda a, b: int(a / 16) if abs(a) < 2 ** 52 else (abs(a) // 16) * (1 if a >= 0 else -1)),
        "srem16": (g.srem_pow2(x, 4), lambda a, b: a - 16 * ((abs(a) // 16) * (1 if a >= 0 else -1))),
        "fdiv16": (g.fdiv_pow2(x, 4), lambda a, b: a // 16), "fmod16": (g.fmod_pow2(x, 4), lambda a, b: a % 16),
    }
    bad = 0
    for _ in range(n):
        a = s64(rng.getrandbits(W)); b = s64(rng.getrandbits(rng.choice([6, 7, 64])))
        if rng.random() < 0.2: a = rng.choice([0, -1, 1, -(1 << 63), (1 << 63) - 1, 15, -16, -17])
        for name, (w, f) in ops.items():
            if g.eval_word({"x": a & M, "y": b & M}, w) != s64(f(a, b)):
                bad += 1
                if bad < 5: print("BAD", name, a, b)
    return bad


if __name__ == "__main__":
    print("aig selftest bad:", selftest())
