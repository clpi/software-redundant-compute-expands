"""Route A: Idol source evaluated straight into the shared AIG (no compiler involved).

A partial evaluator for the scalar Idol subset the typed idol-lib leaves use: functions,
assignment, if/elif/else, return, implicit final value, while loops whose condition is
concrete, tables ({}, t[i] reads and writes with concrete keys; a symbolic read of a concrete
table becomes a mux tree), calls (inlined), and the integer operators.
Concrete values fold in Python with i64 semantics; anything symbolic is a 64-bit AIG word.

Expression precedence: Idol's ten binary integer operators, comparisons and unary ops parse
exactly as Python's once binary `~` (xor) is written `^` (checked against the compiler by
prec.py; receipt prec.txt). Semantics, matched to the compiler's emitted C:
  + - *  wrap mod 2^64;  // %  floor;  << and >> shift the uint64 pattern by (k & 63)
  (>> is logical);  & | ^ ~ bitwise on 64 bits;  comparisons signed.
Anything outside the subset raises Refuse with its name.
"""
import ast, re
from aig import F, T, W

M64 = (1 << 64) - 1


class Refuse(Exception):
    pass


def s64(v):
    v &= M64
    return v - (1 << 64) if v >> 63 else v


def parse_units(src):
    """Top-level function definitions and statements of an .id file, by indentation."""
    funcs, top, cur = {}, [], None
    for raw in src.splitlines():
        if not raw.strip() or raw.lstrip().startswith("#"):
            continue
        if not raw.startswith((" ", "\t")):
            m = re.match(r"^(\w+) = \((.*)\)\s*$", raw)
            if m:
                ps = [p.split(":")[0].strip() for p in m.group(2).split(",") if p.strip()]
                cur = funcs[m.group(1)] = {"params": ps, "body": []}
                continue
            cur = None
            top.append(raw)
            continue
        if cur is not None:
            cur["body"].append(raw[4:] if raw.startswith("    ") else raw.lstrip("\t"))
    return funcs, top


def blocks(lines):
    """Nest indented lines into [(stmt, children)]."""
    out, i = [], 0
    while i < len(lines):
        s, j, kids = lines[i], i + 1, []
        while j < len(lines) and lines[j].startswith("    "):
            kids.append(lines[j][4:]); j += 1
        out.append((s.strip(), blocks(kids)))
        i = j
    return out


BIN_TILDE = re.compile(r"(?<=[\w)\]])(\s*)~")


def pyexpr(e):
    return ast.parse(BIN_TILDE.sub(r"\1^", e), mode="eval").body


class Sym:
    def __init__(self, g, funcs):
        self.g, self.funcs, self.globals = g, funcs, {}
        self.calls = 0

    # ---- values: int (concrete), list (64-bit word), ("b", lit) bool, bool, dict (table) ----
    def word(self, v):
        if isinstance(v, bool):
            return self.g.bool_word(T if v else F)
        if isinstance(v, int):
            return self.g.const(v & M64)
        if isinstance(v, tuple):
            return self.g.bool_word(v[1])
        return v

    def lit(self, v):
        if isinstance(v, tuple):
            return v[1]
        if isinstance(v, bool):
            return T if v else F
        raise Refuse("non-boolean condition")

    @staticmethod
    def concrete_bool(v):
        if isinstance(v, bool):
            return v
        if isinstance(v, tuple) and v[1] in (F, T):
            return v[1] == T
        return None

    def ite(self, c, a, b):
        if c == T: return a
        if c == F: return b
        if isinstance(a, dict) or isinstance(b, dict):
            if a is b: return a
            raise Refuse("table chosen under a symbolic condition")
        if isinstance(a, (bool, tuple)) or isinstance(b, (bool, tuple)):
            return ("b", self.g.MUX(c, self.lit(a), self.lit(b)))
        if isinstance(a, int) and isinstance(b, int) and a == b:
            return a
        return self.g.mux_word(c, self.word(a), self.word(b))

    # ---- expressions ----
    def ev(self, n, env):
        g = self.g
        if isinstance(n, ast.Constant):
            if isinstance(n.value, (bool, int)): return n.value
            raise Refuse(f"literal {n.value!r}")
        if isinstance(n, ast.Name):
            if n.id in env: return env[n.id]
            if n.id in self.globals: return self.globals[n.id]
            if n.id in ("true", "false"): return n.id == "true"
            raise Refuse(f"unbound {n.id}")
        if isinstance(n, ast.Dict):
            if n.keys: raise Refuse("table literal with entries")
            return {}
        if isinstance(n, ast.Subscript):
            t = self.ev(n.value, env); i = self.ev(n.slice, env)
            if not isinstance(t, dict): raise Refuse("index of non-table")
            if isinstance(i, int):
                if i not in t: raise Refuse(f"read of unset index {i}")
                return t[i]
            return self.table_read(t, self.word(i))
        if isinstance(n, ast.Call):
            if not isinstance(n.func, ast.Name) or n.func.id not in self.funcs:
                raise Refuse(f"call {ast.dump(n.func)[:40]}")
            return self.call(n.func.id, [self.ev(a, env) for a in n.args])
        if isinstance(n, ast.UnaryOp):
            v = self.ev(n.operand, env)
            if isinstance(n.op, ast.Not):
                c = self.concrete_bool(v)
                return (not c) if c is not None else ("b", self.lit(v) ^ 1)
            if isinstance(v, int) and not isinstance(v, bool):
                if isinstance(n.op, ast.Invert): return s64(~v)
                if isinstance(n.op, ast.USub): return s64(-v)
                return v
            w = self.word(v)
            if isinstance(n.op, ast.Invert): return g.bnot(w)
            if isinstance(n.op, ast.USub): return g.neg(w)
            raise Refuse("unary op")
        if isinstance(n, ast.BoolOp):
            out = self.lit(self.ev(n.values[0], env))
            for x in n.values[1:]:
                l = self.lit(self.ev(x, env))
                out = g.AND(out, l) if isinstance(n.op, ast.And) else g.OR(out, l)
            return out == T if out in (F, T) else ("b", out)
        if isinstance(n, ast.Compare):
            if len(n.ops) != 1: raise Refuse("chained comparison")
            a, b = self.ev(n.left, env), self.ev(n.comparators[0], env)
            op = type(n.ops[0]).__name__
            if isinstance(a, int) and isinstance(b, int):
                return {"Eq": a == b, "NotEq": a != b, "Lt": a < b, "LtE": a <= b, "Gt": a > b, "GtE": a >= b}[op]
            x, y = self.word(a), self.word(b)
            r = {"Eq": lambda: g.eq(x, y), "NotEq": lambda: g.eq(x, y) ^ 1, "Lt": lambda: g.slt(x, y),
                 "LtE": lambda: g.slt(y, x) ^ 1, "Gt": lambda: g.slt(y, x), "GtE": lambda: g.slt(x, y) ^ 1}[op]()
            return ("b", r)
        if isinstance(n, ast.BinOp):
            return self.binop(type(n.op).__name__, self.ev(n.left, env), self.ev(n.right, env))
        raise Refuse(f"expression {type(n).__name__}")

    def binop(self, op, a, b):
        g = self.g
        if isinstance(a, int) and isinstance(b, int):
            if op in ("FloorDiv", "Mod") and b == 0: raise Refuse("division by zero")
            f = {"Add": lambda: a + b, "Sub": lambda: a - b, "Mult": lambda: a * b,
                 "FloorDiv": lambda: a // b, "Mod": lambda: a % b,
                 "LShift": lambda: (a & M64) << (b & 63), "RShift": lambda: (a & M64) >> (b & 63),
                 "BitAnd": lambda: a & b, "BitOr": lambda: a | b, "BitXor": lambda: a ^ b}.get(op)
            if f is None: raise Refuse(f"operator {op}")
            return s64(f())
        x = self.word(a)
        if op in ("FloorDiv", "Mod"):
            if not isinstance(b, int) or b <= 0 or b & (b - 1):
                raise Refuse(f"{op} by non power-of-two or symbolic divisor")
            k = b.bit_length() - 1
            return g.fdiv_pow2(x, k) if op == "FloorDiv" else g.fmod_pow2(x, k)
        if op in ("LShift", "RShift") and isinstance(b, int):
            return g.shl_const(x, b & 63) if op == "LShift" else g.lshr_const(x, b & 63)
        y = self.word(b)
        f = {"Add": g.add, "Sub": g.sub, "Mult": g.mul, "LShift": g.shl, "RShift": g.lshr,
             "BitAnd": g.band, "BitOr": g.bor, "BitXor": g.bxor}.get(op)
        if f is None: raise Refuse(f"operator {op}")
        return f(x, y)

    def table_read(self, t, idx):
        """Symbolic read of a concrete table with contiguous integer keys: a mux tree on the
        bits of (idx - first key). Reads outside the keys fail in the program, so the declared
        domain excludes them; the tree there repeats the last entry."""
        if not t or not all(isinstance(k, int) and isinstance(v, int) for k, v in t.items()):
            raise Refuse("symbolic read of a non-constant table")
        keys = sorted(t)
        lo, hi = keys[0], keys[-1]
        if keys != list(range(lo, hi + 1)):
            raise Refuse("symbolic read of a table with gaps")
        n = 1
        while n < len(keys): n *= 2
        level = [self.word(t[min(lo + i, hi)]) for i in range(n)]
        off = self.g.sub(idx, self.g.const(lo & M64)) if lo else idx
        bit = 0
        while len(level) > 1:
            s_ = off[bit]
            level = [self.g.mux_word(s_, level[i + 1], level[i]) for i in range(0, len(level), 2)]
            bit += 1
        return level[0]

    # ---- statements ----
    def call(self, name, args):
        self.calls += 1
        f = self.funcs[name]
        if len(args) != len(f["params"]): raise Refuse(f"arity {name}")
        env = dict(zip(f["params"], args))
        rets = []
        self.run(blocks(f["body"]), env, T, rets, final=True)
        if not rets: return None
        out = rets[-1][1]
        for c, v in reversed(rets[:-1]):
            out = self.ite(c, v, out)
        return out

    def assign(self, target, v, env, pc):
        n = ast.Name(target) if re.fullmatch(r"\w+", target) else pyexpr(target)
        if isinstance(n, ast.Name):
            env[n.id] = v if pc == T else self.ite(pc, v, env.get(n.id, 0))
            return
        if isinstance(n, ast.Subscript):
            t = self.ev(n.value, env); i = self.ev(n.slice, env)
            if not isinstance(t, dict) or not isinstance(i, int): raise Refuse("symbolic table write")
            if pc != T: raise Refuse("table write under a symbolic condition")
            t[i] = v
            return
        raise Refuse(f"assignment target {target}")

    def run(self, stmts, env, pc, rets, final=False):
        """Execute under path condition pc; returns the path condition still running after."""
        g = self.g
        i = 0
        while i < len(stmts):
            if pc == F:
                return F
            s, kids = stmts[i]
            last = final and i == len(stmts) - 1
            if s.startswith("while "):
                guard = 0
                while True:
                    c = self.concrete_bool(self.ev(pyexpr(s[6:]), env))
                    if c is None: raise Refuse("while with a symbolic condition")
                    if not c: break
                    pc = self.run(kids, env, pc, rets)
                    guard += 1
                    if guard > 10 ** 6: raise Refuse("loop bound")
                i += 1
                continue
            if s.startswith("if "):
                arms = [(s[3:], kids)]
                j = i + 1
                while j < len(stmts) and (stmts[j][0].startswith("elif ") or stmts[j][0] == "else"):
                    arms.append((None if stmts[j][0] == "else" else stmts[j][0][5:], stmts[j][1])); j += 1
                rest = pc        # paths that have taken no arm yet
                running = F      # paths that came out of an arm without returning
                for cond, body in arms:
                    c = T if cond is None else self.lit(self.ev(pyexpr(cond), env))
                    running = g.OR(running, self.run(body, env, g.AND(rest, c), rets,
                                                     final=last and j == len(stmts)))
                    rest = g.AND(rest, c ^ 1)
                pc = g.OR(running, rest)
                i = j
                continue
            if s.startswith("return"):
                rets.append((pc, self.ev(pyexpr(s[6:].strip()), env)))
                return F
            m = re.match(r"^([\w\[\]+\-*/% ]+?) = (.+)$", s)
            if m and "==" not in s.split(" = ")[0]:
                self.assign(m.group(1).strip(), self.ev(pyexpr(m.group(2)), env), env, pc)
            elif last:
                rets.append((pc, self.ev(pyexpr(s), env)))
                return F
            else:
                self.ev(pyexpr(s), env)
            i += 1
        return pc


def load(g, path, need_globals=()):
    funcs, top = parse_units(open(path).read())
    s = Sym(g, funcs)
    for line in top:
        m = re.match(r"^(\w+) = (.+)$", line)
        if m and m.group(1) in need_globals:
            s.globals[m.group(1)] = s.ev(pyexpr(m.group(2)), {})
    return s
