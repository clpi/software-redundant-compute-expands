"""Route B: clang's LLVM IR of the Idol compiler's emitted C, evaluated into the shared AIG.

Supports the acyclic, scalar subset that the typed idol-lib leaf functions compile to:
integer arithmetic and bitwise ops, shifts, icmp, select, casts, sdiv/srem/udiv/urem by
power-of-two constants, phi, br, switch, ret. Anything else refuses by name.
Poison flags (nsw, nuw, exact) are ignored: on inputs where they matter the C has undefined
behaviour, and the declared domains keep every function away from it (checked by route C).
"""
import re
from aig import F, T, W

INSN = re.compile(r"^\s*(?:(%[\w.]+) = )?(\w+)\s*(.*)$")


GLOBAL = re.compile(r"^(@[\w.]+) = .*?constant \[(\d+) x i(\d+)\] \[(.*)\]")


def parse(ll):
    funcs = {}
    tables = {}
    for line in ll.splitlines():
        m = GLOBAL.match(line)
        if m:
            tables[m.group(1)] = (int(m.group(3)), [int(v) for v in re.findall(r"i\d+ (-?\d+)", m.group(4))])
    funcs["@tables"] = tables
    cur = None
    for line in ll.splitlines():
        line = line.split(";")[0].rstrip() if not line.lstrip().startswith(";") else ""
        m = re.match(r"define .*?(\S+) @([\w.]+)\((.*)\)", line)
        if m:
            ps = [p.strip() for p in m.group(3).split(",") if p.strip()]
            params = [p.split()[-1] for p in ps]
            widths = [int(re.match(r"i(\d+)", p).group(1)) if re.match(r"i(\d+)", p) else None for p in ps]
            rw = re.match(r"i(\d+)$", m.group(1))
            cur = {"ret": int(rw.group(1)) if rw else None, "params": list(zip(params, widths)), "blocks": []}
            funcs[m.group(2)] = cur
            cur["blocks"].append(("entry", []))
            continue
        if cur is None:
            continue
        if line.startswith("}"):
            cur = None
            continue
        m = re.match(r"^([\w.]+):", line)
        if m:
            cur["blocks"].append(("%" + m.group(1), []))
            continue
        if line.strip():
            cur["blocks"][-1][1].append(line.strip())
    for name, f in funcs.items():  # join multi-line switch instructions
        if name == "@tables":
            continue
        for i, (lab, ins) in enumerate(f["blocks"]):
            joined, buf = [], ""
            for s in ins:
                if s.startswith("switch") or buf:
                    buf += " " + s
                    if s.endswith("]"):
                        joined.append(buf.strip()); buf = ""
                else:
                    joined.append(s)
            f["blocks"][i] = (lab, joined)
    return funcs


class Refuse(Exception):
    pass


def evaluate(g, f, args, tables=None):
    """args: list of bit lists (LSB first) of each parameter's width. Returns the return value's bits."""
    if f["ret"] is None or any(w is None for _, w in f["params"]):
        raise Refuse("non-integer signature")
    env = {}
    for (name, w), bits in zip(f["params"], args):
        env[name] = bits[:w]
    # LLVM numbers the entry block implicitly: its label is the first number after the params
    labels = [lab for lab, _ in f["blocks"]]
    entry_label = "%" + str(len(f["params"]))
    labels[0] = entry_label
    blocks = {lab: ins for lab, (_, ins) in zip(labels, f["blocks"])}
    pc = {entry_label: T}
    edge = {}  # (pred, succ) -> condition literal
    rets = []

    def width_of(ty):
        m = re.match(r"i(\d+)", ty)
        if not m:
            raise Refuse(f"type {ty}")
        return int(m.group(1))

    def val(tok, w):
        tok = tok.strip()
        if tok.startswith("%"):
            return env[tok]
        if tok in ("true", "false"):
            return [T if tok == "true" else F]
        if tok in ("undef", "poison"):
            raise Refuse(tok)
        v = int(tok) & ((1 << w) - 1)
        return [T if (v >> i) & 1 else F for i in range(w)]

    zx = lambda b: b + [F] * (W - len(b))
    sx = lambda b: b + [b[-1]] * (W - len(b))

    def pow2(tok):
        v = int(tok)
        if v <= 0 or v & (v - 1):
            raise Refuse(f"division by non power of two {v}")
        return v.bit_length() - 1

    for lab in labels:
        if lab not in pc:
            continue  # unreachable
        here = pc[lab]
        for s in blocks[lab]:
            m = INSN.match(s)
            dst, op, rest = m.group(1), m.group(2), m.group(3)
            rest = re.sub(r"\b(nsw|nuw|exact|disjoint|noundef|samesign)\b\s*", "", rest)
            rest = re.sub(r", !prof !\d+", "", rest)
            if op in ("add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr",
                      "sdiv", "srem", "udiv", "urem"):
                ty, a, b = re.match(r"(i\d+) ([^,]+), (.+)", rest).groups()
                w = width_of(ty)
                if op in ("shl", "lshr", "ashr") and w != W and not b.strip().lstrip("-").isdigit():
                    raise Refuse(f"variable {op} on i{w}")
                x, y = val(a, w), val(b, w)
                if op == "add": r = g.add(zx(x), zx(y))
                elif op == "sub": r = g.sub(zx(x), zx(y))
                elif op == "mul": r = g.mul(zx(x), zx(y))
                elif op == "and": r = g.band(zx(x), zx(y))
                elif op == "or": r = g.bor(zx(x), zx(y))
                elif op == "xor": r = g.bxor(zx(x), zx(y))
                elif op == "shl": r = g.shl(zx(x), zx(y))
                elif op == "lshr": r = g.lshr(zx(x), zx(y))
                elif op == "ashr": r = g.ashr(sx(x), zx(y))
                elif op == "sdiv": r = g.sdiv_pow2(sx(x), pow2(b))
                elif op == "srem": r = g.srem_pow2(sx(x), pow2(b))
                elif op == "udiv": r = g.lshr_const(zx(x), pow2(b))
                else: r = g.band(zx(x), g.const((1 << pow2(b)) - 1))
                env[dst] = r[:w]
            elif op == "icmp":
                cond, ty, a, b = re.match(r"(\w+) (i\d+) ([^,]+), (.+)", rest).groups()
                w = width_of(ty)
                x, y = val(a, w), val(b, w)
                r = {"eq": lambda: g.eq(zx(x), zx(y)), "ne": lambda: g.eq(zx(x), zx(y)) ^ 1,
                     "slt": lambda: g.slt(sx(x), sx(y)), "sgt": lambda: g.slt(sx(y), sx(x)),
                     "sle": lambda: g.slt(sx(y), sx(x)) ^ 1, "sge": lambda: g.slt(sx(x), sx(y)) ^ 1,
                     "ult": lambda: g.ult(zx(x), zx(y)), "ugt": lambda: g.ult(zx(y), zx(x)),
                     "ule": lambda: g.ult(zx(y), zx(x)) ^ 1, "uge": lambda: g.ult(zx(x), zx(y)) ^ 1}.get(cond)
                if r is None: raise Refuse(f"icmp {cond}")
                env[dst] = [r()]
            elif op == "select":
                c, ta, a, tb, b = re.match(r"i1 ([^,]+), (i\d+) ([^,]+), (i\d+) (.+)", rest).groups()
                w = width_of(ta)
                s_ = val(c, 1)[0]
                env[dst] = [g.MUX(s_, p, q) for p, q in zip(val(a, w), val(b, w))]
            elif op in ("zext", "sext", "trunc"):
                t1, a, t2 = re.match(r"(i\d+) (.+) to (i\d+)", rest).groups()
                x = val(a, width_of(t1)); w2 = width_of(t2)
                env[dst] = (zx(x) if op == "zext" else sx(x) if op == "sext" else x)[:w2]
            elif op == "freeze":
                ty, a = re.match(r"(i\d+) (.+)", rest).groups()
                env[dst] = val(a, width_of(ty))
            elif op == "phi":
                ty, arms = re.match(r"(i\d+) (.+)", rest).groups()
                w = width_of(ty)
                out = None
                for v_, p_ in re.findall(r"\[ ([^,]+), (%[\w.]+) \]", arms):
                    if (p_, lab) not in edge:
                        continue
                    bits = val(v_, w)
                    out = bits if out is None else [g.MUX(edge[(p_, lab)], p, q) for p, q in zip(bits, out)]
                env[dst] = out
            elif op == "br":
                m2 = re.match(r"i1 ([^,]+), label (%[\w.]+), label (%[\w.]+)", rest)
                if m2:
                    c = val(m2.group(1), 1)[0]
                    targets = [(m2.group(2), c), (m2.group(3), c ^ 1)]
                else:
                    targets = [(re.match(r"label (%[\w.]+)", rest).group(1), T)]
                for t, c in targets:
                    e = g.AND(here, c)
                    edge[(lab, t)] = g.OR(edge.get((lab, t), F), e)
                    pc[t] = g.OR(pc.get(t, F), e)
            elif op == "switch":
                ty, a, dflt, cases = re.match(r"(i\d+) ([^,]+), label (%[\w.]+) \[(.*)\]", rest).groups()
                w = width_of(ty); x = val(a, w)
                taken = F
                for cv, t in re.findall(r"i\d+ (-?\d+), label (%[\w.]+)", cases):
                    c = g.eq(zx(x), zx(val(cv, w)))
                    e = g.AND(here, c)
                    edge[(lab, t)] = g.OR(edge.get((lab, t), F), e)
                    pc[t] = g.OR(pc.get(t, F), e)
                    taken = g.OR(taken, c)
                e = g.AND(here, taken ^ 1)
                edge[(lab, dflt)] = g.OR(edge.get((lab, dflt), F), e)
                pc[dflt] = g.OR(pc.get(dflt, F), e)
            elif op == "ret":
                ty, a = re.match(r"(i\d+) (.+)", rest).groups()
                rets.append((here, val(a, width_of(ty))))
            elif op == "getelementptr":
                m2 = re.match(r"(?:inbounds )?\[(\d+) x i(\d+)\], ptr (@[\w.]+), i64 0, i64 ([^,]+)$", rest)
                if not m2 or not tables or m2.group(3) not in tables:
                    raise Refuse(f"getelementptr outside a constant table: {s[:90]}")
                env[dst] = ("ptr", m2.group(3), val(m2.group(4), 64))
            elif op == "load":
                m2 = re.match(r"i(\d+), ptr (%[\w.]+)", rest)
                p_ = env.get(m2.group(2)) if m2 else None
                if not (isinstance(p_, tuple) and p_[0] == "ptr"):
                    raise Refuse(f"load from memory: {s[:90]}")
                w, vals = tables[p_[1]]
                n = 1
                while n < len(vals): n *= 2
                level = [val(str(vals[min(i, len(vals) - 1)]), w) for i in range(n)]
                bit = 0
                while len(level) > 1:  # out-of-range index is UB in the IR; domain excludes it
                    level = [[g.MUX(p_[2][bit], q, r) for q, r in zip(level[i + 1], level[i])]
                             for i in range(0, len(level), 2)]
                    bit += 1
                env[dst] = level[0]
            elif op == "unreachable":
                pass
            else:
                raise Refuse(f"instruction {op}: {s[:90]}")
    out = rets[-1][1]
    for c, bits in reversed(rets[:-1]):
        out = [g.MUX(c, p, q) for p, q in zip(bits, out)]
    return out
