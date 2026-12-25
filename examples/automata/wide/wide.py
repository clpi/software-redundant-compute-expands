"""Round 2: wide circuits for typed idol-lib functions, from the Idol source, proved equal to
what the compiler emits, checked against the compiled binary, swept into one store.

  python3 -I wide.py IL IDOL OUT

Route A  Idol source -> AIG (idolsym.py, no compiler).
Route B  compiler's C -> clang -O2 LLVM IR -> AIG (llsym.py).
Proof    A == B on the declared domain: SAT miter, UNSAT (pysat CaDiCaL 1.5.3).
Route C  compiled binary on boundary and random inputs == A (and B).
Store    every function swept into one append-only store (sweep.py), once incrementally and
         once per prefix from scratch; outputs and AND counts must agree.
"""
import json, os, random, re, subprocess, sys, tempfile, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pysat.solvers import Solver  # noqa: E402
from aig import AIG, F, T, W, write_aig  # noqa: E402
import idolsym, llsym  # noqa: E402
from sweep import Store  # noqa: E402

U32 = (0, 2 ** 32 - 1)
U8 = (0, 255)
# id, library file, function, argument domains (inclusive). Bus position = argument index.
MANIFEST = [
    ("md5.turn", "md5/md5.id", "turn", [U32, (0, 31)]),
    ("md5.band", "md5/md5.id", "band", [(0, 63), U32, U32, U32]),
    ("md5.shift", "md5/md5.id", "shift", [(0, 63)]),
    ("md5.slot", "md5/md5.id", "slot", [(0, 63)]),
    ("md5.pick", "md5/md5.id", "pick", [(0, 3), U32, U32, U32, U32]),
    ("sha1.turn", "sha1/sha1.id", "turn", [U32, (0, 31)]),
    ("sha1.band", "sha1/sha1.id", "band", [(0, 79), U32, U32, U32]),
    ("sha1.step", "sha1/sha1.id", "step", [(0, 79)]),
    ("sha256.turn", "sha256/sha256.id", "turn", [U32, (0, 31)]),
    ("crc32.tick", "crc32/crc32.id", "tick", [U32, U8]),
    ("qoi.wrap", "qoi/qoi.id", "wrap", [(-255, 255)]),
    ("qoi.dist", "qoi/qoi.id", "dist", [(-255, 255)]),
    ("qoi.slot", "qoi/qoi.id", "slot", [U8, U8, U8, U8]),
]
GLOBALS = {"crc32/crc32.id": ("tab",)}
EXPECT_REFUSED_B = {"crc32.tick": "reads a table the program builds at run time"}


# Planted faults for the controls in run.sh: each must make this script fail.
def _mutate(name):
    import sweep
    if name == "fmod_drops_top_bit":      # route A's floor modulo by 2^k keeps k-1 bits
        AIG.fmod_pow2 = lambda self, x, k: self.band(x, self.const((1 << max(k - 1, 0)) - 1))
    elif name == "lshr_one_short":         # a shared word op: both routes wrong the same way
        orig = AIG.lshr_const
        AIG.lshr_const = lambda self, x, k: orig(self, x, max(k - 1, 0))
    elif name == "sweep_trusts_signatures":  # merge on 8 simulation patterns with no SAT check
        sweep.NSIM = 8
        sweep.Store._equal = lambda self, a, b: True
        sweep.Store._const = lambda self, o, phase: True
    elif name == "table_off_by_one":       # route A reads the next table entry
        orig_t = idolsym.Sym.table_read
        idolsym.Sym.table_read = lambda self, t, idx: orig_t(self, {k - 1: v for k, v in t.items()}, idx)
    elif name == "phi_first_arm":          # route B ignores which edge reached a phi
        orig_e = llsym.evaluate
        def ev(g, f, args, tables=None):
            f2 = dict(f)
            f2["blocks"] = [(lab, [re.sub(r"phi (i\d+) \[ ([^,]+), [^\]]+ \].*", r"freeze \1 \2", x)
                                   for x in ins]) for lab, ins in f["blocks"]]
            return orig_e(g, f2, args, tables)
        llsym.evaluate = ev
    else:
        raise SystemExit(f"unknown mutant {name}")


def width(lo, hi):
    if lo >= 0:
        return max(1, hi.bit_length()), False
    b = 1
    while not (-(1 << (b - 1)) <= lo and hi < (1 << (b - 1))):
        b += 1
    return b, True


class Bus:
    """Argument i of every function is input word a<i>; narrower domains take its low bits."""
    def __init__(self, g):
        self.g = g
        self.raw = [[g.input(f"a{p}[{i}]") for i in range(W)] for p in range(5)]

    def arg(self, p, lo, hi):
        b, signed = width(lo, hi)
        xs = self.raw[p][:b]
        return xs + [xs[-1] if signed else F] * (W - b)

    def domain(self, doms):
        """Literal: every argument lies in its declared range (beyond what its width forces)."""
        g, ok = self.g, T
        for p, (lo, hi) in enumerate(doms):
            b, signed = width(lo, hi)
            x = self.arg(p, lo, hi)
            full_lo, full_hi = (-(1 << (b - 1)), (1 << (b - 1)) - 1) if signed else (0, (1 << b) - 1)
            if lo > full_lo:
                ok = g.AND(ok, g.slt(x, g.const(lo)) ^ 1)
            if hi < full_hi:
                ok = g.AND(ok, g.slt(g.const(hi), x) ^ 1)
        return ok


def dump_c(idol, lib, unit, extra=""):
    with tempfile.TemporaryDirectory() as w:
        open(os.path.join(w, "u.id"), "w").write(open(os.path.join(lib, unit)).read() + "\n" + extra)
        c = subprocess.run([idol, "dump-c", "u.id"], cwd=w, capture_output=True, text=True)
        if c.returncode:
            raise SystemExit(f"{unit}: dump-c failed: {c.stderr[-300:]}")
        return c.stdout


def llvm_ir(csrc):
    with tempfile.TemporaryDirectory() as w:
        open(os.path.join(w, "u.c"), "w").write(csrc)
        subprocess.run(["clang", "-O2", "-w", "-S", "-emit-llvm", "-o", "u.ll", "u.c"], cwd=w, check=True)
        return open(os.path.join(w, "u.ll")).read()


def miter(g, a, b, dom):
    diff = F
    for x, y in zip(a, b):
        diff = g.OR(diff, g.XOR(x, y))
    root = g.AND(diff, dom)
    if root == F:
        return "structural", 0
    cls, lit = g.cnf([root])
    with Solver(name="cadical153", bootstrap_with=cls) as s:
        return ("REFUTED" if s.solve(assumptions=[lit(root)]) else "UNSAT"), len(cls)


def samples(doms, rng, n=200):
    def edge(lo, hi):
        return sorted({v for v in (lo, hi, 0, 1, -1, lo + 1, hi - 1, 2 ** 31 - 1, 2 ** 31,
                                   127, 128, 255, 256, 15, 16, 63, 64) if lo <= v <= hi})
    out = [tuple(d[0] for d in doms), tuple(d[1] for d in doms)]
    for p in range(len(doms)):
        for v in edge(*doms[p]):
            t = [rng.randint(*d) for d in doms]; t[p] = v; out.append(tuple(t))
    while len(out) < n:
        out.append(tuple(rng.randint(*d) for d in doms))
    return out


def run_binary(idol, lib, unit, calls):
    csrc = dump_c(idol, lib, unit, "\n".join(f"print({c})" for c in calls) + "\n")
    with tempfile.TemporaryDirectory() as w:
        open(os.path.join(w, "u.c"), "w").write(csrc)
        subprocess.run(["cc", "-O2", "-w", "-o", "u", "u.c", "-lm"], cwd=w, check=True, capture_output=True)
        return [int(v) for v in subprocess.run(["./u"], cwd=w, capture_output=True, text=True,
                                                check=True).stdout.split()]


def main(lib, idol, out):
    if os.environ.get("WIDE_MUTANT"):
        _mutate(os.environ["WIDE_MUTANT"])
    os.makedirs(out, exist_ok=True)
    rng = random.Random(20261219)
    g = AIG()
    bus = Bus(g)
    syms, irs, res = {}, {}, {}
    for fid, unit, fn, doms in MANIFEST:
        if unit not in syms:
            syms[unit] = idolsym.load(g, os.path.join(lib, unit), GLOBALS.get(unit, ()))
            csrc = dump_c(idol, lib, unit)
            # the compiler emits these as static inline; give them external linkage so clang keeps
            # a body for each (linkage only; no expression changes)
            for fn_ in {m[2] for m in MANIFEST if m[1] == unit}:
                csrc = re.sub(rf"^static inline (int64_t {fn_}\()", r"\1", csrc, flags=re.M)
            irs[unit] = llsym.parse(llvm_ir(csrc))
        args = [bus.arg(p, *d) for p, d in enumerate(doms)]
        a = syms[unit].call(fn, args)
        a = g.const(a) if isinstance(a, int) else a
        r = {"id": fid, "domain": doms, "ands_A": g.cone_size(a)}
        try:
            f = irs[unit].get(fn)
            if f is None:
                raise llsym.Refuse("no body in the IR")
            b = llsym.evaluate(g, f, [x[:w] for x, (_, w) in zip(args, f["params"])], irs[unit]["@tables"])
            b = b + [F] * (W - len(b))
            r["ands_B"] = g.cone_size(b)
            r["proof"], r["cnf_clauses"] = miter(g, a, b, bus.domain(doms))
        except llsym.Refuse as e:
            b = None
            r["ands_B"] = None
            r["proof"] = f"route B refused: {e}"
        res[fid] = (a, b, r)
        print(f"{fid}: A {r['ands_A']} ANDs, B {r['ands_B']}, A==B on domain: {r['proof']}", flush=True)

    # route C: compiled binary on boundary and random inputs
    by_unit, binary_points = {}, []
    for fid, unit, fn, doms in MANIFEST:
        by_unit.setdefault(unit, []).append((fid, fn, doms))
    for unit, fs in by_unit.items():
        calls, keys = [], []
        for fid, fn, doms in fs:
            for t in samples(doms, rng):
                calls.append(f"{fn}({', '.join(str(v) for v in t)})"); keys.append((fid, t))
        got = run_binary(idol, lib, unit, calls)
        assert len(got) == len(calls), (unit, len(got), len(calls))
        binary_points += list(zip(keys, got))
        for (fid, t), v in zip(keys, got):
            a, b, r = res[fid]
            env = {f"a{p}": x & (2 ** 64 - 1) for p, x in enumerate(t)}
            ea = g.eval_word(env, a)
            r["binary_points"] = r.get("binary_points", 0) + 1
            r.setdefault("binary_mismatch", 0)
            if ea != v or (b is not None and g.eval_word(env, b) != v):
                r["binary_mismatch"] += 1
                if r["binary_mismatch"] <= 3:
                    print(f"MISMATCH {fid}{t}: binary {v} A {ea}", flush=True)
    for fid, (a, b, r) in res.items():
        print(f"{fid}: binary {r['binary_points']} points, {r['binary_mismatch']} mismatches", flush=True)

    # one store: each function swept alone; then all incrementally; then every prefix from scratch
    order = [m[0] for m in MANIFEST]
    alone = {}
    for fid in order:
        s = Store(); alone[fid] = s.g.cone_size(s.add(g, res[fid][0]))
    inc, outs = Store(), {}
    t0 = time.process_time()
    for fid in order:
        outs[fid] = inc.add(g, res[fid][0])
        if res[fid][1] is not None:
            res[fid][2]["store_A_is_B"] = inc.add(g, res[fid][1]) == outs[fid]
    t_inc = time.process_time() - t0
    shared = inc.g.cone_size([l for fid in order for l in outs[fid]])
    t0 = time.process_time(); scratch_calls = 0
    for k in range(1, len(order) + 1):
        s, last = Store(), {}
        for fid in order[:k]:
            last[fid] = s.add(g, res[fid][0])
            if res[fid][1] is not None:
                s.add(g, res[fid][1])
        scratch_calls += s.stats["sat_calls"]
    t_scr = time.process_time() - t0
    same = all(last[f] == outs[f] for f in order) and \
        s.g.cone_size([l for f in order for l in last[f]]) == shared and \
        s.stats["sat_calls"] == inc.stats["sat_calls"]
    store_bad = 0
    for (fid, t), v in binary_points:
        env = {f"a{p}": x & (2 ** 64 - 1) for p, x in enumerate(t)}
        if inc.g.eval_word(env, outs[fid]) != v:
            store_bad += 1
    for fid in order:
        res[fid][2]["ands_swept_alone"] = alone[fid]
        res[fid][2]["ands_in_store"] = inc.g.cone_size(outs[fid])
    # export the swept circuits (one per function, and the whole shared store) as ASCII AIGER
    os.makedirs(os.path.join(out, "aig"), exist_ok=True)
    for fid in order:
        write_aig(inc.g, os.path.join(out, "aig", fid + ".aig"), outs[fid])
    write_aig(inc.g, os.path.join(out, "aig", "ALL.aig"), [l for f in order for l in outs[f]])
    unproved = [f for f in order if res[f][2]["proof"] not in ("UNSAT", "structural")
                and f not in EXPECT_REFUSED_B]
    summary = {
        "functions": len(order),
        "ands_A_sum": sum(res[f][2]["ands_A"] for f in order),
        "ands_swept_alone_sum": sum(alone.values()),
        "ands_shared_store": shared,
        "incremental": {"cpu_s": round(t_inc, 2), **inc.stats},
        "scratch_every_prefix": {"sat_calls": scratch_calls, "cpu_s": round(t_scr, 2)},
        "incremental_equals_scratch": same,
        "proved": sum(1 for f in order if res[f][2]["proof"] in ("UNSAT", "structural")),
        "route_B_refused_expected": EXPECT_REFUSED_B,
        "unproved": unproved,
        "refuted": [f for f in order if res[f][2]["proof"] == "REFUTED"],
        "binary_points": sum(res[f][2]["binary_points"] for f in order),
        "binary_mismatches": sum(res[f][2]["binary_mismatch"] for f in order),
        "store_binary_mismatches": store_bad,
        "store_A_is_B": [f for f in order if res[f][2].get("store_A_is_B")],
    }
    with open(os.path.join(out, "wide.jsonl"), "w") as fh:
        for fid in order:
            fh.write(json.dumps(res[fid][2], sort_keys=True) + "\n")
    stable = {k: v for k, v in summary.items()}
    for k in ("incremental", "scratch_every_prefix"):
        stable[k] = {kk: vv for kk, vv in summary[k].items() if kk != "cpu_s"}
    json.dump(stable, open(os.path.join(out, "wide_summary.json"), "w"), indent=1, sort_keys=True)
    print(json.dumps(summary, indent=1, sort_keys=True))
    ok = not unproved and not summary["refuted"] and summary["binary_mismatches"] == 0 and same \
        and store_bad == 0
    print("WIDE", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main(*sys.argv[1:4])
