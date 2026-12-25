"""Route A in Idol: circuit.id derives each circuit from the Idol source; prove it equal.

  python3 -I native.py IL IDOL OUT

Compiles circuit.id (the source-to-circuit evaluator written in Idol) with the Idol compiler,
runs it once per function on the library source, and proves each printed circuit equal, by our
own SAT miter with inputs bound by name, to the circuit wide.py derived (OUT/aig). Python here
only drives the runs and checks; the derivation is Idol's.
"""
import json, os, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aig import AIG, F, T, write_aig  # noqa: E402
from floor import prove_equal, header  # noqa: E402
import wide  # noqa: E402


def read_aag_text(text):
    """ASCII AIGER (inputs first, ANDs in order) into a fresh AIG; returns (g, outputs)."""
    rows = text.split("\n")
    M, I, L, O, A = map(int, rows[0].split()[1:6])
    names = {}
    for r in rows[1 + I + O + A:]:
        if r.startswith("i") and " " in r:
            k, nm = r.split(" ", 1)
            names[int(k[1:])] = nm
    g = AIG()
    lit = {0: F, 1: T}
    for i in range(I):
        v = int(rows[1 + i]); x = g.input(names[i])
        lit[v], lit[v + 1] = x, x ^ 1
    outs = [int(rows[1 + I + j]) for j in range(O)]
    for k in range(A):
        o, a, b = map(int, rows[1 + I + O + k].split())
        r = g.AND(lit[a], lit[b])
        lit[o], lit[o + 1] = r, r ^ 1
    return g, [lit[o] for o in outs], A


def main(lib, idol, out):
    here = os.path.dirname(os.path.abspath(__file__))
    with tempfile.TemporaryDirectory() as w:
        src_id = open(os.path.join(here, "circuit.id")).read()
        if os.environ.get("NATIVE_MUTANT") == "carry_dropped":  # control: run.sh expects FAIL
            line = "        c = lor(st, land(st, x[i], y[i]), land(st, t, c))"
            assert line in src_id
            src_id = src_id.replace(line, "        c = 0")
        open(os.path.join(w, "circuit.id"), "w").write(src_id)
        c = subprocess.run([idol, "dump-c", os.path.join(w, "circuit.id")], capture_output=True, text=True)
        if c.returncode:
            raise SystemExit("circuit.id: dump-c failed: " + c.stderr[-300:])
        open(os.path.join(w, "c.c"), "w").write(c.stdout)
        subprocess.run(["cc", "-O2", "-w", "-o", "circuit", "c.c", "-lm"], cwd=w, check=True, capture_output=True)
        exe = os.path.join(w, "circuit")
        a_ands = {json.loads(l)["id"]: json.loads(l)["ands_A"] for l in open(os.path.join(out, "wide.jsonl"))}
        os.makedirs(os.path.join(out, "native"), exist_ok=True)
        rows, ok = [], True
        for fid, unit, fn, doms in wide.MANIFEST:
            spec = f"fn {fn}\nglobals {' '.join(wide.GLOBALS.get(unit, ()))}\n"
            for lo, hi in doms:
                b, signed = wide.width(lo, hi)
                spec += f"arg {b} {1 if signed else 0}\n"
            src = open(os.path.join(lib, unit)).read()
            p = subprocess.run([exe], input=spec + "src\n" + src, capture_output=True, text=True)
            if p.returncode:
                rows.append({"id": fid, "error": (p.stdout + p.stderr)[-200:]}); ok = False
                print(f"{fid}: Idol evaluator failed: {(p.stdout + p.stderr)[-200:]}", flush=True)
                continue
            g, outs, raw = read_aag_text(p.stdout)
            path = os.path.join(out, "native", fid + ".aig")
            write_aig(g, path, outs)
            proved = prove_equal(os.path.join(out, "aig", fid + ".aig"), path)
            ok &= proved
            rows.append({"id": fid, "ands_idol": raw, "ands_python": a_ands[fid], "proved_equal": proved})
            print(f"{fid}: Idol evaluator {raw} ANDs, Python route A {a_ands[fid]}, proved equal {proved}", flush=True)
    with open(os.path.join(out, "native.jsonl"), "w") as fh:
        for r in rows:
            fh.write(json.dumps(r, sort_keys=True) + "\n")
    print("NATIVE", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main(*sys.argv[1:4])
