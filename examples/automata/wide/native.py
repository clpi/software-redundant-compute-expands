"""Route A in Idol: circuit.id derives each circuit from the Idol source; prove it equal.

  python3 -I native.py IL IDOLC OUT

circuit.id is written in SPEC Idol (idol-compiler SPEC.md). IDOLC is the native compiler built
from clpi/idol-compiler at the pin in run.sh. This compiles circuit.id, runs it once per function
on the library source (request lines, then "src", then the source, on stdin), and proves each
printed circuit equal, by our own SAT miter with inputs bound by name, to the circuit wide.py
derived (OUT/aig). Python here only drives the runs and checks; the derivation is Idol's.
The program runs in continuation-passing form, so it gets an unlimited stack (ulimit -s).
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
        if i not in names:  # inputs are bound by name in the proof, so an unnamed one is a writer bug
            raise SystemExit(f"input {i} has no name in the circuit's symbol table")
        v = int(rows[1 + i]); x = g.input(names[i])
        lit[v], lit[v + 1] = x, x ^ 1
    outs = [int(rows[1 + I + j]) for j in range(O)]
    for k in range(A):
        o, a, b = map(int, rows[1 + I + O + k].split())
        r = g.AND(lit[a], lit[b])
        lit[o], lit[o + 1] = r, r ^ 1
    return g, [lit[o] for o in outs], A


CARRY = "merge:(w:i64) (i:i64) (u:i64) (x:i64) (y:i64) (negate:i64) (k:((g:((q:i64) i64)) (r:i64) i64)) (h:((q:i64) i64)) (v:i64) i64 = disjoin h u v (onward x y negate w i k)"


def main(lib, idolc, out):
    here = os.path.dirname(os.path.abspath(__file__))
    with tempfile.TemporaryDirectory() as w:
        src_id = open(os.path.join(here, "circuit.id")).read()
        if os.environ.get("NATIVE_MUTANT") == "carry_dropped":  # control: run.sh expects FAIL
            assert CARRY in src_id
            src_id = src_id.replace(CARRY, CARRY.split(" = ")[0] + " = onward x y negate w i k h 0")
        open(os.path.join(w, "circuit.id"), "w").write(src_id)
        c = subprocess.run([idolc, "compile", "--backend=direct", "--no-cache", "--target=x86_64-linux-gnu",
                            os.path.join(w, "circuit.id"), "-o", os.path.join(w, "circuit")], capture_output=True, text=True)
        if c.returncode:
            raise SystemExit("circuit.id: compile failed: " + (c.stdout + c.stderr)[-300:])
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
            p = subprocess.run(["bash", "-c", "ulimit -s unlimited; exec \"$0\"", exe], input=spec + "src\n" + src, capture_output=True, text=True)
            if p.returncode or not p.stdout.startswith("aag"):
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
