#!/usr/bin/env bash
# Rerun round 2: wide circuits from Idol source, proved equal to the compiler's output.
#   IL    checkout of clpi/idol-lib at 4ff0c5d
#   IDOL  the Idol host compiler built from clpi/idol bf96bd3 (sha256 822dcb04..., checked below);
#         it compiles the idol-lib sources, which are still legacy Idol
#   IDOLC the native compiler built from clpi/idol-compiler 065b482 (sha256 f73a0fe4..., checked below);
#         it compiles circuit.id, which is SPEC Idol. Build: in that checkout,
#         bootstrap/x86/idol compile --backend=direct --no-cache --target=x86_64-linux-gnu lib/compiler/self/host/assemble.id -o assemble
#         ./assemble lib/compiler/self/host/sections.txt > driver.id
#         bootstrap/x86/idol compile --backend=direct --no-cache --target=x86_64-linux-gnu driver.id -o idol
#   needs: python3 with python-sat (pip install python-sat), clang (LLVM 18 used), cc
# Writes receipts to ${OUT:-receipts}. Exit 0 only if every check passes.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
: "${IL:?checkout of clpi/idol-lib}"
: "${IDOL:?Idol compiler built from clpi/idol bf96bd3}"
: "${IDOLC:?native compiler built from clpi/idol-compiler 065b482}"
OUT="${OUT:-$here/receipts}"
mkdir -p "$OUT"
echo "822dcb048f613618b5c1791e8f66b3ced4edb1b8a135f78ac6033b09a89deeb8  $IDOL" | sha256sum -c -
echo "f73a0fe4d6536e4a623a6c21b9ce91303668409ed347071490014a0bfd0159df  $IDOLC" | sha256sum -c -
# circuit.id must meet idol-compiler SPEC.md's surface rules
python3 -I "$here/spec_check.py" "$here/circuit.id" | tee "$OUT/spec_check.txt"
got="$(git -C "$IL" rev-parse HEAD)"
case "$got" in 4ff0c5d*) echo "pin ok idol-lib $got";; *) echo "WRONG PIN idol-lib $got (need 4ff0c5d)"; exit 1;; esac
python3 -I "$here/aig.py" | tee "$OUT/aig_selftest.txt"
grep -q "bad: 0" "$OUT/aig_selftest.txt"
python3 -I "$here/prec.py" "$IDOL" "$OUT/prec.txt"
python3 -I "$here/wide.py" "$IL" "$IDOL" "$OUT" | tee "$OUT/wide.txt"
grep -q "^WIDE PASS" "$OUT/wide.txt"
# controls: each planted fault must make wide.py fail
for m in fmod_drops_top_bit lshr_one_short sweep_trusts_signatures table_off_by_one phi_first_arm; do
  if WIDE_MUTANT=$m python3 -I "$here/wide.py" "$IL" "$IDOL" "$(mktemp -d)" > /dev/null 2>&1; then
    echo "MUTANT $m SURVIVED"; exit 1
  fi
  echo "mutant $m killed" | tee -a "$OUT/mutants.txt.new"
done
mv "$OUT/mutants.txt.new" "$OUT/mutants.txt"
# route A in Idol: circuit.id derives every circuit; each proved equal to wide.py's
python3 -I "$here/native.py" "$IL" "$IDOLC" "$OUT" | tee "$OUT/native.txt"
grep -q "^NATIVE PASS" "$OUT/native.txt"
mt="$(mktemp -d)"; cp -r "$OUT/aig" "$OUT/wide.jsonl" "$mt/"
NATIVE_MUTANT=carry_dropped python3 -I "$here/native.py" "$IL" "$IDOLC" "$mt" > "$mt/log" 2>&1 || true
if ! grep -q "^NATIVE FAIL" "$mt/log"; then echo "MUTANT carry_dropped SURVIVED"; exit 1; fi
echo "mutant carry_dropped killed" | tee -a "$OUT/mutants.txt"
# the floor: committed circuits (floor/, chosen by floor.py with ABC) re-proved against this run
python3 -I "$here/verify.py" "$here/floor" "$OUT" | tee "$OUT/floor.txt"
grep -q "^FLOOR PASS" "$OUT/floor.txt"
# control: a floor circuit with one output flipped must fail the re-proof
bad="$(mktemp -d)"; cp "$here"/floor/*.aig "$bad/"
python3 - "$bad/md5.turn.aig" <<'PY'
import sys
p = sys.argv[1]; d = bytearray(open(p, "rb").read())
first = d.index(b"\n") + 1; end = d.index(b"\n", first)
d[first:end] = str(int(d[first:end]) ^ 1).encode()
open(p, "wb").write(bytes(d))
PY
if python3 -I "$here/verify.py" "$bad" "$OUT" > /dev/null 2>&1; then echo "MUTANT flipped_floor_output SURVIVED"; exit 1; fi
echo "mutant flipped_floor_output killed" | tee -a "$OUT/mutants.txt"
python3 -I "$here/verify.py" "$here/floor" "$OUT" > /dev/null  # restore floor_verify.jsonl
# optional: regenerate the floor with ABC (time-bounded search, so it can differ run to run)
if [ -n "${ABC:-}" ]; then python3 -I "$here/floor.py" "$ABC" "$OUT" "${ABC_T:-30}" | tee "$OUT/floor_regen.txt"; fi
clang --version | head -1 > "$OUT/tools.txt"
python3 -c "import pysat; print('python-sat', pysat.__version__)" >> "$OUT/tools.txt"
( cd "$OUT" && sha256sum spec_check.txt aig_selftest.txt prec.txt wide.jsonl wide_summary.json mutants.txt floor_verify.jsonl native.jsonl aig/*.aig > SHA256SUMS )
echo "ALL PASS"
