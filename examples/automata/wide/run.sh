#!/usr/bin/env bash
# Rerun round 2: wide circuits from Idol source, proved equal to the compiler's output.
#   IL    checkout of clpi/idol-lib at 4ff0c5d
#   IDOL  the Idol host compiler built from clpi/idol bf96bd3 (sha256 822dcb04..., checked below)
#   needs: python3 with python-sat (pip install python-sat), clang (LLVM 18 used), cc
# Writes receipts to ${OUT:-receipts}. Exit 0 only if every check passes.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
: "${IL:?checkout of clpi/idol-lib}"
: "${IDOL:?Idol compiler built from clpi/idol bf96bd3}"
OUT="${OUT:-$here/receipts}"
mkdir -p "$OUT"
echo "822dcb048f613618b5c1791e8f66b3ced4edb1b8a135f78ac6033b09a89deeb8  $IDOL" | sha256sum -c -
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
clang --version | head -1 > "$OUT/tools.txt"
python3 -c "import pysat; print('python-sat', pysat.__version__)" >> "$OUT/tools.txt"
( cd "$OUT" && sha256sum aig_selftest.txt prec.txt wide.jsonl wide_summary.json mutants.txt > SHA256SUMS )
echo "ALL PASS"
