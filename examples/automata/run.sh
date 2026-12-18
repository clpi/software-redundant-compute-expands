#!/bin/sh
# Rerun the automata/circuit proofs, controls, Lean mutants, and both engines on real idol-lib code.
#   IL    checkout of clpi/idol-lib at 4ff0c5d (or containing it; checked out to that commit's files)
#   IDOL  the Idol host compiler built from clpi/idol bf96bd3 (sha256 822dcb04..., checked below)
#   LEAN  lean 4.19.0
#   OUT   receipts directory (default receipts)
set -eu
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
: "${IL:?checkout of clpi/idol-lib}"
: "${IDOL:?Idol compiler built from clpi/idol bf96bd3}"
OUT="${OUT:-receipts}"
mkdir -p "$OUT"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT HUP INT TERM

echo "822dcb048f613618b5c1791e8f66b3ced4edb1b8a135f78ac6033b09a89deeb8  $IDOL" | sha256sum -c -
got=$(git -C "$IL" rev-parse HEAD)
case "$got" in 4ff0c5d*) echo "pin ok idol-lib $got";; *) echo "WRONG PIN idol-lib $got (need 4ff0c5d)"; exit 1;; esac
"$LEAN" --version

echo "== Lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|partial)([^[:alnum:]_]|$)' Automata.lean AutomataControls.lean; then
  echo "escape found"; exit 1; fi
cp Automata.lean AutomataControls.lean "$tmp/"
LOG="$OUT/lean.txt"; : > "$LOG"
for f in Automata AutomataControls; do
  (cd "$tmp" && LEAN_PATH="$tmp" "$LEAN" -DwarningAsError=true -o "$f.olean" "$f.lean") >> "$LOG" 2>&1 || { cat "$LOG"; exit 1; }
done
if grep -Eq 'sorryAx|error:|warning:' "$LOG"; then cat "$LOG"; exit 1; fi
n=$(grep -c 'depends on axioms\|does not depend on any axioms' "$LOG")
bad=$(sed -n 's/.*depends on axioms: \[\([^]]*\)\].*/\1/p' "$LOG" | tr ',' '\n' | sed 's/^ *//; s/ *$//' | sort -u | grep -vxE 'propext|Classical.choice|Quot.sound' || true)
[ -z "$bad" ] || { echo "axiom outside allowed set: $bad"; exit 1; }
echo "PASS Lean: $n theorems printed, axioms within propext, Classical.choice, Quot.sound" | tee -a "$LOG"

echo "== Lean mutants (each must fail to compile)"
mutant() { name=$1; file=$2; from=$3; to=$4
  rm -rf "$tmp/m"; mkdir "$tmp/m"; cp Automata.lean AutomataControls.lean "$tmp/m/"
  python3 -I -c "import sys;s=open(sys.argv[1]).read();assert sys.argv[2] in s, sys.argv[2];open(sys.argv[1],'w').write(s.replace(sys.argv[2],sys.argv[3],1))" "$tmp/m/$file" "$from" "$to"
  ok=1
  for f in Automata AutomataControls; do
    (cd "$tmp/m" && LEAN_PATH="$tmp/m" "$LEAN" -DwarningAsError=true -o "$f.olean" "$f.lean" > "$tmp/m/out" 2>&1) || ok=0
  done
  if [ $ok -eq 1 ]; then echo "MUTANT SURVIVED $name"; exit 1; else echo "mutant killed $name" | tee -a "$LOG"; fi; }
mutant cascade-reads-old-output Automata.lean 'step := fun s a => (A.step s.1 a, B.step s.2 (A.out (A.step s.1 a)))' 'step := fun s a => (A.step s.1 a, B.step s.2 (A.out s.1))'
mutant hom-without-output Automata.lean '  out : ∀ s, B.out (h s) = A.out s
' ''
mutant memo-overwrites Automata.lean 'if k ∈ keys S then S else S ++ [(k, f k)]' 'S ++ [(k, f k)]'
mutant hashcons-wrong-index Automata.lean '  | some i => (S, i)' '  | some i => (S, 0)'
mutant synth-swaps-children Automata.lean 'mkMux q.1 n p.2 q.2' 'mkMux q.1 n q.2 p.2'
mutant cofactor-negated Automata.lean 'fun x => t (fun j => if j = v then b else x j)' 'fun x => t (fun j => if j = v then !b else x j)'
mutant c1-claims-output-free-quotient AutomataControls.lean 'beh toggle [()] ≠ beh stuck [()]' 'beh toggle [()] = beh stuck [()]'
mutant c6-claims-synthesis-without-below AutomataControls.lean '(synth 0 (fun x => x 0) []).2 ≠' '(synth 0 (fun x => x 0) []).2 ='

echo "== automata: learned from the compiled Idol predicates, composed in one residual store"
python3 -I automata.py "$IL" "$IDOL" "$OUT" > "$OUT/automata.txt" || { cat "$OUT/automata.txt"; exit 1; }
grep -vE '^(learned|product)' "$OUT/automata.txt"

echo "== circuits: tables from the compiled Idol functions, synthesis, exhaustive check, then the learned automata"
python3 -I circuitize.py tables "$IL" "$IDOL" "$OUT/tables"
python3 -I circuitize.py build "$OUT/tables" "$IL" "$OUT/learned.json" > "$OUT/circuits.txt" || { cat "$OUT/circuits.txt"; exit 1; }
cat "$OUT/circuits.txt"

echo "== one log: both faces appended in order"
cat "$OUT/tables/face-circuit.jsonl" "$OUT/face-automata.jsonl" > "$OUT/hypergraph.jsonl"
python3 -I - "$OUT/hypergraph.jsonl" <<'PY'
import json, sys
recs = [json.loads(l) for l in open(sys.argv[1])]
ids = {r["id"] for r in recs if "id" in r}
for r in recs:
    for k in ("lo", "hi", "node"):
        assert k not in r or r[k] in ids, ("dangling", r)
    if r["edge"] == "product":
        assert all(x in ids for x in r["of"])
    if r["edge"] == "state":
        st = r["step"]
        assert all(s[2] in ids for s in st)
        assert st[0][0] == 0 and st[-1][1] == 255 and all(a[1] + 1 == b[0] for a, b in zip(st, st[1:])), "ranges must cover 0..255"
auto = {r["fn"] for r in recs if r["edge"] == "denotes" and r["color"].startswith("automaton")}
circ = {r["fn"].split(":")[1] for r in recs if r["edge"] == "denotes" and r["fn"].startswith("auto:")}
assert auto == circ, (auto, circ)
# the automata face is lossless: rebuild each learned automaton from the log and compare
learned = json.load(open(sys.argv[1].rsplit("/", 1)[0] + "/learned.json"))
trans = {r["id"]: (r["accept"], [t for lo, hi, t in r["step"] for _ in range(lo, hi + 1)])
         for r in recs if r["edge"] == "state"}
root = {r["fn"]: r["node"] for r in recs if r["edge"] == "denotes" and r["color"].startswith("automaton")}
for nm, d in learned.items():
    num, q = {}, [(root[nm], 0)]
    seen = {root[nm]: 0}; order = [root[nm]]; i = 0
    while i < len(order):
        x = order[i]; i += 1
        for t in trans[x][1]:
            if t not in seen:
                seen[t] = len(order); order.append(t)
    assert [trans[x][0] for x in order] == d["out"], nm
    assert [[seen[t] for t in trans[x][1]] for x in order] == d["trans"], nm
print(f"one log: {len(recs)} records, every reference resolves, {len(auto)} automata on both faces, each rebuilt exactly from the log")
PY

(cd "$OUT" && find . -type f ! -name SHA256SUMS.txt | sort | xargs sha256sum > SHA256SUMS.txt)
echo "ALL PASS"
