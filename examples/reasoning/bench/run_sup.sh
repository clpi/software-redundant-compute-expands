#!/bin/bash
# sup (general clauses) on a problem list, 10 s each, 4 at a time; every proof checked by check_gen.py
# usage: ROOT=TPTP_DIR bench/run_sup.sh LIST OUTDIR > results.txt   (env SUP, LIMIT, LIBF: a sup_lib.py library)
# a line per problem: PROBLEM STATUS SECONDS CHECKER-VERDICT
RS=$(cd "$(dirname "$0")/.." && pwd)   # examples/reasoning
R=${ROOT:?set ROOT to the TPTP directory}; S=${SUP:-$RS/native/sup}; O=$2; mkdir -p "$O"; L=${LIMIT:-10}
CG=$RS/check_gen.py
one() { p=$1; b=$(echo $p | tr / _); LA=""; if [ -n "$LIBF" ]; then python3 $SL select $LIBF $R/$p $R $O/$b.lem >/dev/null 2>&1; LA="--lib $O/$b.lem"; fi; out=$(timeout $((L+5)) $S $R/$p --root $R --limit $L --proof-json $O/$b.json $LA 2>&1); st=$(echo "$out" | grep -o "SZS status [A-Za-z]*" | cut -d' ' -f3); sec=$(echo "$out" | grep -o "secs [0-9.]*" | cut -d' ' -f2);
  ck=none; [ "$st" = Unsatisfiable ] && ck=$(timeout 120 python3 $CG $R/$p $O/$b.json --root $R | tail -1 | cut -c1-60)
  echo "$p ${st:-crash} ${sec:-0} $ck"; }
export -f one; SL=$RS/learn/sup_lib.py; export R S O L CG SL LIBF
cat $1 | xargs -P 4 -I{} bash -c 'one {}'
