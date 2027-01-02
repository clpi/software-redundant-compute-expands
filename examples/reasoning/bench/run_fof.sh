#!/bin/bash
# sup on first-order (fof) problems: fof/fof2cnf.py converts, sup proves the clauses in the time left,
# check_fof.py checks the conversion and check_gen.py the proof. 10 s per problem in all, 4 at a time.
# usage: ROOT=TPTP_DIR bench/run_fof.sh LIST OUTDIR > results.txt   (env SUP (default native/supsched), LIMIT,
#        FOF_SINE: SInE tolerance:depth for the second clause file that schedule slices marked @alt use; default 1.2:1000;
#        FOF_SINES: more SInE clause files, as NAME=TOL:DEPTH[:GEN] separated by spaces, for slices marked @alt:NAME
#        (written as OUTDIR/PROBLEM.sine_NAME.p; give each run its own OUTDIR);
#        default the settings the first-order schedule was learned with)
# a line per problem: PROBLEM STATUS SECONDS VERDICT, where SECONDS counts conversion and search together
# and VERDICT is CHECKED only if both checkers pass
RS=$(cd "$(dirname "$0")/.." && pwd)
R=${ROOT:?set ROOT to the TPTP directory}; S=${SUP:-$RS/native/supsched}; O=$2; mkdir -p "$O"; L=${LIMIT:-10}
# first-order problems have their own schedule (native/sup_fof.schedule), learned on first-order training problems
[ -z "$SUP_SCHED" ] && [ -r $RS/native/sup_fof.schedule ] && SUP_SCHED=$RS/native/sup_fof.schedule
one() { p=$1; b=$(echo "$p" | tr / _); t0=$(date +%s.%N); st=""
  left() { awk -v a=$t0 -v b=$(date +%s.%N) -v l=$L 'BEGIN { r = l - (b - a); printf "%.2f", (r > 0.01 ? r : 0.01) }'; }   # both conversions share the one limit
  timeout $(left) python3 $RS/fof/fof2cnf.py "$R/$p" --root $R $O/$b.cnf.p $O/$b.cert.json > /dev/null 2>&1; rc=$?
  alt=""; if [ $rc = 0 ] && [ "$FOF_SINE" != none ] && grep -Eq "@alt([[:space:]]|$)" "${SUP_SCHED:-$RS/native/sup.schedule}"; then
    timeout $(left) python3 $RS/fof/fof2cnf.py "$R/$p" --root $R --sine ${FOF_SINE:-1.2:1000} $O/$b.alt.p $O/$b.alt.json > /dev/null 2>&1 && alt=$O/$b.alt.p; fi
  envs=(); if [ $rc = 0 ]; then for ns in $FOF_SINES; do n=${ns%%=*}; spec=${ns#*=}
    grep -Eq "@alt:$n([[:space:]]|$)" "${SUP_SCHED:-$RS/native/sup.schedule}" || continue
    # named files live under sine_NAME, apart from the primary (cnf) and @alt (alt) files; a failed conversion
    # is reported on stderr, and its slices are skipped (SUP_ALT_NAME is set empty, whatever the caller exported)
    if timeout $(left) python3 $RS/fof/fof2cnf.py "$R/$p" --root $R --sine $spec $O/$b.sine_$n.p $O/$b.sine_$n.json > /dev/null 2>&1
    then envs+=("SUP_ALT_$n=$O/$b.sine_$n.p"); else envs+=("SUP_ALT_$n="); echo "% $p: SInE clause file $n ($spec) failed or timed out; its slices are skipped" >&2; fi; done; fi
  rem=$(awk -v a=$t0 -v b=$(date +%s.%N) -v l=$L 'BEGIN { printf "%.2f", l - (b - a) }')
  if [ $rc = 0 ] && awk -v r=$rem 'BEGIN { exit !(r > 0.2) }'; then
    out=$(env SUP_ALT=$alt "${envs[@]}" timeout $(awk -v r=$rem 'BEGIN { printf "%d", r + 5 }') $S $O/$b.cnf.p --root $O --limit $rem --proof-json $O/$b.json 2>&1)
    st=$(echo "$out" | grep -o "SZS status [A-Za-z]*" | cut -d' ' -f3)
  else st=${st:-ConversionFailed}; fi
  sec=$(awk -v a=$t0 -v b=$(date +%s.%N) 'BEGIN { printf "%.2f", b - a }')
  ck=none
  if [ "$st" = Unsatisfiable ]; then
    f=cnf; echo "$out" | grep -Eq "^% strategy.* @alt([[:space:]]|$)" && f=alt   # the clause file the proof refutes
    n=$(echo "$out" | grep "^% strategy" | grep -o "@alt:[A-Za-z0-9_]*" | head -1 | cut -d: -f2); [ -n "$n" ] && f=sine_$n
    c1=$(timeout 300 python3 $RS/fof/check_fof.py "$R/$p" $O/$b.$f.p $O/$b.$( [ $f = cnf ] && echo cert || echo $f ).json --root $R | tail -1)
    c2=$(timeout 120 python3 $RS/check_gen.py $O/$b.$f.p $O/$b.json --root $O | tail -1)
    case "$c1" in CHECKED*) case "$c2" in CHECKED*) ck=CHECKED;; *) ck="proof:${c2:0:50}";; esac;; *) ck="conversion:${c1:0:50}";; esac
  fi
  echo "$p ${st:-crash} $sec $ck"; }
FOF_SINES=${FOF_SINES-"s22=2.0:2 s2310=2.0:30:10"}
export -f one; export R S O L RS FOF_SINE FOF_SINES SUP_SCHED
cat "$1" | xargs -P 4 -I{} bash -c 'one "$1"' _ {}   # each entry is an argument, never part of the script
