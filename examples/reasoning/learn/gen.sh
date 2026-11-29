#!/bin/sh
# one training problem: prove with final6, keep the proof only if the checker accepts it
p=$1; P=/tmp/claude-0/bench/src/proofatlas-tptp-subset; b=$(basename $p .p); o=/tmp/claude-0/bench/lib/proofs/$b.json
timeout 31 /tmp/claude-0/bench/final6/native.sh $P/$p --root $P --proof-json $o.tmp > /dev/null 2>&1
if [ -s $o.tmp ] && python3 /home/user/software-redundant-compute-expands/examples/reasoning/check_hyp.py $P/$p $o.tmp --root $P 2>/dev/null | tail -n 1 | grep -q CHECKED; then mv $o.tmp $o; echo "$b ok"; else rm -f $o.tmp; echo "$b no"; fi
