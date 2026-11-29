#!/bin/sh
# cross-fitting on the training half: a problem in fold A uses the library and hints learned from
# fold B and the other way round, so no problem sees its own proof. args: OPTIONS... -- hyper args
P=$1; shift
b=$(basename "$P")
if grep -q "/$b\$" /tmp/claude-0/bench/lib/foldA.txt; then F=B; else F=A; fi
export HYPER_LIB=/tmp/claude-0/bench/lib/lib$F.jsonl HYPER_HINTS=/tmp/claude-0/bench/lib/hints$F.jsonl
exec /tmp/claude-0/bench/cfg/hyperH "$P" "$@"
