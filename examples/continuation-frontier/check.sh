#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -E -B -W error replay.py
python3 -E -B -W error stairs_replay.py
python3 -E -B -W error crc/replay.py
python3 -E -B -W error crc/compare.py
python3 -E -B -W error cover_replay.py
python3 -E -B -W error symbolic_bytecode.py
python3 -E -B -O -W error symbolic_replay_controls.py
python3 -E -B -O -W error budget_replay.py
python3 -E -B -O -W error correlated_replay.py
python3 -E -B -O -W error prefix_replay.py
