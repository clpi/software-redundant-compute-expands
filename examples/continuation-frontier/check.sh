#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -W error replay.py
python3 -W error stairs_replay.py
python3 -W error crc/replay.py
python3 -W error crc/compare.py
python3 -W error cover_replay.py
python3 -W error symbolic_bytecode.py
