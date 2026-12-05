#!/usr/bin/env python3
"""Z3 as an axiom selector for the union: Z3 says which input clauses its refutation needs (its unsat
core), and Vampire then proves the problem from those clauses alone.

Z3's own verdict is never trusted. What this prints is Vampire's output on the core, a proof from a
subset of the problem's own clauses, which the portfolio replays and checks against the full problem
like any other Vampire proof. If Z3 finds no core, or Vampire finds no proof from it, this reports no
proof.

usage: z3core.py PROBLEM.p ROOT LIMIT_SECONDS
env: Z3 (binary), VAMPIRE, Z3_MEMORY_MB (default 2048; Z3 grows to several GB on some problems)
"""
import os
import re
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REASON = os.path.dirname(HERE)
sys.path.insert(0, REASON)
sys.path.insert(0, os.path.join(REASON, "bench"))
sys.path.insert(0, HERE)
from check_hyp import read_problem  # noqa: E402
from tosmt_eq import convert  # noqa: E402
from replay import tptp_clause  # noqa: E402

Z3 = os.environ.get("Z3", "z3")
VAMPIRE = os.environ.get("VAMPIRE", "vampire")


def main():
    prob, root, limit = sys.argv[1], sys.argv[2], float(sys.argv[3])
    t0 = time.time()
    cls = read_problem(prob, root)
    smt = convert(prob, root, named=True)
    smt = "(set-option :produce-unsat-cores true)\n" + smt + "(get-unsat-core)\n"
    with tempfile.TemporaryDirectory() as d:
        sp = os.path.join(d, "p.smt2")
        open(sp, "w").write(smt)
        mem = os.environ.get("Z3_MEMORY_MB", "2048")
        try:
            r = subprocess.run([Z3, f"-T:{max(1, int(limit))}", f"memory_max_size={mem}", sp],
                               capture_output=True, text=True, timeout=limit + 2)
            out = r.stdout
        except subprocess.TimeoutExpired:
            out = ""
        lines = out.strip().splitlines()
        if not lines or lines[0].strip() != "unsat":
            print("% z3core: Z3 found no refutation")
            print("% SZS status GaveUp")
            return 1
        names = re.findall(r"\|?t_c_([^\s|()]+)\|?", " ".join(lines[1:]))
        core = [n for n in names if n in cls]
        if not core or len(core) != len(names):
            print("% z3core: Z3's core does not name the problem's clauses")
            print("% SZS status GaveUp")
            return 1
        print(f"% z3core: core of {len(core)} of {len(cls)} clauses after {time.time() - t0:.2f} s")
        cp = os.path.join(d, "core.p")
        open(cp, "w").write("\n".join(f"cnf({n},axiom, {tptp_clause(*cls[n])})." for n in core) + "\n")
        left = limit - (time.time() - t0)
        if left < 1:
            print("% SZS status Timeout")
            return 1
        try:
            r = subprocess.run([VAMPIRE, "--mode", "casc", "-t", str(max(1, int(left))), cp],
                               capture_output=True, text=True, timeout=left + 2)
            sys.stdout.write(r.stdout)
        except subprocess.TimeoutExpired:
            print("% SZS status Timeout")
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
