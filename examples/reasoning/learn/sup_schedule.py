#!/usr/bin/env python3
"""Build sup's strategy schedule from measured runs (greedy cover, as Vampire's and E's schedules are built).

Each input is one strategy's results on the same development problems (lines of bench/run_sup.sh:
PROBLEM STATUS SECONDS VERDICT); only checked proofs count. The schedule is a list of (seconds,
options) slices whose times add up to the budget: each step adds the slice that solves the most new
development problems per second, so a slice is chosen for what it adds to the slices before it.
Problems solved by no strategy are left out. The schedule is written as the lines native/supsched
reads: FRACTION<tab>OPTIONS, fractions of the time limit.

usage: sup_schedule.py BUDGET_SECONDS OUT.txt NAME=OPTIONS=RESULTS.txt [...]
       (env SUP_SLICES: the slice lengths to choose from, comma separated; default 0.25,0.5,1,2,4)
"""
import os
import sys


def load(path):
    t = {}
    with open(path) as fh:
        for line in fh:
            p = line.split()
            if len(p) >= 4 and p[1] == "Unsatisfiable" and "CHECKED" in line:
                t[p[0]] = float(p[2])
    return t


def build(budget, strats, slices=(0.25, 0.5, 1.0, 2.0, 4.0)):
    """strats: [(name, options, {problem: seconds})]. Returns [(seconds, name, options, newly solved)]."""
    solved, plan, left = set(), [], budget
    used = {}   # a strategy picked again only extends its own slice (one restart per strategy)
    while left > 1e-9:
        best = None
        for name, opts, t in strats:
            have = used.get(name, 0.0)
            for s in slices:
                if s <= have or s - have > left + 1e-9:
                    continue
                new = {p for p, x in t.items() if x <= s and p not in solved}
                gain = len(new) / (s - have)
                if new and (best is None or gain > best[0]):
                    best = (gain, name, opts, s, new)
        if best is None:
            break
        _, name, opts, s, new = best
        left -= s - used.get(name, 0.0)
        used[name] = s
        solved |= new
        plan = [x for x in plan if x[1] != name] + [(s, name, opts, None)]
    # leftover time goes to the first slice (the strategy that solved most first)
    if plan and left > 1e-9:
        s, n, o, _ = plan[0]
        plan[0] = (s + left, n, o, None)
    # what each slice adds, in order
    out, seen = [], set()
    tbl = {n: t for n, _, t in strats}
    for s, n, o, _ in plan:
        new = {p for p, x in tbl[n].items() if x <= s and p not in seen}
        seen |= new
        out.append((s, n, o, len(new)))
    return out, len(seen)


def main():
    budget, outp = float(sys.argv[1]), sys.argv[2]
    strats = []
    for a in sys.argv[3:]:
        name, opts, path = a.split("=", 2)
        strats.append((name, opts, load(path)))
    sl = tuple(float(x) for x in os.environ.get("SUP_SLICES", "0.25,0.5,1,2,4").split(","))
    plan, total = build(budget, strats, sl)
    union = len(set().union(*[set(t) for _, _, t in strats]))
    with open(outp, "w") as f:
        for s, n, o, k in plan:
            f.write(f"{s / budget:.4f}\t{o}\n")
    for s, n, o, k in plan:
        print(f"{s:6.2f}s  {n:5s} {o or '(default)':24s} +{k}")
    print(f"schedule solves {total} of the {union} any strategy solved (development data)")


if __name__ == "__main__":
    main()
