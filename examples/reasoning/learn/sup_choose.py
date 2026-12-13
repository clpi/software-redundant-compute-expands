#!/usr/bin/env python3
"""Choose sup's strategies for one problem from the problems most like it (k nearest neighbours).

fit:   sup_choose.py fit MODEL.json FEATURES.txt BUDGET NAME=OPTIONS=RESULTS.txt ...
       FEATURES.txt has a line per development problem: PROBLEM and the numbers `sup --features` prints.
       Each RESULTS file is one strategy's runs on development problems (bench/run_sup.sh lines; only
       checked proofs count). A problem a strategy was not run on counts as not solved by it.
pick:  sup_choose.py pick MODEL.json BUDGET < "% features ..." line from `sup --features`
       prints a schedule in native/supsched's format (FRACTION<tab>OPTIONS).

The schedule for a problem: the model's first slice (the strategy that solves most development problems
fastest), then a greedy cover (learn/sup_schedule.py) of the K problems nearest in feature space, then the
global schedule's remaining slices until the budget is spent. Features are compared on a log scale,
each divided by its spread over the development problems.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sup_schedule import load, build  # noqa: E402

K = 80
FIRST = 0.25
SLICES = (0.05, 0.1, 0.25, 0.5, 1.0, 2.0)   # short slices: many problems fall to some strategy within a fraction of a second


def vec(nums):
    return [math.log1p(max(0.0, float(x))) for x in nums]


def fit(out, feats, budget, specs):
    F = {}
    for line in open(feats):
        p = line.split()
        if len(p) > 1:
            F[p[0]] = vec(p[1:])
    strats = []
    for a in specs:
        name, opts, path = a.split("=", 2)
        strats.append((name, opts, {q: x for q, x in load(path).items() if q in F}))
    names = sorted(F)
    cols = list(zip(*[F[n] for n in names]))
    mu = [sum(c) / len(c) for c in cols]
    sd = [(sum((x - m) ** 2 for x in c) / len(c)) ** 0.5 or 1.0 for c, m in zip(cols, mu)]
    plan, _ = build(budget, strats, SLICES)
    # the first slice: the strategy that solves most problems within FIRST seconds
    first = max(strats, key=lambda s: sum(1 for x in s[2].values() if x <= FIRST))
    json.dump({"mu": mu, "sd": sd, "budget": budget, "first": [first[0], first[1]],
               "problems": {n: F[n] for n in names},
               "strategies": [[n, o, t] for n, o, t in strats],
               "global": [[s, n, o] for s, n, o, _ in plan]}, open(out, "w"))


def pick(model, budget, line):
    for s, o in plan_for(json.load(open(model)), budget, line):
        print(f"{s / budget:.4f}\t{o}")


def plan_for(M, budget, line):
    nums = line.split()
    if nums and nums[0] == "%":
        nums = nums[2:]
    q = vec(nums)
    mu, sd = M["mu"], M["sd"]
    z = lambda v: [(x - m) / s for x, m, s in zip(v, mu, sd)]
    zq = z(q)
    dist = sorted((sum((a - b) ** 2 for a, b in zip(z(v), zq)), p) for p, v in M["problems"].items())
    near = {p for _, p in dist[:K]}
    strats = [(n, o, {p: x for p, x in t.items() if p in near}) for n, o, t in M["strategies"]]
    fname, fopts = M["first"]
    first = min(FIRST, budget)   # a budget under FIRST gets the first slice alone
    out = [(first, fopts)]
    left = budget - first
    # problems the first slice already solves need nothing more
    done = {p for n, o, t in strats if n == fname for p, x in t.items() if x <= first}
    strats = [(n, o, {p: x for p, x in t.items() if p not in done}) for n, o, t in strats]
    plan, _ = build(left, strats, SLICES) if left > 0 else ([], 0)
    used = set()
    for s, n, o, g in plan:
        if g:
            out.append((s, o)); used.add(n); left -= s
    left = budget - sum(s for s, _ in out)
    for s, n, o in M["global"]:
        if left <= 1e-9:
            break
        if n in used:
            continue
        s = min(s, left); out.append((s, o)); used.add(n); left -= s
    if left > 1e-9:
        out[0] = (out[0][0] + left, out[0][1])
    return out


def main():
    if len(sys.argv) >= 5 and sys.argv[1] == "fit":
        fit(sys.argv[2], sys.argv[3], float(sys.argv[4]), sys.argv[5:])
    elif len(sys.argv) == 4 and sys.argv[1] == "pick":
        pick(sys.argv[2], float(sys.argv[3]), sys.stdin.readline())
    else:
        print(__doc__, file=sys.stderr)
        sys.exit(2)


if __name__ == "__main__":
    main()
