"""checks for direct replayed steps: a step of another prover's proof repeated as one inference
(resolution, superposition, equality resolution) or a short chain of them ("chain"), checked with no
search. run with python3 tests/chain_rule.py (needs native/hyper or HYPER=path for steps that fall back)"""
import copy
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, "union"))
sys.path.insert(0, os.path.join(HERE, "tests"))
import replay  # noqa: E402
from ext_rule import PROBLEM, E_OUT, check, HYPER  # noqa: E402

# a rewrite chain: f(a) = b needs a1 then a2 (E writes it as one step, rw(rw(...)))
E_CHAIN = """# SZS status Unsatisfiable
# SZS output start CNFRefutation
     0 :  : equal(f(X1), g(X1)) : initial("t.p", a1)
     1 :  : equal(g(a), b) : initial("t.p", a2)
     2 : neg : ~equal(f(a), b) : initial("t.p", goal)
     5 : neg : [] : cn(rw(rw(2, 0), 1)) : 'proof'
# SZS output end CNFRefutation
"""


def main():
    if not os.path.exists(HYPER):
        print(f"skipped: no native prover at {HYPER}")
        return 0
    d = tempfile.mkdtemp()
    open(os.path.join(d, "t.p"), "w").write(PROBLEM)
    cases = []
    proof = replay.replay(os.path.join(d, "t.p"), d, E_OUT, HYPER, 5)
    direct = [i for i, s in enumerate(proof) if "from" in s and s.get("rule") != "ext"]
    cases.append(("single direct steps", proof, "CHECKED"))
    chain_proof = replay.replay(os.path.join(d, "t.p"), d, E_CHAIN, HYPER, 5)
    ch = [i for i, s in enumerate(chain_proof) if s.get("rule") == "chain"]
    cases.append(("a rewrite chain", chain_proof, "CHECKED"))
    bad = []
    if not direct:
        bad.append("no direct step was made")
    if not ch:
        bad.append("no chain was made")

    def mut(name, base, i, f):
        p = copy.deepcopy(base)
        f(p[i])
        cases.append((name, p, "REJECTED"))
    if direct:
        k = direct[-1]
        mut("a direct step with a wrong conclusion", proof, k, lambda s: s.update(head=["=", ["f", ["a"]], ["c"]]))
        mut("a direct step citing a later clause", proof, direct[0], lambda s: s["from"].__setitem__(0, proof[-1]["id"]))
    if ch:
        i = ch[0]
        mut("a chain ending in another clause", chain_proof, i, lambda s: s["chain"][-1].update(head=["c"]))
        mut("a chain whose clause differs from its last inference", chain_proof, i, lambda s: s.update(head=["c"], body=[]))
        mut("a chain with a problem clause inside", chain_proof, i,
            lambda s: s["chain"].insert(0, {"id": "z", "head": ["c"], "body": [], "input": "a1"}))
        mut("a chain with a parent left out", chain_proof, i, lambda s: s.update(**{"from": s["from"][1:]}))
        mut("a chain with a replayed step inside", chain_proof, i,
            lambda s: s["chain"].insert(0, {"id": "z", "head": ["c"], "body": [], "rule": "ext", "from": [], "sk": {}, "sub": []}))
        mut("a chain with a wrong position", chain_proof, i,
            lambda s: [x.update(path=[5]) for x in s["chain"] if x.get("rule") == "sup"][:1])
    for name, p, want in cases:
        got = check(d, p)
        if not got.startswith(want):
            bad.append(f"{name}: {got}")
    for b in bad:
        print("FAIL", b)
    print(f"all {len(cases)} pass" if not bad else f"{len(bad)} failed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
