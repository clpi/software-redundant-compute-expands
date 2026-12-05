"""checks for the "ext" step (a clause that follows from its parents by a carried, checked refutation)
and for replay.py, which builds such steps: run with python3 tests/ext_rule.py
needs the native prover built at native/hyper (or HYPER=path)"""
import copy
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, "union"))
import replay  # noqa: E402

HYPER = os.environ.get("HYPER", os.path.join(HERE, "native", "hyper"))
PROBLEM = """cnf(a1,axiom, f(X) = g(X)).
cnf(a2,axiom, g(a) = b).
cnf(goal,negated_conjecture, f(a) != b).
"""
# a refutation in E's format: symmetry of a1 (a step with a variable), then f(a) = b, then the empty clause
E_OUT = """# SZS status Unsatisfiable
# SZS output start CNFRefutation
     0 :  : equal(f(X1), g(X1)) : initial("t.p", a1)
     1 :  : equal(g(a), b) : initial("t.p", a2)
     2 : neg : ~equal(f(a), b) : initial("t.p", goal)
     3 :  : [++equal(g(X1), f(X1))] : 0
     4 :  : [++equal(f(a), b)] : rw(0, 1)
     5 : neg : [] : cn(rw(2, 4)) : 'proof'
# SZS output end CNFRefutation
"""


def check(d, proof, prob="t.p"):
    pf = os.path.join(d, "p.json")
    json.dump(proof, open(pf, "w"))
    r = subprocess.run([sys.executable, os.path.join(HERE, "check_hyp.py"), os.path.join(d, prob), pf, "--root", d],
                       capture_output=True, text=True)
    return r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr.strip()[-200:]


def main():
    if not os.path.exists(HYPER):
        print(f"skipped: no native prover at {HYPER}")
        return 0
    d = tempfile.mkdtemp()
    open(os.path.join(d, "t.p"), "w").write(PROBLEM)
    replay.DIRECT_BUDGET = 0   # these cases are about the ext rule: no direct steps (tests/chain_rule.py has those)
    proof = replay.replay(os.path.join(d, "t.p"), d, E_OUT, HYPER, 5)
    ext = [i for i, s in enumerate(proof) if s.get("rule") == "ext"]
    sym = next(i for i in ext if proof[i]["sk"])
    cases = [("the replayed proof", proof, "CHECKED")]

    def mut(name, i, f):
        p = copy.deepcopy(proof)
        f(p[i])
        cases.append((name, p, "REJECTED"))
    mut("a wrong conclusion", ext[-2], lambda s: s.update(head=["=", ["f", ["a"]], ["c"]]))
    mut("a constant that is not fresh", sym, lambda s: s["sk"].update({k: "a" for k in s["sk"]}))
    mut("two variables sharing one constant", sym, lambda s: s.update(head=["=", ["g", "?0"], ["f", "?1"]], sk={"0": "$sk0", "1": "$sk0"}))
    mut("a parent left out", ext[-1], lambda s: s.update(**{"from": s["from"][:1]}))
    mut("a parent that comes later", ext[0], lambda s: s.update(**{"from": [proof[-1]["id"]]}))
    mut("a lemma in the refutation", ext[-1], lambda s: s["sub"][0].update(input="$lem_0"))
    mut("an empty refutation", ext[-1], lambda s: s.update(sub=[]))
    mut("a malformed step", ext[-1], lambda s: s.update(head=["="]))
    # a case split: s says p(a) fails or q fails everywhere; each case meets a fact
    open(os.path.join(d, "s.p"), "w").write("cnf(s,axiom, ~p(a) | ~q(X)).\ncnf(f1,axiom, p(a)).\ncnf(f2,axiom, q(b)).\n")
    inp = lambda i, name, h, b: {"id": i, "head": h, "body": b, "input": name}
    case1 = [inp("d", "xd", None, [["p", ["a"]]]), inp("p", "xp1", ["p", ["a"]], []), {"id": "e", "head": None, "body": [], "from": ["p", "d", 0]}]
    case2 = [inp("d", "xd", None, [["q", "?0"]]), inp("q", "xp2", ["q", ["b"]], []), {"id": "e", "head": None, "body": [], "from": ["q", "d", 0]}]
    split = [inp(0, "s", None, [["p", ["a"]], ["q", "?0"]]), inp(1, "f1", ["p", ["a"]], []), inp(2, "f2", ["q", ["b"]], []),
             {"id": 3, "head": None, "body": [], "rule": "split", "from": [0, 1, 2], "split": 0, "parts": [[0], [1]], "subs": [case1, case2]}]
    scases = [("a case split", split, "CHECKED")]

    def smut(name, f):
        p = copy.deepcopy(split)
        f(p[3])
        scases.append((name, p, "REJECTED"))
    smut("the cases swapped", lambda s: s.update(subs=[case2, case1]))
    smut("one part only", lambda s: s.update(parts=[[0, 1]], subs=[case1]))
    smut("a literal left out", lambda s: s.update(parts=[[0], []]))
    smut("a literal twice", lambda s: s.update(parts=[[0], [0, 1]]))
    smut("a case that does not close", lambda s: s.update(subs=[case1, case2[:2]]))
    smut("a case citing a clause not passed in", lambda s: s.update(**{"from": [0, 1]}))
    smut("a case split that concludes something", lambda s: s.update(body=[["p", ["a"]]]))
    # a constant chosen for a variable that the clause itself already uses: p($sk0) <- p(X) and
    # p(X) <- p($sk0) would refute the satisfiable p(a), ~p(b)
    open(os.path.join(d, "u.p"), "w").write("cnf(pa,axiom, p(a)).\ncnf(npb,axiom, ~p(b)).\n")
    def bogus(i, h, b):
        return {"id": i, "head": h, "body": b, "rule": "ext", "from": [], "sk": {"0": "$sk0"},
                "sub": [inp("f", "xnb0", ["p", ["$sk0"]], []), inp("g", "xnh", None, [["p", ["$sk0"]]]),
                        {"id": "e", "head": None, "body": [], "from": ["f", "g", 0]}]}
    sat = [bogus(0, ["p", ["$sk0"]], [["p", "?0"]]), bogus(1, ["p", "?0"], [["p", ["$sk0"]]]),
           inp(2, "pa", ["p", ["a"]], []), {"id": 3, "head": ["p", ["$sk0"]], "body": [], "from": [2, 0, 0]},
           {"id": 4, "head": ["p", "?0"], "body": [], "from": [3, 1, 0]}, inp(5, "npb", None, [["p", ["b"]]]),
           {"id": 6, "head": None, "body": [], "from": [4, 5, 0]}]
    bad_u = check(d, sat, "u.p")
    # parts sharing a variable: the problem clause itself has them, so only the split check can object
    open(os.path.join(d, "v.p"), "w").write("cnf(s,axiom, ~p(X) | ~q(X)).\ncnf(f1,axiom, p(a)).\ncnf(f2,axiom, q(a)).\n")
    vc1 = [inp("d", "xd", None, [["p", "?0"]]), inp("p", "xp1", ["p", ["a"]], []), {"id": "e", "head": None, "body": [], "from": ["p", "d", 0]}]
    vc2 = [inp("d", "xd", None, [["q", "?0"]]), inp("q", "xp2", ["q", ["a"]], []), {"id": "e", "head": None, "body": [], "from": ["q", "d", 0]}]
    vsplit = [inp(0, "s", None, [["p", "?0"], ["q", "?0"]]), inp(1, "f1", ["p", ["a"]], []), inp(2, "f2", ["q", ["a"]], []),
              {"id": 3, "head": None, "body": [], "rule": "split", "from": [0, 1, 2], "split": 0, "parts": [[0], [1]], "subs": [vc1, vc2]}]
    bad_v = check(d, vsplit, "v.p")
    bad = []
    for name, p, want in scases:
        got = check(d, p, "s.p")
        if not got.startswith(want):
            bad.append(f"{name}: {got}")
    cases_n = len(scases) + 2
    if "share a variable" not in bad_v:
        bad.append(f"parts sharing a variable: {bad_v}")
    if not bad_u.startswith("REJECTED"):
        bad.append(f"a constant the clause already uses: {bad_u}")
    for name, p, want in cases:
        got = check(d, p)
        if not got.startswith(want):
            bad.append(f"{name}: {got}")
    print("FAILED: " + "; ".join(bad) if bad else f"all {len(cases) + cases_n} pass")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
