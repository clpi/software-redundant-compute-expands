#!/usr/bin/env python3
"""check_gen.py, the general-clause checker: each rule accepts its correct steps and rejects tampered
ones (wrong conclusion, wrong sign, wrong literal number, negative number, missing parent, a chain
holding an input, a weakening that does not follow, a last clause that is not empty).

usage: gen_rule.py        prints one line per case and "N passed" at the end; exit 1 on any failure
"""
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REASON = os.path.dirname(HERE)
sys.path.insert(0, REASON)
from check_gen import check_gen, read_problem_gen  # noqa: E402

PROBLEM = """
cnf(c1, axiom, p(X) | q(X)).
cnf(c2, axiom, ~p(a)).
cnf(c3, axiom, r(X) | r(Y)).
cnf(c4, axiom, X != f(Y) | s(X)).
cnf(c5, axiom, f(a) = b).
cnf(c6, axiom, t(f(a), f(a))).
cnf(c7, axiom, a = b | a = c).
cnf(c8, axiom, ~q(a)).
cnf(c9, axiom, X != f(X) | u(X)).
cnf(ac1, axiom, g(X, Y) = g(Y, X)).
cnf(ac2, axiom, g(g(X, Y), Z) = g(X, g(Y, Z))).
cnf(ac3, axiom, g(a, g(b, X)) != g(X, g(b, a)) | v(X)).
cnf(ac4, axiom, g(a, b) != g(b, b) | v(a)).
"""


def V(n):
    return f"?{n}"


def C(*a):
    return list(a)


A, B, Cc = ["a"], ["b"], ["c"]


def lit(sign, atom):
    return [sign, atom]


def step(sid, lits, **kw):
    d = {"id": sid, "lits": lits}
    d.update(kw)
    return d


INPUTS = {
    "c1": [lit(True, ["p", V(0)]), lit(True, ["q", V(0)])],
    "c2": [lit(False, ["p", A])],
    "c3": [lit(True, ["r", V(0)]), lit(True, ["r", V(1)])],
    "c4": [lit(False, ["=", V(0), ["f", V(1)]]), lit(True, ["s", V(0)])],
    "c5": [lit(True, ["=", ["f", A], B])],
    "c6": [lit(True, ["t", ["f", A], ["f", A]])],
    "c7": [lit(True, ["=", A, B]), lit(True, ["=", A, Cc])],
    "c8": [lit(False, ["q", A])],
    "c9": [lit(False, ["=", V(0), ["f", V(0)]]), lit(True, ["u", V(0)])],
    "ac1": [lit(True, ["=", ["g", V(0), V(1)], ["g", V(1), V(0)]])],
    "ac2": [lit(True, ["=", ["g", ["g", V(0), V(1)], V(2)], ["g", V(0), ["g", V(1), V(2)]]])],
    "ac3": [lit(False, ["=", ["g", A, ["g", B, V(0)]], ["g", V(0), ["g", B, A]]]), lit(True, ["v", V(0)])],
    "ac4": [lit(False, ["=", ["g", A, B], ["g", B, B]]), lit(True, ["v", A])],
}


def acres(src, frm):
    return [inp("ac1"), inp("ac2"), inp(src), step("s", [lit(True, ["v", V(0) if src == "ac3" else A])], rule="acres", **{"from": frm})]


def inp(name):
    return step(name, INPUTS[name], input=name)


CASES = [
    ("acres", acres("ac3", ["ac3", 0, "ac1", "ac2"]), True),
    ("acres without associativity", acres("ac3", ["ac3", 0, "ac1"]), False),
    ("acres citing a non-AC clause", acres("ac3", ["ac3", 0, "ac1", "ac2", "ac3"]), False),
    ("acres sides not AC-equal", acres("ac4", ["ac4", 0, "ac1", "ac2"]), False),
    ("acres on a positive literal", acres("ac3", ["ac3", 1, "ac1", "ac2"]), False),
    # (name, steps, should check (the whole list, last clause need not be empty unless final=True))
    ("res", [inp("c1"), inp("c2"), step("r", [lit(True, ["q", A])], rule="res", **{"from": ["c1", 0, "c2", 0]})], True),
    ("res wrong conclusion", [inp("c1"), inp("c2"), step("r", [lit(True, ["q", B])], rule="res", **{"from": ["c1", 0, "c2", 0]})], False),
    ("res same sign", [inp("c1"), inp("c1"), step("r", [lit(True, ["q", V(0)])], rule="res", **{"from": ["c1", 0, "c1", 0]})], False),
    ("res negative literal number", [inp("c1"), inp("c2"), step("r", [lit(True, ["p", A]), lit(True, ["q", A])], rule="res", **{"from": ["c1", -2, "c2", 0]})], False),
    ("res missing parent", [inp("c1"), step("r", [lit(True, ["q", A])], rule="res", **{"from": ["c1", 0, "c2", 0]})], False),
    ("fact", [inp("c3"), step("f", [lit(True, ["r", V(0)])], rule="fact", **{"from": ["c3", 0, 1]})], True),
    ("fact one literal twice", [inp("c3"), step("f", [lit(True, ["r", V(0)])], rule="fact", **{"from": ["c3", 0, 0]})], False),
    ("fact of different predicates", [inp("c1"), step("f", [lit(True, ["p", V(0)])], rule="fact", **{"from": ["c1", 0, 1]})], False),
    ("eqres", [inp("c4"), step("e", [lit(True, ["s", ["f", V(0)]])], rule="eqres", **{"from": ["c4", 0]})], True),
    ("eqres occurs check", [inp("c9"), step("e", [lit(True, ["u", V(0)])], rule="eqres", **{"from": ["c9", 0]})], False),
    ("eqres on a positive literal", [inp("c4"), step("e", [lit(False, ["=", V(0), ["f", V(1)]])], rule="eqres", **{"from": ["c4", 1]})], False),
    ("sup", [inp("c5"), inp("c6"), step("s", [lit(True, ["t", B, ["f", A]])], rule="sup", path=[0], **{"from": ["c5", 0, 0, "c6", 0]})], True),
    ("sup wrong side", [inp("c5"), inp("c6"), step("s", [lit(True, ["t", B, ["f", A]])], rule="sup", path=[0], **{"from": ["c5", 0, 1, "c6", 0]})], False),
    ("sup bad position", [inp("c5"), inp("c6"), step("s", [lit(True, ["t", B, ["f", A]])], rule="sup", path=[5], **{"from": ["c5", 0, 0, "c6", 0]})], False),
    ("sup negative position", [inp("c5"), inp("c6"), step("s", [lit(True, ["t", ["f", A], B])], rule="sup", path=[-1], **{"from": ["c5", 0, 0, "c6", 0]})], False),
    ("sup simultaneous", [inp("c5"), inp("c6"), step("s", [lit(True, ["t", B, B])], rule="sup", path=[0], sim=True, **{"from": ["c5", 0, 0, "c6", 0]})], True),
    ("sup simultaneous claimed without sim", [inp("c5"), inp("c6"), step("s", [lit(True, ["t", B, B])], rule="sup", path=[0], **{"from": ["c5", 0, 0, "c6", 0]})], False),
    ("eqfact", [inp("c7"), step("q", [lit(False, ["=", B, Cc]), lit(True, ["=", A, Cc])], rule="eqfact", **{"from": ["c7", 0, 1, 0, 0]})], True),
    ("eqfact wrong conclusion", [inp("c7"), step("q", [lit(True, ["=", A, Cc])], rule="eqfact", **{"from": ["c7", 0, 1, 0, 0]})], False),
    ("subs", [inp("c2"), step("w", [lit(False, ["p", A]), lit(True, ["q", B])], rule="subs", **{"from": ["c2"]})], True),
    ("subs not implied", [inp("c1"), step("w", [lit(True, ["p", A])], rule="subs", **{"from": ["c1"]})], False),
    ("split part that is not its definition", [inp("c1"),
        step("d1", [lit(True, ["p", V(0)])], rule="define", name="sp1"),
        step("d2", [lit(True, ["q", V(0)])], rule="define", name="sp2"),
        step("k1", [lit(False, ["sp1"]), lit(True, ["p", V(0)])], rule="comp", name="sp1"),
        step("k2", [lit(True, ["sp1"]), lit(True, ["sp2"])], rule="splitdef", parts=[[0, 1]], repl=[[True, "sp1"]], **{"from": ["c1"]})], False),
    ("split into parts sharing no variable", [inp("c3"),
        step("d1", [lit(True, ["r", V(0)])], rule="define", name="sp1"),
        step("k2", [lit(True, ["sp1"]), lit(True, ["sp1"])], rule="splitdef", parts=[[0], [1]], repl=[[True, "sp1"], [True, "sp1"]], **{"from": ["c3"]})], True),
    ("split of parts sharing a variable", [inp("c1"),
        step("d1", [lit(True, ["p", V(0)])], rule="define", name="sp1"),
        step("d2", [lit(True, ["q", V(0)])], rule="define", name="sp2"),
        step("k2", [lit(True, ["sp1"]), lit(True, ["sp2"])], rule="splitdef", parts=[[0], [1]], repl=[[True, "sp1"], [True, "sp2"]], **{"from": ["c1"]})], False),
    ("split to a name of another clause", [inp("c3"),
        step("d1", [lit(True, ["q", V(0)])], rule="define", name="sp1"),
        step("k2", [lit(True, ["sp1"])], rule="splitdef", parts=[[0], [1]], repl=[[True, "sp1"], [True, "sp1"]], **{"from": ["c3"]})], False),
    ("negated name for a ground unit", [inp("c8"),
        step("d1", [lit(True, ["q", A])], rule="define", name="sp1"),
        step("k1", [lit(False, ["sp1"])], rule="splitdef", parts=[[0]], repl=[[False, "sp1"]], **{"from": ["c8"]}),
        step("k2", [lit(True, ["sp1"]), lit(False, ["q", A])], rule="comp", name="sp1")], True),
    ("negated name for a non-ground definition", [inp("c1"),
        step("d1", [lit(False, ["p", V(0)])], rule="define", name="sp1"),
        step("k1", [lit(False, ["sp1"]), lit(True, ["q", V(0)])], rule="splitdef", parts=[[0], [1]], repl=[[False, "sp1"], None], **{"from": ["c1"]})], False),
    ("component the wrong way round", [
        step("d1", [lit(True, ["p", V(0)])], rule="define", name="sp1"),
        step("k1", [lit(True, ["sp1"]), lit(False, ["p", V(0)])], rule="comp", name="sp1")], False),
    ("definition reusing a problem symbol", [
        step("d1", [lit(True, ["q", V(0)])], rule="define", name="p")], False),
    ("self-referential definition (P := ~P)", [
        step("d1", [lit(False, ["sp1"])], rule="define", name="sp1"),
        step("k1", [lit(False, ["sp1"])], rule="comp", name="sp1"),
        step("k2", [lit(True, ["sp1"])], rule="comp", name="sp1"),
        step("e", [], rule="res", **{"from": ["k1", 0, "k2", 0]})], False),
    ("definition twice", [
        step("d1", [lit(True, ["q", V(0)])], rule="define", name="sp1"),
        step("d2", [lit(True, ["p", V(0)])], rule="define", name="sp1")], False),
    ("function definition folding a goal term", [inp("c6"),
        step("d", [lit(True, ["=", ["sf1"], ["f", A]])], rule="fundef", name="sf1"),
        step("s", [lit(True, ["t", ["sf1"], ["f", A]])], rule="sup", path=[0], **{"from": ["d", 0, 1, "c6", 0]})], True),
    ("function definition over its variables", [
        step("d", [lit(True, ["=", ["g1", V(0), V(1)], ["f", V(1)]])], rule="fundef", name="g1")], True),
    ("function definition reusing a problem symbol", [
        step("d", [lit(True, ["=", ["b"], ["f", A]])], rule="fundef", name="b")], False),
    ("function definition with a variable it does not bind", [
        step("d", [lit(True, ["=", ["g1"], ["f", V(0)]])], rule="fundef", name="g1")], False),
    ("function definition through itself", [
        step("d", [lit(True, ["=", ["g1"], ["f", ["g1"]]])], rule="fundef", name="g1")], False),
    ("function definition with a repeated variable", [
        step("d", [lit(True, ["=", ["g1", V(0), V(0)], ["f", V(0)]])], rule="fundef", name="g1")], False),
    ("function definition given twice", [
        step("d", [lit(True, ["=", ["g1"], ["f", A]])], rule="fundef", name="g1"),
        step("e", [lit(True, ["=", ["g1"], B])], rule="fundef", name="g1")], False),
    ("function definition inside a lemma", [step("L", [lit(True, ["=", ["g1"], ["f", A]])], rule="lemma", proof=[
        step("d", [lit(True, ["=", ["g1"], ["f", A]])], rule="fundef", name="g1")])], False),
    ("lemma with its proof", [step("L", [lit(True, ["q", A])], rule="lemma", proof=[inp("c1"), inp("c2"),
        step("r", [lit(True, ["q", A])], rule="res", **{"from": ["c1", 0, "c2", 0]})]), inp("c8"),
        step("e", [], rule="res", **{"from": ["L", 0, "c8", 0]})], True),
    ("lemma whose proof proves another clause", [step("L", [lit(True, ["q", B])], rule="lemma", proof=[inp("c1"), inp("c2"),
        step("r", [lit(True, ["q", A])], rule="res", **{"from": ["c1", 0, "c2", 0]})])], False),
    ("lemma with no proof", [step("L", [lit(True, ["q", A])], rule="lemma", proof=[])], False),
    ("lemma inside a lemma", [step("L2", [lit(True, ["q", A])], rule="lemma", proof=[step("L", [lit(True, ["q", A])], rule="lemma", proof=[inp("c1"), inp("c2"),
        step("r", [lit(True, ["q", A])], rule="res", **{"from": ["c1", 0, "c2", 0]})])])], True),
    ("lemma proof citing an outside clause", [inp("c2"), step("L", [lit(True, ["q", A])], rule="lemma", proof=[
        step("r", [lit(True, ["q", A])], rule="res", **{"from": ["c1", 0, "c2", 0]})])], False),
    ("lemma proof using a clause not in the problem", [step("L", [lit(True, ["q", A])], rule="lemma", proof=[
        step("c1", [lit(True, ["q", A])], input="zz")])], False),
    ("input not a variant", [step("c1", [lit(True, ["p", A])], input="c1")], False),
    ("chain", [inp("c1"), inp("c2"), inp("c8"),
               step("k", [], rule="chain", **{"from": ["c1", "c2", "c8"], "chain": [
                   step("k1", [lit(True, ["q", A])], rule="res", **{"from": ["c1", 0, "c2", 0]}),
                   step("k2", [], rule="res", **{"from": ["k1", 0, "c8", 0]})]})], True),
    ("chain citing a clause it does not name", [inp("c1"), inp("c2"), inp("c8"),
               step("k", [], rule="chain", **{"from": ["c1", "c2"], "chain": [
                   step("k1", [lit(True, ["q", A])], rule="res", **{"from": ["c1", 0, "c2", 0]}),
                   step("k2", [], rule="res", **{"from": ["k1", 0, "c8", 0]})]})], False),
    ("chain holding an input", [inp("c1"), inp("c2"),
               step("k", [lit(True, ["q", A])], rule="chain", **{"from": ["c1", "c2"], "chain": [
                   inp("c8"), step("k1", [lit(True, ["q", A])], rule="res", **{"from": ["c1", 0, "c2", 0]})]})], False),
    ("chain ending elsewhere", [inp("c1"), inp("c2"),
               step("k", [], rule="chain", **{"from": ["c1", "c2"], "chain": [
                   step("k1", [lit(True, ["q", A])], rule="res", **{"from": ["c1", 0, "c2", 0]})]})], False),
]


def run_cli(prob, steps):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(steps, f)
    try:
        r = subprocess.run([sys.executable, os.path.join(REASON, "check_gen.py"), prob, f.name, "--root", os.path.dirname(prob)],
                           capture_output=True, text=True, timeout=60)
        return r.returncode == 0 and r.stdout.strip().endswith("CHECKED")
    finally:
        os.unlink(f.name)


def main():
    with tempfile.TemporaryDirectory() as d:
        prob = os.path.join(d, "gen.p")
        open(prob, "w").write(PROBLEM)
        cls = read_problem_gen(prob, d)
        bad = 0
        for name, steps, want in CASES:
            err, _ = check_gen(cls, steps)
            got = err is None
            ok = got == want
            bad += not ok
            print(("ok  " if ok else "FAIL"), name, "" if err is None else f"({err})")
        # the command line also wants an empty last clause
        full = CASES[[c[0] for c in CASES].index("chain")][1]
        for name, steps, want in [("cli refutation", full, True), ("cli last clause not empty", full[:2], False)]:
            got = run_cli(prob, steps)
            ok = got == want
            bad += not ok
            print(("ok  " if ok else "FAIL"), name)
        n = len(CASES) + 2
        print(f"{n - bad} passed, {bad} failed")
        return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
