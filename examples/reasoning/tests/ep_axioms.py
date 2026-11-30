"""shape checks for the equality axioms that --ep adds: run with python3 tests/ep_axioms.py"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from check_hyp import ep_axiom  # noqa: E402

X, Y, Z = ("?", 0), ("?", 1), ("?", 2)
CASES = [
    ("reflexivity", ("=", X, X), [], True),
    ("not reflexivity", ("=", X, Y), [], False),
    ("symmetry", ("=", Y, X), [("=", X, Y)], True),
    ("degenerate symmetry", ("=", X, X), [("=", X, X)], False),
    ("transitivity", ("=", X, Z), [("=", X, Y), ("=", Y, Z)], True),
    ("broken transitivity", ("=", X, Z), [("=", X, Y), ("=", Z, Y)], False),
    ("function congruence", ("=", ("f", X, Y), ("f", Z, Y)), [("=", X, Z)], True),
    ("congruence the wrong way", ("=", ("f", Z, Y), ("f", X, Y)), [("=", X, Z)], False),
    ("repeated variable", ("=", ("f", X, X), ("f", Z, X)), [("=", X, Z)], False),
    ("two arguments differ", ("=", ("f", X, Y), ("f", Z, X)), [("=", X, Z)], False),
    ("predicate congruence", ("p", Z, Y), [("p", X, Y), ("=", X, Z)], True),
    ("predicate congruence the wrong way", ("p", X, Y), [("p", Z, Y), ("=", X, Z)], False),
    ("a fact", ("p", ("a",)), [], False),
    ("constants", ("=", ("a",), ("b",)), [("=", X, Y)], False),
    ("a non-variable argument", ("=", ("f", ("a",)), ("f", Y)), [("=", ("a",), Y)], False),
    ("an equation without sides", ("=",), [], False),
    ("an equation with one side", ("=", X), [], False),
    ("a body equation without sides", ("=", X, X), [("=",)], False),
    ("a body equation with one side", ("p", X), [("p", X), ("=", X)], False),
]
bad = [name for name, h, b, want in CASES if (ep_axiom((h, b)) is None) != want]
print("FAILED: " + ", ".join(bad) if bad else f"all {len(CASES)} pass")
sys.exit(1 if bad else 0)
