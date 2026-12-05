#!/usr/bin/env python3
"""TPTP CNF Horn clauses with function symbols and equality to SMT-LIB 2 over one uninterpreted sort,
for Z3 and cvc5.

Same contract as the TPTP file: no unique-names assumption, every clause universally closed, = is
the built-in equality of the sort. Clauses keep their TPTP names (:named) so an unsat core or a
proof can point back at them."""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from check_hyp import read_problem  # noqa: E402


def q(s):
    """every TPTP symbol gets a t_ prefix, so none can shadow an SMT-LIB symbol such as not or or"""
    return "|t_" + s.replace("|", "_").replace("\\", "_") + "|"


def collect(t, funs):
    if t[0] == "?":
        return
    prev = funs.get(t[0])
    if prev is not None and prev != len(t) - 1:
        raise SystemExit(f"symbol {t[0]} used with two arities")
    funs[t[0]] = len(t) - 1
    for a in t[1:]:
        collect(a, funs)


def term(t):
    if t[0] == "?":
        return f"|V{t[1]}|"
    if len(t) == 1:
        return q(t[0])
    return "(" + q(t[0]) + " " + " ".join(term(a) for a in t[1:]) + ")"


def atom(a):
    if a[0] == "=":
        return f"(= {term(a[1])} {term(a[2])})"
    return term(a)


def vars_of(t, acc):
    if t[0] == "?":
        acc.add(t[1])
    else:
        for a in t[1:]:
            vars_of(a, acc)
    return acc


def convert(path, root, named=True):
    cls = read_problem(path, root)
    funs, preds = {}, {}
    for h, b in cls.values():
        for a in ([h] if h is not None else []) + b:
            if a[0] == "=":
                collect(a[1], funs)
                collect(a[2], funs)
            else:
                if preds.get(a[0], len(a) - 1) != len(a) - 1:
                    raise SystemExit(f"predicate {a[0]} used with two arities")
                preds[a[0]] = len(a) - 1
                for x in a[1:]:
                    collect(x, funs)
    clash = set(funs) & set(preds)
    if clash:
        raise SystemExit(f"symbols used as both function and predicate: {sorted(clash)}")
    out = ["(set-logic UF)", "(declare-sort U 0)"]
    for f, n in sorted(funs.items()):
        out.append(f"(declare-fun {q(f)} ({' '.join(['U'] * n)}) U)")
    for p, n in sorted(preds.items()):
        out.append(f"(declare-fun {q(p)} ({' '.join(['U'] * n)}) Bool)")
    for name, (h, b) in cls.items():
        vs = set()
        for a in ([h] if h is not None else []) + b:
            vars_of(a, vs)
        lits = [f"(not {atom(a)})" for a in b] + ([atom(h)] if h is not None else [])
        body = "false" if not lits else lits[0] if len(lits) == 1 else "(or " + " ".join(lits) + ")"
        if vs:
            body = "(forall (" + " ".join(f"(|V{v}| U)" for v in sorted(vs)) + ") " + body + ")"
        out.append(f"(assert (! {body} :named {q('c_' + name)}))" if named else f"(assert {body})")
    out.append("(check-sat)")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    sys.stdout.write(convert(sys.argv[1], sys.argv[2], "--plain" not in sys.argv))
