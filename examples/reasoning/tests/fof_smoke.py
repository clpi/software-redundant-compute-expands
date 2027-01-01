#!/usr/bin/env python3
"""fof/fof2cnf.py and fof/check_fof.py: first-order problems to clauses, checked end to end.

Small first-order problems are converted, the conversion is checked, sup proves the clause set and
check_gen.py checks the proof; the simplifications after clause form are used and every step is replayed by
the checker. Then the checker must reject conversions broken on purpose: a clause that
does not follow, a Skolem function missing an argument or used for two existentials, a name that is not
fresh, a conjecture left unnegated, and two conjectures negated one by one instead of together.

usage: fof_smoke.py      one line per case and "N passed" at the end; exit 1 on any failure
"""
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REASON = os.path.dirname(HERE)
FOF = os.path.join(REASON, "fof")

PROBLEMS = {
    # needs a Skolem function of one argument: everyone has a parent, parents are older, ...
    "skolem": """
fof(a1, axiom, ! [X] : ? [Y] : parent(Y, X)).
fof(a2, axiom, ! [X, Y] : (parent(X, Y) => older(X, Y))).
fof(goal, conjecture, ! [X] : ? [Y] : older(Y, X)).
""",
    # equivalences both ways, an exclusive or, and equality
    "iff_xor_eq": """
fof(a1, axiom, ! [X] : (p(X) <=> (q(X) | r(X)))).
fof(a2, axiom, ! [X] : (q(X) <~> s(X))).
fof(a3, axiom, ~ s(a) & ~ r(a)).
fof(a4, axiom, b = a).
fof(goal, conjecture, p(b)).
""",
    # a disjunction of conjunctions large enough that subformulas get names
    "names": """
fof(a1, axiom, ! [X] : ((p1(X) & p2(X) & p3(X) & p4(X)) | (q1(X) & q2(X) & q3(X) & q4(X))
                       | (r1(X) & r2(X) & r3(X) & r4(X)) | (s1(X) & s2(X) & s3(X) & s4(X)))).
fof(a2, axiom, ! [X] : (~ p1(X) & ~ q2(X) & ~ r3(X))).
fof(goal, conjecture, ? [X] : s4(X)).
""",
    # the simplifications after clause form: an unused definition left out, equality resolution on X != c,
    # two constants made equal by b = c, unit resolution with the unit that gives, and a pure predicate w
    "simplify": """
fof(d1, axiom, ! [X] : (unused(X) <=> (q(X) & r(X)))).
fof(a1, axiom, ! [X, Y] : ((X = c & p(Y)) => s(X, Y))).
fof(a2, axiom, b = c).
fof(a3, axiom, p(b)).
fof(a4, axiom, ~ p(b) | k).
fof(a6, axiom, k => t(c)).
fof(a7, axiom, ! [X] : (t(X) => s(X, X))).
fof(a5, axiom, ! [X] : (s(X, X) => w(X))).
fof(goal, conjecture, s(c, b)).
""",
    # equality resolution that makes two literals one: X != a | p(X) | p(a) becomes the unit p(a)
    "merged_literals": """
fof(a1, axiom, ! [X] : (X != a | p(X) | p(a))).
fof(goal, conjecture, p(a)).
""",
    # chained X != f(Y, Y): substituting them all would double the term at every link; simplification stops
    "chained_equalities": """
fof(a1, axiom, ! [X0,X1,X2,X3,X4,X5,X6,X7,X8,X9,X10,X11,X12,X13,X14,X15,X16,X17,X18,X19] : (
   X0 != f(X1,X1) | X1 != f(X2,X2) | X2 != f(X3,X3) | X3 != f(X4,X4) | X4 != f(X5,X5) | X5 != f(X6,X6)
 | X6 != f(X7,X7) | X7 != f(X8,X8) | X8 != f(X9,X9) | X9 != f(X10,X10) | X10 != f(X11,X11) | X11 != f(X12,X12)
 | X12 != f(X13,X13) | X13 != f(X14,X14) | X14 != f(X15,X15) | X15 != f(X16,X16) | X16 != f(X17,X17)
 | X17 != f(X18,X18) | X18 != f(X19,X19) | q(X0))).
fof(goal, conjecture, ? [X] : q(X)).
""",
    # two conjectures: their conjunction is what gets negated
    "two_conjectures": """
fof(a1, axiom, p & q).
fof(g1, conjecture, p).
fof(g2, conjecture, q).
""",
}


def run(*args, timeout=120):
    return subprocess.run([sys.executable, *args], capture_output=True, text=True, timeout=timeout)


def main():
    tmp = tempfile.mkdtemp()
    exe = os.path.join(tmp, "sup")
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(REASON, "native", "sup.c"), "-lm"], check=True)
    ok = fail = 0

    def report(name, good, note=""):
        nonlocal ok, fail
        ok += good
        fail += not good
        print(f"{'ok  ' if good else 'FAIL'} {name} {note}")

    def convert(name, text):
        p = os.path.join(tmp, name + ".p")
        open(p, "w").write(text)
        out, cert = p + ".cnf.p", p + ".cert.json"
        r = run(os.path.join(FOF, "fof2cnf.py"), p, "--root", tmp, out, cert)
        assert r.returncode == 0, r.stderr
        return p, out, cert

    def checks(p, out, cert):
        r = run(os.path.join(FOF, "check_fof.py"), p, out, cert, "--root", tmp)
        return r.returncode == 0, r.stdout.strip()

    for name, text in PROBLEMS.items():
        p, out, cert = convert(name, text)
        good, note = checks(p, out, cert)
        report(name + "_conversion", good, note)
        pf = out + ".json"
        res = subprocess.run([exe, out, "--root", tmp, "--limit", "20", "--proof-json", pf],
                             capture_output=True, text=True, timeout=60).stdout
        if "Unsatisfiable" not in res:
            report(name + "_proof", False, res.strip()[:80])
            continue
        c = run(os.path.join(REASON, "check_gen.py"), out, pf, "--root", tmp)
        report(name + "_proof", c.returncode == 0 and "CHECKED" in c.stdout, c.stdout.strip()[-60:])
    # axiom selection: the irrelevant axiom is left out and the smaller clause set still checks
    sel = os.path.join(tmp, "select.p")
    open(sel, "w").write(PROBLEMS["skolem"] + "fof(noise, axiom, ! [X] : (q(X) => r(X))).\n")
    r = run(os.path.join(FOF, "fof2cnf.py"), sel, "--root", tmp, "--sine", "1.2:1000", sel + ".cnf.p", sel + ".json")
    kept = {s["name"] for s in json.load(open(sel + ".json"))["sources"]}
    good, note = checks(sel, sel + ".cnf.p", sel + ".json")
    report("sine_selection", r.returncode == 0 and "noise" not in kept and "a1" in kept and good, note)
    # a selective include covers the formulas of files that file includes: only b2 may come in here
    open(os.path.join(tmp, "inner.ax"), "w").write("fof(b1, axiom, ~ p).\nfof(b2, axiom, q).\n")
    open(os.path.join(tmp, "outer.ax"), "w").write("include('inner.ax').\n")
    inc = os.path.join(tmp, "inc.p")
    open(inc, "w").write("include('outer.ax', [b2]).\nfof(g, conjecture, q).\n")
    r = run(os.path.join(FOF, "fof2cnf.py"), inc, "--root", tmp, inc + ".cnf.p", inc + ".json")
    got = [s["name"] for s in json.load(open(inc + ".json"))["sources"]]
    report("selection_covers_nested_includes", r.returncode == 0 and "b1" not in got and "b2" in got, str(got))
    # includes that loop, or double at every level, are refused at once instead of exhausting memory
    import time
    loop = os.path.join(tmp, "loop.p")
    open(loop, "w").write("include('loop.p').\nfof(g, conjecture, q).\n")
    for i in range(30):
        open(os.path.join(tmp, f"d{i}.ax"), "w").write(f"include('d{i + 1}.ax').\ninclude('d{i + 1}.ax').\n")
    open(os.path.join(tmp, "d30.ax"), "w").write("fof(x, axiom, q).\n")
    dag = os.path.join(tmp, "dag.p")
    open(dag, "w").write("include('d0.ax').\nfof(g, conjecture, q).\n")
    for nm, path in (("include_cycle_refused", loop), ("include_blowup_refused", dag)):
        t0 = time.time()
        r = run(os.path.join(FOF, "fof2cnf.py"), path, "--root", tmp, path + ".cnf.p", path + ".json", timeout=60)
        el = time.time() - t0
        why = r.stderr.strip().splitlines()[-1] if r.stderr.strip() else ""
        want = "include cycle" if nm == "include_cycle_refused" else "included files"
        report(nm, r.returncode != 0 and el < 10 and want in why, f"{el:.2f} s {why[-60:]}")
    # the reader refuses a formula it would have to cut short, and an include outside the root
    inner = os.path.join(tmp, "root")
    os.makedirs(inner, exist_ok=True)
    open(os.path.join(tmp, "outside.ax"), "w").write("fof(x, axiom, r).\n")   # exists, but outside the root
    for nm, text, want in (("cut_short_formula_refused", "fof(a, axiom, p & q | r).\nfof(g, conjecture, r).\n", "does not end"),
                           ("include_outside_root_refused", "include('../outside.ax').\nfof(g, conjecture, r).\n", "outside the root")):
        path = os.path.join(inner, nm + ".p")
        open(path, "w").write(text)
        r = run(os.path.join(FOF, "fof2cnf.py"), path, "--root", inner, path + ".cnf.p", path + ".json")
        why = r.stderr.strip().splitlines()[-1] if r.stderr.strip() else ""
        report(nm, r.returncode != 0 and want in why, why[-70:])
    # two anonymous variables are two variables
    sys.path.insert(0, FOF)
    import fofparse
    f = fofparse._P(fofparse.tokens("p(_, _, _Anon1, _1)")).formula()
    report("anonymous_variables_fresh", len({v[1] for v in f[2]}) == 4, str(f[2]))
    size = os.path.getsize(os.path.join(tmp, "chained_equalities.p.cnf.p"))
    report("simplification_size_capped", size < 200_000, f"{size} bytes")
    # inputs built to make simplification quadratic or worse: a long chain of constant equalities under large
    # clauses, and a long chain of definitions each used only by the next; both must convert fast and check
    import time
    n = 3000
    chain = "".join(f"fof(e{i}, axiom, c{i} = c{i + 1}).\n" for i in range(n))
    # c{n} occurs most, so it is the representative; c0 is n rewrite steps from it, in 50 clauses of 100 arguments
    anchor = "".join(f"fof(z{j}, axiom, t{j}(c{n})).\n" for j in range(80))
    big = anchor + "".join(f"fof(w{j}, axiom, p{j}(c0,{','.join(f'k{j}_{m}' for m in range(99))})).\n" for j in range(50))
    defs = "".join(f"fof(d{i}, axiom, ! [X] : (r{i}(X) <=> r{i + 1}(X))).\n" for i in range(n))
    for nm, text in (("long_equality_chain", chain + big + "fof(g, conjecture, q(c0) => q(c%d)).\n" % n),
                     ("long_definition_chain", defs + "fof(g, conjecture, s(a) => s(a)).\n"),
                     # one substitution whose result would be huge: X occurs 2,000 times, t has 2,000 nodes
                     ("one_large_substitution", "fof(a1, axiom, ! [X] : (X != " + "f(" * 1999 + "a" + ")" * 1999
                      + " | q(" + ",".join(["X"] * 2000) + "))).\nfof(g, conjecture, q(b) => q(b)).\n"),
                     # one clause with 20,000 independent X != c literals: equality resolution removes one per step
                     ("many_equalities_one_clause", "fof(a1, axiom, ! [" + ",".join(f"X{i}" for i in range(20000))
                      + "] : (" + " | ".join(f"X{i} != c{i}" for i in range(20000)) + " | r)).\nfof(g, conjecture, s => s).\n"),
                     # a ground clause of 20,000 literals, each resolved away by its own ground unit
                     ("many_unit_resolutions", "".join(f"fof(u{i}, axiom, p{i}(a)).\n" for i in range(20000))
                      + "fof(w, axiom, q | " + " | ".join(f"~ p{i}(a)" for i in range(20000)) + ").\nfof(g, conjecture, s => s).\n")):
        t0 = time.time()
        p, out, cert = convert(nm, text)
        good, note = checks(p, out, cert)
        dt = time.time() - t0      # converting and checking together
        report(nm + "_bounded", good and dt < 10, f"{dt:.1f} s, {note[-50:]}")
    names = json.load(open(os.path.join(tmp, "names.p.cert.json")))
    report("names_were_used", len(names["defs"]) > 0, f"{len(names['defs'])} names")
    sc = json.load(open(os.path.join(tmp, "simplify.p.cert.json")))
    stxt = open(os.path.join(tmp, "simplify.p.cnf.p")).read()
    kinds = {st[0] for cl in sc["clauses"] + sc["units"] if len(cl) > 3 for st in cl[4]}
    srcs = {x["name"] for x in sc["sources"]}
    report("simplifications_used", {"eqres", "rw", "ur"} <= kinds and "d1" not in srcs and "w(" not in stxt
           and "unused" not in stxt, f"{sorted(kinds)}; sources {sorted(srcs)}")
    # the checker replays every step itself and refuses steps that are not sound
    import check_fof
    X, c, fc = ("var", "X"), ("fn", "c", []), ("fn", "f", [("var", "X")])
    bad_steps = {
        "equality_resolution_variable_in_term":
            ([(False, ("eq", X, fc)), (True, ("atom", "p", [X]))], [["eqres", "X", "f(X)"]], {}),
        "equality_resolution_missing_literal":
            ([(True, ("atom", "p", [X]))], [["eqres", "X", "c"]], {}),
        "rewrite_by_nonconstant_unit":
            ([(True, ("atom", "p", [c]))], [["rw", "u1", 1]],
             {"u1": (True, check_fof.frz_atom(("eq", ("fn", "f", [c]), c)))}),
        "unit_resolution_removing_nothing":
            ([(True, ("atom", "p", [c]))], [["ur", "u1"]], {"u1": (True, check_fof.frz_atom(("atom", "p", [c])))}),
        "unknown_step": ([(True, ("atom", "p", [c]))], [["drop"]], {}),
    }
    for nm, (ls, steps, units) in bad_steps.items():
        try:
            check_fof.replay(ls, steps, units)
            report("rejects_" + nm, False, "accepted")
        except check_fof.Bad as e:
            report("rejects_" + nm, True, str(e)[:60])

    # ---- broken conversions that the checker must reject ----
    def broken(name, base, edit):
        p, out, cert = convert("bad_" + name, PROBLEMS[base])
        c = json.load(open(cert))
        txt = open(out).read()
        txt, c = edit(txt, c)
        open(out, "w").write(txt)
        json.dump(c, open(cert, "w"))
        good, note = checks(p, out, cert)
        report("rejects_" + name, not good, note[:70])

    def extra_clause(txt, c):   # a clause that does not follow from its source
        c["clauses"].append(["bad", "src", 0])
        return txt + "cnf(bad,axiom,( older(X, Y) )).\n", c

    def drop_argument(txt, c):  # the Skolem function of a1 loses its argument
        for s in c["sources"]:
            if s["name"] == "a1":
                import re
                s["formula"] = re.sub(r"sK(\d+)\(X\d+\)", r"sK\1", s["formula"])
        return txt, c

    def reuse_skolem(txt, c):   # the goal's existential reuses a1's Skolem function
        import re
        a1 = next(s for s in c["sources"] if s["name"] == "a1")
        f = re.search(r"sK\d+", a1["formula"]).group(0)
        for s in c["sources"]:
            if s["name"] == "goal":
                s["formula"] = re.sub(r"sK\d+", f, s["formula"])
        return txt, c

    def stale_name(txt, c):     # a definition named like a symbol of the problem
        old = c["defs"][0]["pred"]
        new = "p1"
        c["defs"][0]["pred"] = new
        for s in c["sources"]:
            s["formula"] = s["formula"].replace(old + "(", new + "(")
        for d in c["defs"]:
            d["formula"] = d["formula"].replace(old + "(", new + "(")
        return txt.replace(old + "(", new + "("), c

    def unnegated(txt, c):      # the conjecture asserted instead of denied, with clauses that fit the wrong formula
        gi = next(i for i, s in enumerate(c["sources"]) if s["negated"])
        c["sources"][gi]["formula"] = "! [X9] : older(sK9(X9), X9)"
        keep = [cl for cl in c["clauses"] if not (cl[1] == "src" and cl[2] == gi)]
        lines = [l for l in txt.splitlines() if l and not any(l.startswith(f"cnf({cl[0]},") for cl in c["clauses"]
                                                              if cl[1] == "src" and cl[2] == gi)]
        c["clauses"] = keep + [["goalwrong", "src", gi]]
        return "\n".join(lines) + "\ncnf(goalwrong,negated_conjecture,( older(sK9(X9),X9) )).\n", c

    def one_by_one(txt, c):     # g1 and g2 negated separately: ~p & ~q instead of ~(p & q)
        for s in c["sources"]:
            if s["negated"]:
                s["formula"] = "(~ p & ~ q)"
        return txt + "cnf(bad,negated_conjecture,( ~ p )).\n", \
            dict(c, clauses=c["clauses"] + [["bad", "src", len(c["sources"]) - 1]])

    def stronger_result(txt, c):   # a simplified clause made stronger than its steps give
        e = next(cl for cl in c["clauses"] if len(cl) > 3 and cl[4])
        import re
        line = next(l for l in txt.splitlines() if l.startswith(f"cnf({e[0]},"))
        body = re.search(r",\( (.*) \)\)\.$", line).group(1)
        first = body.split(" | ")[0]
        return txt.replace(line, line.replace(body, first)), c

    def forged_unit(txt, c):       # a unit whose clause before simplification does not follow from its source
        u = c["units"][0]
        u[3] = "q(zz)"
        u[4] = []
        return txt, c

    broken("stronger_simplified_clause", "simplify", stronger_result)
    broken("forged_unit", "simplify", forged_unit)
    broken("extra_clause", "skolem", extra_clause)
    broken("missing_skolem_argument", "skolem", drop_argument)
    broken("reused_skolem_function", "skolem", reuse_skolem)
    broken("name_not_fresh", "names", stale_name)
    broken("unnegated_conjecture", "skolem", unnegated)
    broken("conjectures_negated_one_by_one", "two_conjectures", one_by_one)

    print(f"{ok} passed" + (f", {fail} failed" if fail else ""))
    sys.exit(1 if fail else 0)


if __name__ == "__main__":
    main()
