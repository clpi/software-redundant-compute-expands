#!/usr/bin/env python3
"""native/sup.c, the general-clause prover: builds it, proves small problems that need equality,
factoring and non-Horn clauses, and has check_gen.py check every proof. Then the theory-lemma loop:
saturate the group axioms alone, harvest the lemmas with their proofs, and prove a problem with them,
the lemma proofs checked again inside the proof.

usage: sup_smoke.py      one line per case and "N passed" at the end; exit 1 on any failure
"""
import json
import os
import time
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REASON = os.path.dirname(HERE)

PROBLEMS = {
    # needs paramodulation into a non-unit clause and factoring
    "eq_nonhorn": """
cnf(a1, axiom, f(a) = b).
cnf(a2, axiom, p(f(a)) | p(f(a))).
cnf(a3, axiom, ~p(b) | q(X)).
cnf(a4, axiom, ~q(c)).
""",
    # two-literal case analysis: q(X) or r(X), each refuted
    "cases": """
cnf(b1, axiom, q(X) | r(X)).
cnf(b2, axiom, ~q(Y) | s(Y)).
cnf(b3, axiom, ~r(Z) | s(Z)).
cnf(b4, axiom, ~s(a)).
""",
    # a group: x * x = e for all x makes the group commutative
    "boolean_group": """
cnf(g1, axiom, mult(e, X) = X).
cnf(g2, axiom, mult(inv(X), X) = e).
cnf(g3, axiom, mult(mult(X, Y), Z) = mult(X, mult(Y, Z))).
cnf(g4, axiom, mult(X, X) = e).
cnf(g5, negated_conjecture, mult(a, b) != mult(b, a)).
""",
}

AXIOMS = """
cnf(left_identity, axiom, multiply(identity, X) = X).
cnf(left_inverse, axiom, multiply(inverse(X), X) = identity).
cnf(associativity, axiom, multiply(multiply(X, Y), Z) = multiply(X, multiply(Y, Z))).
"""
USES_AXIOMS = """
include('Axioms/G.ax').
cnf(goal, negated_conjecture, inverse(inverse(multiply(a, b))) != multiply(a, b)).
"""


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

    def prove(path, extra=()):
        pf = path + ".json"
        if os.path.exists(pf):
            os.remove(pf)                 # each run must write its own proof
        out = subprocess.run([exe, path, "--root", tmp, "--limit", "20", "--proof-json", pf, *extra],
                             capture_output=True, text=True, timeout=60).stdout
        if "Unsatisfiable" not in out or not os.path.exists(pf):
            return False, out.strip().splitlines()[:1]
        c = subprocess.run([sys.executable, os.path.join(REASON, "check_gen.py"), path, pf, "--root", tmp],
                           capture_output=True, text=True, timeout=120)
        return c.returncode == 0 and "CHECKED" in c.stdout, c.stdout.strip()[-80:]

    for name, text in PROBLEMS.items():
        p = os.path.join(tmp, name + ".p")
        open(p, "w").write(text)
        good, note = prove(p)
        report(name, good, note)

    # the label clauses go to a CDCL solver (default) or the old DPLL (--olddpll): pigeonhole over ground
    # literals, where every clause splits into named parts and the refutation is the SAT solver's
    def php(n):
        rows = [f"cnf(p{i}, axiom, {' | '.join(f'p(i{i},h{h})' for h in range(n - 1))})." for i in range(n)]
        rows += [f"cnf(x{i}_{j}_{h}, negated_conjecture, ~p(i{i},h{h}) | ~p(i{j},h{h}))."
                 for h in range(n - 1) for i in range(n) for j in range(i + 1, n)]
        return "\n".join(rows) + "\n"
    for n, extra, nm in ((4, [], "pigeonhole_4_cdcl"), (4, ["--olddpll"], "pigeonhole_4_olddpll"), (6, [], "pigeonhole_6_cdcl")):
        p = os.path.join(tmp, nm + ".p")
        open(p, "w").write(php(n))
        good, note = prove(p, extra)
        report(nm, good, note)

    # a label-clause set that is hard for resolution (pigeonhole 13 into 12) must still stop near --limit
    import time
    p = os.path.join(tmp, "pigeonhole_13.p")
    open(p, "w").write(php(13))
    t0 = time.time()
    out = subprocess.run([exe, p, "--root", tmp, "--limit", "2"], capture_output=True, text=True, timeout=60).stdout
    el = time.time() - t0
    report("sat_stops_near_limit", el < 4.0, f"{el:.2f} s " + (out.strip().splitlines()[0] if out.strip() else ""))

    # a goal of 3000 literals under E's ConjectureTermPrefixWeight: building the goal's generalizations used to
    # take 8.5 s past a 1 s limit (a first-order problem's goal hit this); now capped and timed
    p = os.path.join(tmp, "biggoal.p")
    open(p, "w").write("cnf(a, axiom, q(X) | r(X)).\n" + "".join(
        f"cnf(g{i}, negated_conjecture, ~ p{i % 50}(f(f(a{i % 7},b),g(c,f(a,X))))).\n" for i in range(3000)))
    heur = ("(1.ConjectureTermPrefixWeight(ConstPrio,1,3,0.1,5,0,0.1,1,4),1.ConjectureTermPrefixWeight(DeferSOS,1,3,0.5,100,0,0.2,0.2,4),"
            "1.Refinedweight(ConstPrio,4,300,4,4,0.7))")
    t0 = time.time()
    out = subprocess.run([exe, p, "--root", tmp, "--limit", "1", "--heur", heur, "--eexact", "--simul", "--uord", "--ecanon",
                          "--nosplit", "--initfirst", "--sos", "n", "--csr"], capture_output=True, text=True, timeout=60).stdout
    el = time.time() - t0
    report("prefix_weight_big_goal_stops_near_limit", el < 3.0, f"{el:.2f} s")

    # goal-directed backward chaining (--sld) and lookahead selection (--sel 9..12) find checked proofs of a Horn
    # problem whose goal needs a chain through a clause with many negative literals
    p = os.path.join(tmp, "chain.p")
    facts = "".join(f"cnf(f{i}, axiom, d(n{i})).\n" for i in range(40))
    open(p, "w").write(facts + "cnf(r1, axiom, ~d(X) | ~d(Y) | ~e(X,Y) | s(X,Y)).\ncnf(r2, axiom, e(n3,n7)).\n"
                       "cnf(g, negated_conjecture, ~s(n3,n7)).\n")
    for opts in (["--sld"], ["--sld", "--sel", "3"], ["--sel", "9"], ["--sel", "10"], ["--sel", "11"], ["--sel", "12"]):
        good, note = prove(p, opts)
        report("chain_" + "_".join(o.strip("-") for o in opts), good, note)

    # deep terms: SYN986+1.006 once crashed sup at 8 MiB of stack. Term depth is now capped, so sup must run with
    # an ordinary 8 MiB stack (no raise: SUP_STACK_SET) and 1 GiB of memory, and refuse input nested too deep
    import resource
    def small():
        resource.setrlimit(resource.RLIMIT_STACK, (8 << 20, 8 << 20))
        resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))
    env = dict(os.environ, SUP_STACK_SET="1")
    p = os.path.join(tmp, "deep.p")
    open(p, "w").write("cnf(c1,axiom,( r(X1,zero,succ(X1)) )).\n"
                       "cnf(c2,axiom,( ~ r(X2,X3,X4) | r(X2,succ(X3),X5) | ~ r(X4,X3,X5) )).\n"
                       "cnf(c3,negated_conjecture,( ~ r(zero,X10,X11) | ~ r(zero,X11,X12) | ~ r(zero,X6,X7) | ~ r(zero,X7,X8)"
                       " | ~ r(zero,X8,X9) | ~ r(zero,X9,X10) | ~ r(zero,zero,X6) )).\n")
    r = subprocess.run([exe, p, "--root", tmp, "--limit", "3"], capture_output=True, text=True, timeout=60, env=env, preexec_fn=small)
    report("deep_terms_do_not_crash", r.returncode == 0 and "SZS status" in r.stdout, f"rc {r.returncode}")
    p = os.path.join(tmp, "nested.p")
    n = 200_000
    open(p, "w").write("cnf(c1,axiom,( p(" + "f(" * n + "a" + ")" * n + ") )).\ncnf(c2,negated_conjecture,( ~ p(X) )).\n")
    r = subprocess.run([exe, p, "--root", tmp, "--limit", "3"], capture_output=True, text=True, timeout=60, env=env, preexec_fn=small)
    report("deep_input_refused", r.returncode == 0 and "Inappropriate (a term nested" in r.stdout, r.stdout.strip().splitlines()[-1][:60] if r.stdout.strip() else f"rc {r.returncode}")

    # two parts that subsume each other but are not variants must get two names (the checker wants a
    # variant of the name's definition): p(X,X) | q(X,X) | p(X,Y) and p(X,X) | q(X,X) | q(X,Y)
    p = os.path.join(tmp, "names.p")
    open(p, "w").write("cnf(c1, negated_conjecture, p(X,X) | q(X,X) | p(X,Y) | s(Z)).\n"
                       "cnf(c2, negated_conjecture, p(X,X) | q(X,X) | q(X,Y) | s(Z)).\n"
                       "cnf(c3, axiom, ~s(a)).\ncnf(c4, axiom, ~p(U,V)).\ncnf(c5, axiom, ~q(U,V)).\n")
    out = subprocess.run([exe, p, "--root", tmp, "--limit", "5", "--ratio", "0"], capture_output=True, text=True).stdout
    report("non_variant_parts_get_own_names", " names 3 " in out, out.strip().splitlines()[-1] if out.strip() else "")
    good, note = prove(p, ["--ratio", "0"])
    report("non_variant_parts_proof_checks", good, note)

    # an equation with a variable only on its right is no rewrite rule: rewriting with it would carry that
    # variable into the rewritten clause under another clause's name (the checker rejected such proofs)
    p = os.path.join(tmp, "rhsvar.p")
    open(p, "w").write("cnf(a1, axiom, add(X,n) = add(Y,n)).\ncnf(a2, axiom, q(add(m(Y),n),Y)).\n"
                       "cnf(g, negated_conjecture, ~q(add(a,n),b)).\n")
    good, note = prove(p)
    report("right_only_variable_not_a_rewrite", good, note)

    # a long single axiom superposed into itself (TPTP LAT092-1's): instances are copied as shared terms,
    # the variable condition of the term order is read from cached counts, and rewriting builds only the
    # path it changes, so this takes well under a second (it timed out at 10 s before)
    p = os.path.join(tmp, "lat.p")
    open(p, "w").write("cnf(ax, axiom, join(meet(join(meet(A,B),meet(B,join(A,B))),C),meet(join(meet(A,join(join(meet(B,D),"
                       "meet(E,B)),B)),meet(join(meet(B,meet(meet(join(B,D),join(E,B)),B)),meet(F,join(B,meet(meet(join(B,D),"
                       "join(E,B)),B)))),join(A,join(join(meet(B,D),meet(E,B)),B)))),join(join(meet(A,B),meet(B,join(A,B))),C))) = B).\n"
                       "cnf(g, negated_conjecture, meet(a,a) != a).\n")
    pf = p + ".json"
    out = subprocess.run([exe, p, "--root", tmp, "--limit", "8", "--proof-json", pf], capture_output=True, text=True, timeout=60).stdout
    good = "Unsatisfiable" in out
    if good:
        c = subprocess.run([sys.executable, os.path.join(REASON, "check_gen.py"), p, pf, "--root", tmp], capture_output=True, text=True, timeout=300)
        good = "CHECKED" in c.stdout
    report("long_self_superposition", good, out.strip().splitlines()[-1] if out.strip() else "")
    # X = Y with X only on one side: superposition from a variable side (LCL133-1 needed it)
    p = os.path.join(tmp, "varside.p")
    open(p, "w").write("cnf(a1, axiom, X = c | p(X)).\ncnf(a2, axiom, ~p(a)).\ncnf(a3, axiom, ~p(b)).\ncnf(g, negated_conjecture, a != b).\n")
    good, note = prove(p)
    report("variable_side_superposition", good, note)
    # the side rule off (--noside: superposition into the smaller side too) still refutes and checks
    p = os.path.join(tmp, "noside.p")
    open(p, "w").write(PROBLEMS["boolean_group"])
    good, note = prove(p, ["--noside"])
    report("noside_still_checks", good, note)
    # terms that double in size each step (f(X,X)) stay within the time limit, with E's clause choice too
    p = os.path.join(tmp, "dbl.p")
    open(p, "w").write("cnf(a1, axiom, p(a)).\ncnf(a2, axiom, ~p(X) | p(f(X,X))).\ncnf(g, negated_conjecture, ~q(a)).\n")
    for extra in ([], ["--heur", "e"]):
        t0 = time.time()
        subprocess.run([exe, p, "--limit", "2", *extra], capture_output=True, text=True, timeout=60)
        report("doubling_terms_on_time" + ("_heur_e" if extra else ""), time.time() - t0 < 4, f"{time.time() - t0:.1f} s")
    # the same with f commutative and associative under --ac (AC chains of shared terms are not unfolded
    # without bound) and with simultaneous paramodulation (shared subterms are visited once per step)
    p = os.path.join(tmp, "dblac.p")
    open(p, "w").write("cnf(a1, axiom, p(a)).\ncnf(a2, axiom, ~p(X) | p(f(X,X))).\ncnf(c, axiom, f(X, Y) = f(Y, X)).\n"
                       "cnf(s, axiom, f(f(X, Y), Z) = f(X, f(Y, Z))).\ncnf(e, axiom, g(X) = X | p(f(X, X))).\ncnf(g, negated_conjecture, ~q(a)).\n")
    for extra in (["--ac"], ["--simul"], ["--ac", "--simul"]):
        t0 = time.time()
        subprocess.run([exe, p, "--limit", "2", *extra], capture_output=True, text=True, timeout=60)
        report("doubling_terms_on_time_" + "_".join(x.strip("-") for x in extra), time.time() - t0 < 4, f"{time.time() - t0:.1f} s")
    # resolution binds X26 to a term of 2^26 leaves held as 27 shared terms; under --ac its AC normal form
    # is not unfolded past 4096 leaves (it took more than 20 s at --limit 2 before), nor rescanned by --simul
    n = 26
    xs, fs = ",".join(f"X{i}" for i in range(1, n + 1)), ",".join(f"f(X{i - 1},X{i - 1})" for i in range(1, n + 1))
    ys = ",".join(f"Y{i}" for i in range(1, n + 1))
    p = os.path.join(tmp, "dblac2.p")
    open(p, "w").write(f"cnf(c1, axiom, ~e({xs},{fs}) | f(X{n},b) = a).\ncnf(c2, axiom, e({ys},{ys})).\n"
                       "cnf(c, axiom, f(X, Y) = f(Y, X)).\ncnf(s, axiom, f(f(X, Y), Z) = f(X, f(Y, Z))).\ncnf(g, negated_conjecture, ~q(a)).\n")
    for extra in (["--ac"], ["--simul"]):
        t0 = time.time()
        try:
            subprocess.run([exe, p, "--limit", "2", *extra], capture_output=True, text=True, timeout=30)
        except subprocess.TimeoutExpired:
            pass
        report("shared_doubling_term_on_time_" + extra[0].strip("-"), time.time() - t0 < 10, f"{time.time() - t0:.1f} s")
    # E's clause choice (--heur e, and a definition with other weight functions) and E's literal selections
    p = os.path.join(tmp, "cd.p")
    open(p, "w").write("cnf(cd, axiom, ~t(equivalent(X,Y)) | ~t(X) | t(Y)).\n"
                       "cnf(ax, axiom, t(equivalent(X,equivalent(X,equivalent(equivalent(Y,Z),equivalent(equivalent(Y,U),equivalent(Z,U))))))).\n"
                       "cnf(g, negated_conjecture, ~t(equivalent(a,equivalent(a,equivalent(equivalent(b,equivalent(c,e)),equivalent(b,equivalent(equivalent(c,f),equivalent(e,f)))))))).\n")
    good, note = prove(p, ["--heur", "e", "--nosel"])
    report("e_clause_choice", good, note)
    defn = "(10.PNRefinedweight(PreferGoals,1,1,1,2,2,2,0.5),10.PNRefinedweight(PreferNonGoals,2,1,1,1,2,2,2),5.OrientLMaxWeight(ConstPrio,2,1,2,1,1),1.FIFOWeight(ConstPrio))"
    for sel in ("4", "5", "6", "7", "8"):
        q = os.path.join(tmp, f"bg_sel{sel}.p")
        open(q, "w").write(PROBLEMS["boolean_group"])
        good, note = prove(q, ["--heur", defn, "--sel", sel])
        report(f"e_selection_{sel}", good, note)

    # the schedule hands clauses one strategy proved to the next (SUP_CARRY=1): the final proof still checks
    sched = os.path.join(tmp, "two.schedule")
    open(sched, "w").write("0.3\t--nosel --maxgiven 10\n0.7\t--heur e\n")
    p = os.path.join(tmp, "carry.p")
    open(p, "w").write(PROBLEMS["boolean_group"])
    pf = p + ".json"
    env = dict(os.environ, SUP_CARRY="1", SUP_SCHED=sched, SUP_BIN=exe)
    out = subprocess.run([os.path.join(REASON, "native", "supsched"), p, "--root", tmp, "--limit", "10", "--proof-json", pf],
                         capture_output=True, text=True, timeout=60, env=env).stdout
    good = "Unsatisfiable" in out
    if good:
        c = subprocess.run([sys.executable, os.path.join(REASON, "check_gen.py"), p, pf, "--root", tmp], capture_output=True, text=True, timeout=120)
        good = "CHECKED" in c.stdout and os.path.exists(pf) and '"lemma"' in open(pf).read()   # the second strategy used what the first proved
    report("schedule_carry_checks", good, out.strip().splitlines()[-1] if out.strip() else "")
    # Twee's goal transformation: the conjecture's ground subterms get fresh constants by definitions
    # (checker rule fundef) and the conjecture is folded over them; both problems need the conjecture,
    # so each proof has to go through the definitions, and it still checks
    nested = "cnf(n1, axiom, f(a) = b).\ncnf(n2, axiom, g(b) = c).\ncnf(n3, negated_conjecture, g(f(a)) != c).\n"
    for name, text in (("boolean_group", PROBLEMS["boolean_group"]), ("nested_goal", nested)):
        p = os.path.join(tmp, "tgt_" + name + ".p")
        open(p, "w").write(text)
        good, note = prove(p, ["--tgt"])
        pf = p + ".json"
        used = good and os.path.exists(pf) and '"fundef"' in open(pf).read()
        report("goal_transformation_checks_" + name, good and used, note)
    # a satisfiable problem: sup never claims a refutation
    p = os.path.join(tmp, "sat.p")
    open(p, "w").write("cnf(s1, axiom, p(a)).\ncnf(s2, axiom, ~p(b)).\n")
    out = subprocess.run([exe, p, "--root", tmp, "--limit", "2"], capture_output=True, text=True).stdout
    report("satisfiable_not_refuted", "Unsatisfiable" not in out)

    # theory lemmas: the axioms alone, saturated; then a problem proved with the harvested lemmas
    os.makedirs(os.path.join(tmp, "Axioms"), exist_ok=True)
    open(os.path.join(tmp, "Axioms", "G.ax"), "w").write(AXIOMS)
    stub = os.path.join(tmp, "theory.p")
    open(stub, "w").write("include('Axioms/G.ax').\n")
    hv = os.path.join(tmp, "lemmas.tsv")
    out = subprocess.run([exe, stub, "--root", tmp, "--limit", "3", "--harvest", hv], capture_output=True,
                         text=True, timeout=60).stdout
    lines = open(hv).read().splitlines() if os.path.exists(hv) else []
    has_invinv = any('["inverse",["inverse","?0"]]' in ln.split("\t")[0] for ln in lines)
    report("harvest_finds_inverse_inverse", has_invinv, f"{len(lines)} lemmas")
    p = os.path.join(tmp, "uses.p")
    open(p, "w").write(USES_AXIOMS)
    good, note = prove(p, ["--lib", hv])
    report("proof_with_lemmas_checks", good, note)
    # a tampered lemma (its clause, commutativity, is not what its proof shows) on a goal that does not
    # follow (groups need not commute): sup refutes with it, and the check must reject the proof
    if lines:
        bad = os.path.join(tmp, "bad.tsv")
        open(bad, "w").write('[[true,["=",["multiply","?0","?1"],["multiply","?1","?0"]]]]\t'
                             + lines[0].split("\t", 1)[1] + "\n")
        q = os.path.join(tmp, "commute.p")
        open(q, "w").write("include('Axioms/G.ax').\ncnf(goal, negated_conjecture, multiply(a, b) != multiply(b, a)).\n")
        good, note = prove(q, ["--lib", bad])
        report("tampered_lemma_rejected", not good, note)
    # lemmas taken from a checked proof that splits: a definition is no theorem, so no lemma may carry one
    open(os.path.join(tmp, "Axioms", "S.ax"), "w").write(
        "cnf(s1, negated_conjecture, p(a) | q(a)).\ncnf(s2, axiom, ~p(a)).\ncnf(s3, axiom, ~q(a) | r(a)).\n")
    os.makedirs(os.path.join(tmp, "Problems", "S"), exist_ok=True)
    sp = os.path.join(tmp, "Problems", "S", "S001-1.p")
    open(sp, "w").write("include('Axioms/S.ax').\ncnf(g, negated_conjecture, ~r(a)).\n")
    good, note = prove(sp, ["--ratio", "0"])   # goal queue first: the clause splits before units simplify it
    pdir = os.path.join(tmp, "pdir")
    os.makedirs(pdir, exist_ok=True)
    os.replace(sp + ".json", os.path.join(pdir, "Problems_S_S001-1.p.json"))
    lst = os.path.join(tmp, "list.txt")
    open(lst, "w").write("Problems/S/S001-1.p\n")
    lib = os.path.join(tmp, "lib.jsonl")
    subprocess.run([sys.executable, os.path.join(REASON, "learn", "sup_lib.py"), "extract", tmp, lst, pdir, lib],
                   capture_output=True, text=True, timeout=60)
    rows = [json.loads(x) for x in open(lib)] if os.path.exists(lib) else []
    bad = [r for r in rows if any(st.get("rule") in ("define", "comp", "splitdef", "split") for st in r["proof"])]
    report("extract_skips_definitions", good and not bad, f"{len(rows)} lemmas, {len(bad)} with definitions")
    # definitions unfolded before search (--unfold, E's eqdef): f(X) = t rewrites the other clauses and leaves
    p = os.path.join(tmp, "unfold.p")
    open(p, "w").write("cnf(d, axiom, sq(X) = mult(X,X)).\ncnf(a, axiom, mult(X,X) = e).\n"
                       "cnf(g, negated_conjecture, sq(f(a)) != e).\n")
    out = subprocess.run([exe, p, "--root", tmp, "--limit", "5", "--unfold"], capture_output=True, text=True).stdout
    good, note = prove(p, ["--unfold"])
    report("unfold_definition_checks", good and "unfolded 1" in out, note)
    # E's contextual simplify-reflect (--csr): p(X) | q(X) active removes ~q(a) from r(a) | p(a) | ~q(a) when that
    # clause is picked; the step is a resolution whose resolvent is the clause without the literal, and it checks
    p = os.path.join(tmp, "csr.p")
    open(p, "w").write("cnf(d, axiom, p(X) | q(X)).\ncnf(c, axiom, r(a) | p(a) | ~q(a)).\ncnf(e1, axiom, ~r(X) | w(X)).\n"
                       "cnf(e2, axiom, ~p(X) | w(X)).\ncnf(g, negated_conjecture, ~w(a)).\n")
    out = subprocess.run([exe, p, "--root", tmp, "--limit", "5", "--csr"], capture_output=True, text=True).stdout
    good, note = prove(p, ["--csr"])
    report("context_simplify_reflect_checks", good and "csr 1" in out, note)
    # f(X) = g(X,X) oriented by LPO turns p(f^30(a)) | q(f^30(a)) into a term shared 2^30 ways: the pick-time
    # literal sort and --csr weigh it once per shared subterm, and the walk over its positions stops at the limit
    p = os.path.join(tmp, "dup_lpo.p")
    nest = "a"
    for _ in range(30):
        nest = f"f({nest})"
    open(p, "w").write(f"cnf(d, axiom, f(X) = g(X,X)).\ncnf(g, negated_conjecture, p({nest}) | q({nest})).\ncnf(h, axiom, ~q(a) | r(a)).\n")
    for extra in (["--lpo", "--prec", "r", "--nosplit"], ["--lpo", "--prec", "r", "--nosplit", "--eexact", "--csr", "--heur", "e"]):
        t0 = time.time()
        subprocess.run([exe, p, "--root", tmp, "--limit", "1"] + extra, capture_output=True, text=True, timeout=60)
        report("doubling_term_on_time " + " ".join(extra), time.time() - t0 < 3, f"{time.time() - t0:.2f} s")
    # a definition that duplicates its argument, nested 30 deep: unfolding walks shared terms once and stops at the limit
    p = os.path.join(tmp, "unfold_dup.p")
    nest = "a"
    for _ in range(30):
        nest = f"f({nest})"
    open(p, "w").write(f"cnf(d, axiom, f(X) = g(X,X)).\ncnf(g, negated_conjecture, p({nest})).\ncnf(h, axiom, ~q(a)).\n")
    t0 = time.time()
    subprocess.run([exe, p, "--root", tmp, "--limit", "0.5", "--unfold"], capture_output=True, text=True, timeout=60)
    report("unfold_duplicating_definition_on_time", time.time() - t0 < 2, f"{time.time() - t0:.2f} s")
    # a second definition whose right side unfolding the first makes exponentially large as a tree:
    # checking it as a definition walks at most a few nodes
    p = os.path.join(tmp, "unfold_dup2.p")
    nest = "X"
    for _ in range(30):
        nest = f"f({nest})"
    open(p, "w").write(f"cnf(d, axiom, f(X) = g(X,X)).\ncnf(k, axiom, k(X) = h({nest})).\n"
                       "cnf(g, negated_conjecture, p(k(a))).\ncnf(h, axiom, ~q(a)).\n")
    t0 = time.time()
    try:
        subprocess.run([exe, p, "--root", tmp, "--limit", "0.5", "--unfold"], capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired:
        pass
    report("unfold_second_definition_on_time", time.time() - t0 < 2, f"{time.time() - t0:.2f} s")
    # goal definitions over variables (--tgt 2): sF(X) = f(X, g(X)) is a fundef step with an argument
    p = os.path.join(tmp, "tgt2.p")
    open(p, "w").write("cnf(a1, axiom, f(X, g(X)) = h(X)).\ncnf(a2, axiom, h(a) = b).\n"
                       "cnf(g1, negated_conjecture, f(Y, g(Y)) != b).\n")
    good, note = prove(p, ["--tgt", "2"])
    steps = []
    if good:
        with open(p + ".json") as fh:
            steps = json.load(fh)
    report("goal_definition_over_variables", good and any(st.get("rule") == "fundef" and len(st["lits"][0][1][1]) > 1 for st in steps), note)
    # the other new options each still refute the group problem with a proof that checks
    for extra in (["--lpo"], ["--prec", "o"], ["--prec", "r"], ["--prec", "F"], ["--nwc", "3"], ["--lrs"], ["--urr"],
                  ["--kbow", "2", "--prec", "f"], ["--psel", "--sel", "5", "--heur", "e"], ["--initfirst", "--heur", "e"],
                  ["--age", "3", "--ratio", "1"], ["--ac"], ["--simul"], ["--smax"], ["--smax", "--simul", "--sel", "5"], ["--uord"], ["--uord", "--heur", "e"], ["--prec", "h", "--kbow", "3"],
                  ["--heur", "(1.Diversityweight(ConstPrio,1,1,1.5,1,1,-2,-2,0,0))", "--eexact"],
                  ["--heur", "(1.StaggeredWeight(ConstPrio,2),1.SymbolTypeweight(ConstPrio,10,7,-2,5,9999.9,2,1.5))", "--eexact"],
                  ["--heur", "(1.RelevanceLevelWeight2(PreferProcessed,0,1,2,1,1,1,200,200,2.5,9999.9,9999.9))", "--eexact"],
                  ["--heur", "e", "--eexact", "--presat", "--sos", "n", "--uord", "--ecanon", "--sel", "5", "--psel", "--kbow", "4", "--prec", "h"],
                  ["--heur", "(1.ConjectureTermPrefixWeight(ConstPrio,1,3,0.1,5,0,0.1,1,4),1.FIFOWeight(ConstPrio))", "--eexact", "--sos", "0"],
                  ["--kbow", "4", "--prec", "c"], ["--kbow", "2", "--kconst", "g", "--prec", "m"], ["--heur", "e", "--eexact", "--initfirst", "--presat"],
                  ["--csr"], ["--heur", "e", "--eexact", "--csr", "--sel", "5", "--psel", "--presat", "--uord", "--ecanon"]):
        q = os.path.join(tmp, "bg_" + "_".join(x.strip("-") for x in extra) + ".p")
        open(q, "w").write(PROBLEMS["boolean_group"])
        good, note = prove(q, extra)
        report("option " + " ".join(extra), good, note)
    # unit-resulting resolution: q(a) from p(a), r(a) and ~p(X) | ~r(X) | q(X) in one chain of resolutions
    p = os.path.join(tmp, "urr.p")
    open(p, "w").write("cnf(c, axiom, ~p(X) | ~r(X) | q(X)).\ncnf(u1, axiom, p(a)).\ncnf(u2, axiom, r(a)).\n"
                       "cnf(g, negated_conjecture, ~q(a)).\n")
    good, note = prove(p, ["--urr"])
    report("unit_resulting_resolution_checks", good, note)
    # simultaneous paramodulation (--simul): f(a) = b into p(f(a), f(a)) rewrites both occurrences in one
    # step, marked "sim" in the proof, and the checker replays it
    p = os.path.join(tmp, "simul.p")
    open(p, "w").write("cnf(a1, axiom, f(a) = b).\ncnf(a2, axiom, p(f(X), f(X)) | q(X)).\ncnf(a3, axiom, ~q(a)).\n"
                       "cnf(g, negated_conjecture, ~p(b, b)).\n")
    good, note = prove(p, ["--simul"])
    steps = json.load(open(p + ".json")) if good else []
    report("simultaneous_paramodulation_checks", good and any(st.get("sim") for st in steps), note)
    # AC: with f commutative and associative, f(a, f(b, c)) = f(c, f(a, b)) is deleted as an AC tautology
    p = os.path.join(tmp, "ac.p")
    open(p, "w").write("cnf(c, axiom, f(X, Y) = f(Y, X)).\ncnf(a, axiom, f(f(X, Y), Z) = f(X, f(Y, Z))).\n"
                       "cnf(g, negated_conjecture, f(a, f(b, c)) != f(c, f(a, b))).\n")
    good, note = prove(p, ["--ac"])
    report("ac_problem_checks", good, note)
    # --uord: input clauses enter the queues in E's Uniqweight order, so an age-only queue takes the
    # lightest input first (here the unit q(a), last in the file), not the file's first clause
    p = os.path.join(tmp, "uord.p")
    open(p, "w").write("cnf(a1, axiom, p(X, Y, Z) | ~p(Y, X, Z) | ~r(X)).\ncnf(a2, axiom, ~q(X) | r(X)).\n"
                       "cnf(g, negated_conjecture, ~r(a)).\ncnf(u, axiom, q(a)).\n")
    firsts = {}
    for extra in ([], ["--uord"]):
        r = subprocess.run([exe, p, "--root", tmp, "--limit", "5", "--heur", "(1.FIFOWeight(ConstPrio))", "--eexact", *extra],
                           capture_output=True, text=True, timeout=60, env={**os.environ, "SUP_TRACE": "1"})
        firsts[bool(extra)] = next((l for l in r.stderr.splitlines() if l.startswith("given 0 ")), "")
    report("uniqweight_input_order", firsts[True].endswith("+q(a) ") and not firsts[False].endswith("+q(a) "), str(firsts))
    good, note = prove(p, ["--uord"])
    report("uniqweight_input_order_checks", good, note)
    # E's ConjectureTermPrefixWeight (--eexact): ~p(a) weighs 0.2 (p and a found in the conjecture's trie) + 0.1 ($true),
    # q(b) 5 + 5 (neither found) + 0.1, at match 0.1 and miss 5 with all multipliers 1
    p = os.path.join(tmp, "prefix.p")
    open(p, "w").write("cnf(c1, axiom, q(b)).\ncnf(c2, axiom, p(X) | ~q(X)).\ncnf(g, negated_conjecture, ~p(a)).\n")
    r = subprocess.run([exe, p, "--root", tmp, "--limit", "5", "--heur", "(1.ConjectureTermPrefixWeight(ConstPrio,1,3,0.1,5,0,1,1,1))", "--eexact"],
                       capture_output=True, text=True, timeout=60, env={**os.environ, "SUP_TRACE": "1"})
    giv = [l for l in r.stderr.splitlines() if l.startswith("given ")]
    report("prefix_weight_values", any(l.endswith(" w 0.3 -p(a) ") for l in giv) and any(l.endswith(" w 10.1 +q(b) ") for l in giv), str(giv[:4]))
    # --symw: the term order read from a file (weights and precedence ranks), and the proof still checks
    w = os.path.join(tmp, "order.txt")
    open(w, "w").write("W mult 5 9 ar2\nW inv 7 8 ar1\nW e 1 1 ar0\nW a 2 2 ar0\nW b 3 3 ar0\n")
    q = os.path.join(tmp, "bg_symw.p")
    open(q, "w").write(PROBLEMS["boolean_group"])
    good, note = prove(q, ["--symw", w])
    report("term_order_from_file_checks", good, note)
    # schedule slices marked @alt:NAME run on the clause file SUP_ALT_NAME names, and are skipped without it
    hard = os.path.join(tmp, "alt_primary.p")      # no proof here: q is not derivable
    open(hard, "w").write("cnf(c1, axiom, p(a)).\ncnf(c2, negated_conjecture, ~ q(a)).\n")
    easy = os.path.join(tmp, "alt_easy.p")
    open(easy, "w").write("cnf(c1, axiom, q(a)).\ncnf(c2, negated_conjecture, ~ q(a)).\n")
    sched = os.path.join(tmp, "alt.schedule")
    open(sched, "w").write("0.5\t@alt:x --sel 3 --ratio 1\n0.5\t--sel 3\n")
    sup_sched = os.path.join(REASON, "native", "supsched")
    calls = os.path.join(tmp, "alt.calls")
    rec = os.path.join(tmp, "sup_rec")             # records every run of sup, then runs it
    open(rec, "w").write(f'#!/bin/sh\necho "$@" >> {calls}\nexec {exe} "$@"\n')
    os.chmod(rec, 0o755)
    def sched_run(extra_env):
        if os.path.exists(calls):
            os.remove(calls)
        env = dict(os.environ, SUP_BIN=rec, SUP_SCHED=sched, **extra_env)
        out = subprocess.run([sup_sched, hard, "--root", tmp, "--limit", "4"], capture_output=True, text=True,
                             timeout=60, env=env).stdout
        return out, open(calls).read().splitlines() if os.path.exists(calls) else []
    def last(out):
        return (out.strip().splitlines() or [""])[-1][:60]
    out, runs = sched_run({"SUP_ALT_x": easy})
    report("named_alt_slice_runs", "Unsatisfiable" in out and "% strategy @alt:x" in out
           and runs[:1] and runs[0].split()[0] == easy and "@alt" not in runs[0], last(out))
    out, runs = sched_run({})
    report("named_alt_slice_skipped_without_file", "Unsatisfiable" not in out and len(runs) == 1
           and runs[0].split()[0] == hard and "--ratio 1" not in runs[0], f"{len(runs)} run(s): {last(out)}")

    print(f"{ok} passed, {fail} failed")
    return 1 if fail else 0


if __name__ == "__main__":
    sys.exit(main())
