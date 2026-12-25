"""Set the state-of-the-art floor with ABC, and keep the smaller of ours and ABC's, proved.

  python3 -I floor.py ABC OUT [deepsyn_seconds] [compose|polish]

For every circuit wide.py exported (OUT/aig/*.aig, one per function plus ALL, the shared store)
run ABC's strongest scripts for AND count, read each result back, and prove it equal to the
original with our own SAT miter (CaDiCaL), independent of ABC. The floor per circuit is the
smallest proved result among ours and ABC's; nothing unproved is ever kept, so the floor can only
match or beat both sides. The chosen circuits are written to OUT/floor/*.aig.
ABC's &deepsyn is time-bounded, so regenerating can differ run to run; verify.py re-proves the
stored floor circuits deterministically.
"""
import json, os, shutil, subprocess, sys, tempfile, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pysat.solvers import Solver  # noqa: E402
from aig import AIG, F, read_aig, parse_aig, write_aig  # noqa: E402
from sweep import Store  # noqa: E402

# ABC's resyn2 and compress2rs, spelled out (their short names are aliases from abc.rc)
R2 = ("balance; rewrite; refactor; balance; rewrite; rewrite -z; balance; refactor -z; rewrite -z; "
      "balance")
C2 = ("balance -l; resub -K 6 -l; rewrite -l; resub -K 6 -N 2 -l; refactor -l; resub -K 8 -l; "
      "balance -l; resub -K 8 -N 2 -l; rewrite -l; resub -K 10 -l; rewrite -z -l; resub -K 10 -N 2 -l; "
      "balance -l; resub -K 12 -l; refactor -z -l; resub -K 12 -N 2 -l; rewrite -z -l; balance -l")


def scripts(T):
    return {
        "resyn2x3": f"strash; {R2}; {R2}; {R2}",
        "dc2+compress2rs_x3": f"strash; dc2; {C2}; {C2}; {C2}",
        "syn4+dc2+compress2rs": f"&get -n; &syn4; &dc2; &put; {C2}",
        "fraig+dch+compress2rs_x2": f"strash; fraig; dc2; {C2}; dc2; {C2}",
        f"deepsyn_T{T}": f"&get -n; &deepsyn -T {T}; &put",
        f"compress2rs+deepsyn_T{T}+compress2rs": f"strash; dc2; {C2}; &get -n; &deepsyn -T {T}; &put; {C2}",
    }


def header(path):
    with open(path, "rb") as f:
        return list(map(int, f.readline().split()[1:6]))


def prove_equal(orig, cand):
    """Our own SAT miter between two AIGER files, inputs bound by name (CaDiCaL)."""
    I1, o1, _, n1 = parse_aig(orig)
    I2, o2, _, n2 = parse_aig(cand)
    if n1 is None or n2 is None or len(o1) != len(o2):
        return False
    g = AIG()
    by = {n: g.input(n) for n in list(n1) + [m for m in n2 if m not in n1]}  # all inputs of both
    a, b = read_aig(g, orig, by_name=by), read_aig(g, cand, by_name=by)
    diff = F
    for x, y in zip(a, b):
        diff = g.OR(diff, g.XOR(x, y))
    if diff == F:
        return True
    cls, lit = g.cnf([diff])
    with Solver(name="cadical153", bootstrap_with=cls) as s:
        return not s.solve(assumptions=[lit(diff)])


def run_abc(abc, orig, scr, T):
    """One ABC script on one file; returns (path to a kept copy or None, ANDs, seconds, error)."""
    w = tempfile.mkdtemp()
    res = os.path.join(w, "r.aig")
    t0 = time.time()
    p = subprocess.run([abc, "-q", f"read_aiger {orig}; {scr}; write_aiger -s {res}"],
                       capture_output=True, text=True, timeout=20 * T + 600)
    dt = round(time.time() - t0, 1)
    if p.returncode or not os.path.exists(res):
        return None, None, dt, (p.stdout + p.stderr)[-200:]
    return res, header(res)[4], dt, None


def compose(abc, out, order, T):
    """Union of the floors: each function takes the smallest proved circuit of any function
    equal to it; all are swept into one store (smallest first); ABC runs once more on that
    store. The shared floor is the smallest proved of ABC-on-ours, the composed store and
    ABC-on-composed."""
    src, dst = os.path.join(out, "aig"), os.path.join(out, "floor")
    size = {f: header(os.path.join(dst, f + ".aig"))[4] for f in order}
    chosen = {}
    for f in order:
        best = f
        for h in order:
            if size[h] < size[best] and prove_equal(os.path.join(src, f + ".aig"), os.path.join(dst, h + ".aig")):
                best = h
        chosen[f] = best
    st, outs = Store(), {}
    for f in sorted(order, key=lambda f: (size[chosen[f]], order.index(f))):
        g = AIG()
        I, _, _, names = parse_aig(os.path.join(dst, chosen[f] + ".aig"))
        lits = read_aig(g, os.path.join(dst, chosen[f] + ".aig"), by_name={n: g.input(n) for n in names})
        outs[f] = st.add(g, lits)
    allouts = [l for f in order for l in outs[f]]
    comp = os.path.join(dst, "ALL.composed.aig")
    write_aig(st.g, comp, allouts)
    orig_all = os.path.join(src, "ALL.aig")
    rows = {"per_function_after_sharing": {f: {"by": chosen[f], "ands": size[chosen[f]]} for f in order},
            "sum_per_function": sum(size[chosen[f]] for f in order),
            "composed": {"ands": header(comp)[4], "proved": prove_equal(orig_all, comp)}}
    cands = [(header(os.path.join(dst, "ALL.aig"))[4], "abc_on_ours", os.path.join(dst, "ALL.aig"))]
    if rows["composed"]["proved"]:
        cands.append((rows["composed"]["ands"], "composed", comp))
        res, ands, dt, err = run_abc(abc, comp, scripts(T)[f"compress2rs+deepsyn_T{T}+compress2rs"], T)
        ok = res is not None and prove_equal(orig_all, res)
        rows["abc_on_composed"] = {"ands": ands, "proved": ok, "s": dt, "error": err}
        if ok:
            kept = os.path.join(dst, "ALL.abc_on_composed.aig")
            shutil.copy(res, kept)
            cands.append((ands, "abc_on_composed", kept))
    best = min(cands)
    rows["shared_floor"] = {"ands": best[0], "by": best[1]}
    if best[2] != os.path.join(dst, "ALL.aig"):
        shutil.copy(best[2], os.path.join(dst, "ALL.aig"))
    return rows


def polish(abc, out, T, seeds):
    """Monotone: run &deepsyn with more seeds on the current floor of each circuit (functions
    first, then recompose, then the shared store); keep a result only if proved and smaller."""
    src, dst = os.path.join(out, "aig"), os.path.join(out, "floor")
    log = []
    def step(name):
        cur = os.path.join(dst, name + ".aig")
        for sd in seeds:
            for scr in (f"&get -n; &deepsyn -T {T} -S {sd}; &put",
                        f"strash; dc2; {C2}; &get -n; &deepsyn -T {T} -S {sd}; &put; {C2}"):
                res, ands, dt, err = run_abc(abc, cur, scr, T)
                before = header(cur)[4]
                ok = res is not None and ands < before and prove_equal(os.path.join(src, name + ".aig"), res)
                log.append({"circuit": name, "seed": sd, "ands": ands, "before": before, "kept": ok})
                if ok:
                    shutil.copy(res, cur)
        print(f"polish {name}: {header(cur)[4]}", flush=True)
    import wide
    order = [m[0] for m in wide.MANIFEST]
    for f in order:
        if header(os.path.join(dst, f + ".aig"))[4] > 0:
            step(f)
    prev_all = os.path.join(dst, "ALL.aig")
    keep = os.path.join(dst, "ALL.before_recompose.aig")
    shutil.copy(prev_all, keep)
    comp = compose(abc, out, order, T)
    if header(keep)[4] < header(prev_all)[4]:
        shutil.copy(keep, prev_all)  # recomposing never makes the shared floor worse
    os.remove(keep)
    step("ALL")
    return comp, log


def main(abc, out, T="30", only_compose=""):
    T = int(T)
    if only_compose == "polish":
        comp, log = polish(abc, out, T, [1, 2, 3])
        with open(os.path.join(out, "floor_polish.jsonl"), "w") as fh:
            for r in log:
                fh.write(json.dumps(r, sort_keys=True) + "\n")
        print(json.dumps({k: v for k, v in comp.items() if k != "per_function_after_sharing"}, indent=1))
        return
    if only_compose:
        import wide
        comp = compose(abc, out, [m[0] for m in wide.MANIFEST], T)
        print(json.dumps({k: v for k, v in comp.items() if k != "per_function_after_sharing"}, indent=1))
        return
    src = os.path.join(out, "aig")
    dst = os.path.join(out, "floor")
    os.makedirs(dst, exist_ok=True)
    rows = []
    for name in sorted(os.listdir(src)):
        if not name.endswith(".aig"):
            continue
        orig = os.path.join(src, name)
        ours = header(orig)[4]
        best, best_by, tried = ours, "ours", {}
        shutil.copy(orig, os.path.join(dst, name))
        for tag, scr in scripts(T).items():
            res, ands, dt, err = run_abc(abc, orig, scr, T)
            if res is None:
                tried[tag] = {"error": err}
                continue
            ok = prove_equal(orig, res)
            tried[tag] = {"ands": ands, "proved": ok, "s": dt}
            if ok and ands < best:
                best, best_by = ands, tag
                shutil.copy(res, os.path.join(dst, name))
        row = {"circuit": name[:-4], "ours": ours, "abc_best": min([v["ands"] for v in tried.values()
                                                                     if v.get("proved")] or [None]),
               "floor": best, "floor_by": best_by, "tried": tried}
        rows.append(row)
        print(f"{row['circuit']}: ours {ours}, ABC best {row['abc_best']}, floor {best} ({best_by})", flush=True)
    with open(os.path.join(out, "floor.jsonl"), "w") as fh:
        for r in rows:
            fh.write(json.dumps(r, sort_keys=True) + "\n")
    import wide
    order = [m[0] for m in wide.MANIFEST]
    comp = compose(abc, out, order, T)
    json.dump(comp, open(os.path.join(out, "floor_compose.json"), "w"), indent=1, sort_keys=True)
    print(json.dumps({k: v for k, v in comp.items() if k != "per_function_after_sharing"}, indent=1))


if __name__ == "__main__":
    main(*sys.argv[1:5])
