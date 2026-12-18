#!/usr/bin/env python3
"""A shared lemma library for the general-clause prover (native/sup.c), built from checked proofs.

Every proof that check_gen.py accepted adds its lemmas: clauses it derived from axiom clauses alone
(clauses that come from an included axiom file, which other problems include too), each stored with
the part of the proof that derives it. A later problem that includes the same axioms starts with
those lemmas; each comes with its proof, which check_gen.py checks again against that problem's own
clauses, so a lemma can save search but never make a wrong proof pass. The library only grows, and
problems solved later add lemmas built on earlier ones (a lemma's proof may cite other lemmas).

usage:
  sup_lib.py extract ROOT LIST PROOF_DIR OUT.jsonl [--max-lits N] [--max-per-problem N]
      LIST: problem paths relative to ROOT; PROOF_DIR: checked proofs as written by bench/run_sup.sh
      (Problems_DOM_NAME.p.json). Appends to OUT.jsonl, one lemma a line.
  sup_lib.py theory ROOT LIST OUT.jsonl [--secs S] [--hlits N] [--hw W] [--sup PATH]
      no problem's own clauses and no proof of any problem: for each distinct set of included
      axiom files among LIST, saturate those axioms alone with sup for S seconds and keep the
      small clauses it derives (theory lemmas), each with its proof from the axioms
  sup_lib.py select LIB.jsonl PROBLEM ROOT OUT.tsv [--max N]
      the lemmas whose proof inputs are all clauses of PROBLEM (same name, same clause), smallest
      first, as the LITS<tab>PROOF lines sup --lib reads
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from check_gen import read_problem_gen, gen_variant, lit_json  # noqa: E402


def includes(path, root):
    """axiom files the problem includes (paths relative to ROOT)"""
    txt = open(path).read()
    return sorted(set(m.group(1) for m in re.finditer(r"include\(\s*'([^']+)'", txt)))


def axiom_names(path, root):
    names = set()
    for inc in includes(path, root):
        try:
            names |= set(read_problem_gen(os.path.join(root, inc), root))
        except (OSError, SyntaxError):
            pass
    return names


def size(lits):
    def ts(t):
        return 1 if isinstance(t, str) else 1 + sum(ts(a) for a in t[1:])
    return sum(ts(a) for _, a in lits)


def input_names(steps, acc):
    for st in steps:
        if "input" in st:
            acc.add(st["input"])
        if st.get("rule") == "lemma":
            input_names(st.get("proof", []), acc)
    return acc


def extract(root, listfile, pdir, out, max_lits=2, max_per=40):
    seen = set()
    if os.path.exists(out):
        for line in open(out):
            try:
                seen.add(json.loads(line)["key"])
            except (ValueError, KeyError):
                pass
    added = 0
    with open(out, "a") as f:
        for p in open(listfile).read().split():
            pf = os.path.join(pdir, p.replace("/", "_") + ".json")
            if not os.path.exists(pf) or not os.path.getsize(pf):
                continue
            try:
                steps = json.load(open(pf))
            except ValueError:
                continue
            ax = axiom_names(os.path.join(root, p), root)
            if not ax:
                continue
            byid = {st["id"]: st for st in steps}
            pure = {}   # id -> derived from axioms (and lemmas over axioms) alone

            def parents(st):
                return [x for x in st.get("from", []) if isinstance(x, str) and x in byid]
            for st in steps:
                if st.get("rule") in ("define", "comp", "splitdef", "split"):
                    pure[st["id"]] = False   # a definition is no theorem, and a lemma proof holds plain inferences only
                elif "input" in st:
                    pure[st["id"]] = st["input"] in ax
                elif st.get("rule") == "lemma":
                    pure[st["id"]] = input_names(st.get("proof", []), set()) <= ax
                else:
                    pure[st["id"]] = all(pure.get(q, False) for q in parents(st))
            cands = [st for st in steps if pure.get(st["id"]) and "input" not in st and st.get("rule") != "lemma"
                     and 0 < len(st["lits"]) <= max_lits]
            cands.sort(key=lambda st: size(st["lits"]))
            n = 0
            for st in cands:
                if n >= max_per:
                    break
                need, stack = set(), [st["id"]]
                while stack:
                    q = stack.pop()
                    if q in need:
                        continue
                    need.add(q)
                    stack += parents(byid[q])
                sub = [x for x in steps if x["id"] in need]
                key = json.dumps([sorted(includes(os.path.join(root, p), root)), canon(st["lits"])])
                if key in seen:
                    continue
                seen.add(key)
                f.write(json.dumps({"key": key, "from_problem": p, "lits": st["lits"], "proof": sub,
                                    "inputs": sorted(input_names(sub, set()))}, separators=(",", ":")) + "\n")
                n += 1
                added += 1
    return added


def include_lines(path):
    txt = open(path).read()
    return sorted(set(m.group(0) for m in re.finditer(r"include\(\s*'[^']+'\s*(,\s*\[[^\]]*\])?\s*\)\s*\.", txt)))


def theory(root, listfile, out, secs=20, hlits=1, hw=12, sup=None):
    import subprocess
    import tempfile
    sup = sup or os.path.join(os.path.dirname(HERE), "native", "sup")
    seen = set()
    if os.path.exists(out):
        for line in open(out):
            try:
                seen.add(json.loads(line)["key"])
            except (ValueError, KeyError):
                pass
    sets = {}
    for p in open(listfile).read().split():
        inc = include_lines(os.path.join(root, p))
        if inc:
            sets.setdefault(tuple(inc), p)
    added = 0
    with tempfile.TemporaryDirectory() as tmp, open(out, "a") as f:
        for inc, p in sorted(sets.items()):
            stub = os.path.join(tmp, "theory.p")
            with open(stub, "w") as g:
                g.write("\n".join(inc) + "\n")
            hv = os.path.join(tmp, "harvest.tsv")
            if os.path.exists(hv):
                os.remove(hv)
            subprocess.run([sup, stub, "--root", root, "--limit", str(secs), "--harvest", hv,
                            "--hlits", str(hlits), "--hw", str(hw)], capture_output=True, timeout=secs + 60)
            if not os.path.exists(hv):
                continue
            for line in open(hv):
                if "\t" not in line:
                    continue
                ls, pf = line.rstrip("\n").split("\t", 1)
                lits, proof = json.loads(ls), json.loads(pf)
                key = json.dumps([list(inc), canon(lits)])
                if key in seen:
                    continue
                seen.add(key)
                f.write(json.dumps({"key": key, "from_problem": None, "theory": list(inc), "lits": lits,
                                    "proof": proof, "inputs": sorted(input_names(proof, set()))},
                                   separators=(",", ":")) + "\n")
                added += 1
    return added


def canon(lits):
    """a clause up to renaming and literal order (good enough to drop exact repeats)"""
    m = {}

    def ren(t):
        if isinstance(t, str):
            return m.setdefault(t, f"?{len(m)}")
        return [t[0]] + [ren(a) for a in t[1:]]
    order = sorted(lits, key=lambda l: json.dumps([l[0], re.sub(r'"\?\d+"', '"?"', json.dumps(l[1]))]))
    return json.dumps([[s, ren(a)] for s, a in order])


INPUTS = re.compile(r'"inputs":(\[[^\]]*\])')


def select(lib, prob, root, out, cap=200):
    cls = read_problem_gen(prob, root)
    ok = []
    for line in open(lib):
        m = INPUTS.search(line)   # a lemma citing a clause name this problem lacks is skipped unread
        if m and not all(n in cls for n in json.loads(m.group(1))):
            continue
        try:
            e = json.loads(line)
        except ValueError:
            continue
        if not all(n in cls for n in e["inputs"]):
            continue
        good = True

        def walk(steps):
            nonlocal good
            for st in steps:
                if "input" in st and not gen_variant([lit_json(l) for l in st["lits"]], cls[st["input"]]):
                    good = False
                if st.get("rule") == "lemma":
                    walk(st.get("proof", []))
        walk(e["proof"])
        if good:
            ok.append(e)
    ok.sort(key=lambda e: size(e["lits"]))
    with open(out, "w") as f:
        for e in ok[:cap]:
            f.write(json.dumps(e["lits"], separators=(",", ":")) + "\t" + json.dumps(e["proof"], separators=(",", ":")) + "\n")
    return min(len(ok), cap)


def main():
    a = sys.argv[1:]
    if a and a[0] == "extract":
        ml = int(a[a.index("--max-lits") + 1]) if "--max-lits" in a else 2
        mp = int(a[a.index("--max-per-problem") + 1]) if "--max-per-problem" in a else 40
        print(extract(a[1], a[2], a[3], a[4], ml, mp))
        return 0
    if a and a[0] == "theory":
        def opt(k, d):
            return a[a.index(k) + 1] if k in a else d
        print(theory(a[1], a[2], a[3], float(opt("--secs", 20)), int(opt("--hlits", 1)), int(opt("--hw", 12)),
                     opt("--sup", None)))
        return 0
    if a and a[0] == "select":
        cap = int(a[a.index("--max") + 1]) if "--max" in a else 200
        print(select(a[1], a[2], a[3], a[4], cap))
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
