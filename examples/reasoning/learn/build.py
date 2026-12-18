#!/usr/bin/env python3
"""Build a lemma library from checked proofs of training problems.
A lemma is a derived clause of a proof whose own derivation cites only clauses of included axiom
files (no clause of the problem file itself, no goal naming), so it holds in every problem that
includes the same axioms unchanged. Each entry carries its sub-proof and the cited clauses.
usage: build.py PROBLEM_LIST PROOF_DIR ROOT OUT.jsonl"""
import json, os, re, sys
plist, pdir, root, out = sys.argv[1:5]
paths = {os.path.basename(p)[:-2]: p for p in open(plist).read().split()}

def parents(st):
    f = st.get("from")
    if f is None: return []
    if st.get("rule") in ("ext", "chain", "split"): return list(f)   # replayed steps name all their parents
    if st.get("rule") == "sup": return [f[0], f[1]]
    if st.get("rule") == "eqres": return [f[0]]
    return [f[0], f[1]]

def canon(cl):
    m = {}
    def go(t):
        if isinstance(t, str):
            m.setdefault(t, f"?{len(m)}"); return m[t]
        return [t[0]] + [go(a) for a in t[1:]]
    return json.dumps([go(cl["head"]) if cl["head"] is not None else None, [go(a) for a in cl["body"]]])

def size(t):
    return 1 if isinstance(t, str) else 1 + sum(size(a) for a in t[1:])

lib = {}
for fn in sorted(os.listdir(pdir)):
    if not fn.endswith(".json"): continue
    b = fn[:-5]
    if b not in paths: continue
    own = set(re.findall(r"^\s*cnf\(\s*([^,\s]+)", open(os.path.join(root, paths[b])).read(), re.M))
    steps = json.load(open(os.path.join(pdir, fn)))
    byid = {s["id"]: s for s in steps}
    order = {s["id"]: i for i, s in enumerate(steps)}
    closure = {}
    def clo(i):
        if i in closure: return closure[i]
        s = byid[i]; c = {i}
        for p in parents(s): c |= clo(p)
        closure[i] = c; return c
    seen = set()
    for s in steps:
        if "input" in s or (s["head"] is None and not s["body"]): continue
        c = clo(s["id"])
        ins = [byid[i] for i in c if "input" in byid[i]]
        if any(x["input"].startswith("$") or x["input"] in own for x in ins): continue
        if len(c) > 300: continue
        sz = (size(s["head"]) if s["head"] is not None else 0) + sum(size(a) for a in s["body"])
        if sz > 60: continue
        key = canon(s)
        if key in seen or key in {canon(x) for x in ins}: continue
        seen.add(key)
        sub = [{k: v for k, v in byid[i].items()} for i in sorted(c, key=order.get)]
        inputs, names = [], set()
        for x in ins:
            if x["input"] in names: continue
            names.add(x["input"]); inputs.append({"name": x["input"], "head": x["head"], "body": x["body"]})
        k2 = key + "|" + json.dumps(sorted(names)) + json.dumps(next((x.get("unfold", []) for x in ins), []))
        e = lib.get(k2)
        if e is None or len(sub) < len(e["proof"]):
            uf = next((x.get("unfold", []) for x in ins), [])
            lib[k2] = {"lemma": {"head": s["head"], "body": s["body"]}, "inputs": inputs, "unfold": uf, "proof": sub, "uses": (e["uses"] if e else 0), "from": b}
        lib[k2]["uses"] += 1
with open(out, "w") as f:
    for e in sorted(lib.values(), key=lambda e: (-e["uses"], len(e["proof"]))):
        f.write(json.dumps(e, separators=(",", ":")) + "\n")
print(len(lib), "lemmas;", sum(1 for e in lib.values() if e["uses"] > 1), "used by more than one proof")
