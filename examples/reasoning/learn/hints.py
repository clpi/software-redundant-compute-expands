#!/usr/bin/env python3
"""Hints from checked proofs of training problems: every clause of every proof, tagged with the
axiom files its problem includes. usage: hints.py PROBLEM_LIST PROOF_DIR ROOT OUT.jsonl"""
import json, os, re, sys
plist, pdir, root, out = sys.argv[1:5]
paths = {os.path.basename(p)[:-2]: p for p in open(plist).read().split()}
def canon(h, b):
    m = {}
    def go(t):
        if isinstance(t, str): m.setdefault(t, f"?{len(m)}"); return m[t]
        return [t[0]] + [go(a) for a in t[1:]]
    return [go(h) if h is not None else None, [go(a) for a in b]]
def syms(t):
    return set() if isinstance(t, str) else {t[0]}.union(*[syms(a) for a in t[1:]])
seen = {}
for fn in sorted(os.listdir(pdir)):
    b = fn[:-5]
    if not fn.endswith(".json") or b not in paths: continue
    inc = sorted(re.findall(r"^\s*include\(\s*'([^']+)'", open(os.path.join(root, paths[b])).read(), re.M))
    if not inc: continue
    for st in json.load(open(os.path.join(pdir, fn))):
        if st["head"] is None and not st["body"]: continue
        ss = set().union(*([syms(st["head"])] if st["head"] is not None else []), *[syms(a) for a in st["body"]])
        if any(x.startswith("$") for x in ss): continue
        h, bd = canon(st["head"], st["body"])
        k = json.dumps([h, bd, inc])
        if k not in seen: seen[k] = {"clause": {"head": h, "body": bd}, "inc": inc}
with open(out, "w") as f:
    for e in seen.values(): f.write(json.dumps(e, separators=(",", ":")) + "\n")
print(len(seen), "hints")
