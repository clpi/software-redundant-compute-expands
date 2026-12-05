#!/usr/bin/env python3
"""Learned clause selection for the native prover, in the manner of ENIGMA: a linear model over
hashed clause features, trained on which given clauses ended up in a proof.

Labels come from every checked proof of the problem, whoever found it: a given clause is positive
when it is a variant of a clause in the native proof, or in a Vampire or E proof replayed and checked
by check_hyp.py. So the native prover also learns from problems only Vampire or E solved: its own
failed search there, labelled by their proof.

usage:
  enigma.py train MODEL_OUT DUMP_DIR PROOF_DIR [--l2 X] [--epochs N] [--dump-labels]
     DUMP_DIR: one NAME.tsv per problem (HYPER_DUMP output: label, head, body, features)
     PROOF_DIR: NAME.json checked proofs (native or replayed, Horn form), optional per problem
     --dump-labels: also trust the dump's own in-proof flag (written before any checker ran);
       by default only checked proofs label a clause positive
Each run should write its own dump file: rows from runs sharing one file can interleave.
  enigma.py eval MODEL DUMP_DIR PROOF_DIR      precision/recall of the model on these dumps
The model file: first line the bias, then "feature weight" lines (native/hyper.c reads it via
HYPER_MODEL; a clause with a negative score has its weight multiplied by HYPER_MPEN).
"""
import json
import math
import os
import sys

import numpy as np

FD = 1 << 15


def canon(head, body):
    """a clause up to renaming of variables and order of body literals: literals are ordered by a
    variable-blind shape, and among literals of the same shape every order is tried (up to 720) and the
    least key kept, so the key does not depend on the order the literals came in"""
    import itertools

    def key(t, m):
        if isinstance(t, str):
            return m.setdefault(t, f"?{len(m)}")
        return [t[0]] + [key(a, m) for a in t[1:]]

    def blind(t):
        return "?" if isinstance(t, str) else [t[0]] + [blind(a) for a in t[1:]]
    groups = {}
    for a in body:
        groups.setdefault(json.dumps(blind(a)), []).append(a)
    order = [groups[k] for k in sorted(groups)]
    perms = [list(itertools.permutations(g)) if len(g) <= 6 else [tuple(g)] for g in order]
    best, n = None, 0
    for combo in itertools.product(*perms):
        n += 1
        if n > 720:
            break
        m = {}
        h = key(head, m) if head is not None else None
        k = json.dumps([h, [key(a, m) for g in combo for a in g]], separators=(",", ":"))
        if best is None or k < best:
            best = k
    return best


def proof_keys(path):
    keys = set()
    if not os.path.exists(path):
        return keys
    try:
        steps = json.load(open(path))
    except ValueError:
        return keys

    def walk(sts):
        for st in sts:
            if not isinstance(st, dict) or "head" not in st:
                continue
            keys.add(canon(st["head"], st["body"]))
            for k in ("chain", "sub", "subs"):
                inner = st.get(k) or []
                if isinstance(inner, dict):
                    inner = [inner]
                for x in inner:
                    walk(x if isinstance(x, list) else [x])
    walk(steps)
    return keys


def load(dump_dir, proof_dir, dump_labels=False):
    X, y, groups = [], [], []
    for fn in sorted(os.listdir(dump_dir)):
        if not fn.endswith(".tsv"):
            continue
        name = fn[:-4]
        keys = proof_keys(os.path.join(proof_dir, name + ".json"))
        seen = {}
        for line in open(os.path.join(dump_dir, fn)):
            parts = line.rstrip("\n").split("\t")
            if len(parts) != 4:
                continue
            try:
                lab = int(parts[0])
                head = json.loads(parts[1])
                body = json.loads(parts[2])
            except ValueError:
                continue
            k = canon(head, body)
            pos = 1 if ((lab and dump_labels) or k in keys) else 0
            if k in seen:   # the same clause given in several attempts counts once, positive if any row is
                i = seen[k]
                y[i] = max(y[i], pos)
                continue
            seen[k] = len(y)
            feats = [int(f) for f in parts[3].split()] if parts[3] else []
            X.append(feats)
            y.append(pos)
            groups.append(name)
    return X, np.array(y, dtype=np.float32), groups


def train(X, y, l2=1e-4, epochs=6, lr=0.5, seed=0):
    """logistic regression by Adagrad on sparse hashed counts; positives weighted to balance"""
    w = np.zeros(FD, dtype=np.float64)
    g2 = np.full(FD, 1e-8)
    b, gb2 = 0.0, 1e-8
    npos = max(1.0, float(y.sum()))
    nneg = max(1.0, float(len(y) - y.sum()))
    wp, wn = 0.5 * len(y) / npos, 0.5 * len(y) / nneg
    rng = np.random.default_rng(seed)
    idx = np.arange(len(y))
    for _ in range(epochs):
        rng.shuffle(idx)
        for i in idx:
            f = X[i]
            s = b + (w[f].sum() if f else 0.0)
            p = 1.0 / (1.0 + math.exp(-max(-30.0, min(30.0, s))))
            gr = (p - y[i]) * (wp if y[i] else wn)
            if f:
                u, c = np.unique(f, return_counts=True)
                g = gr * c + l2 * w[u]
                g2[u] += g * g
                w[u] -= lr * g / np.sqrt(g2[u])
            gb2 += gr * gr
            b -= lr * gr / math.sqrt(gb2)
    return w, b


def score(w, b, X):
    return np.array([b + (w[f].sum() if f else 0.0) for f in X])


def report(w, b, X, y):
    s = score(w, b, X)
    pred = s >= 0
    tp = int((pred & (y == 1)).sum())
    fp = int((pred & (y == 0)).sum())
    fn = int((~pred & (y == 1)).sum())
    tn = int((~pred & (y == 0)).sum())
    return {"examples": len(y), "positives": int(y.sum()), "tp": tp, "fp": fp, "fn": fn, "tn": tn,
            "recall_pos": round(tp / max(1, tp + fn), 3), "kept_neg": round(fp / max(1, fp + tn), 3)}


def main():
    a = sys.argv[1:]
    if a and a[0] == "train":
        out, dd, pd = a[1], a[2], a[3]
        l2 = float(a[a.index("--l2") + 1]) if "--l2" in a else 1e-4
        ep = int(a[a.index("--epochs") + 1]) if "--epochs" in a else 6
        X, y, _ = load(dd, pd, "--dump-labels" in a)
        w, b = train(X, y, l2=l2, epochs=ep)
        tmp = out + ".part"   # written whole, then moved into place: a reader never sees half a model
        with open(tmp, "w") as f:
            f.write(f"{b:.6f}\n")
            for i in np.nonzero(np.abs(w) > 1e-6)[0]:
                f.write(f"{int(i)} {w[i]:.6f}\n")
        os.replace(tmp, out)
        print(json.dumps(dict(report(w, b, X, y), set="train")))
        return 0
    if a and a[0] == "eval":
        mp, dd, pd = a[1], a[2], a[3]
        lines = open(mp).read().split("\n")
        b = float(lines[0])
        w = np.zeros(FD)
        for ln in lines[1:]:
            if ln.strip():
                i, v = ln.split()
                w[int(i)] = float(v)
        X, y, _ = load(dd, pd, "--dump-labels" in a)
        print(json.dumps(dict(report(w, b, X, y), set="eval")))
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
