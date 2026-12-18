#!/usr/bin/env python3
"""Auto-circuitization of finite-domain idol-lib functions.

For each function in MANIFEST the source of truth is the compiled Idol code:
an Idol harness (the home's own unit plus a loop over the declared domain)
is compiled by the pinned Idol compiler through its C route and run, giving
the function's exact table on every domain point. The table is synthesized
into one shared, hash-consed store of decision (mux) nodes, exactly as
Automata.lean's `synth` (top variable n-1, reduced, hash-consed). A memo keyed
by the full sub-table content returns an existing node without recursing
(sound by Part B: the key determines the value). Each output bit's node is
then evaluated on every domain point by an independent evaluator and compared
with the Idol table: zero mismatches is an exhaustive equivalence check over
the declared domain. Points outside the declared domain (when its size is not
a power of two) are completed with 0 and carry no claim.

Usage:
  circuitize.py tables <idol-lib> <idol> <out-dir>   run the Idol harnesses
  circuitize.py build <out-dir> <idol-lib> [learned.json]   synthesize, check, measure;
      with learned.json (from automata.py) also circuitize each learned automaton into the same store
"""
import hashlib, json, os, random, subprocess, sys, tempfile

# id, home unit, call template, domain per argument [lo, hi), output kind
MANIFEST = [
    ("toml:bare", "toml/toml.id", "bare({0})", [(0, 256)], "bool"),
    ("toml:tokchar", "toml/toml.id", "tokchar({0})", [(0, 256)], "bool"),
    ("json:hv", "json/json.id", "hv({0})", [(0, 256)], "int"),
    ("base64:codeof", "base64/base64.id", "codeof(base .. plus, {0})", [(0, 64)], "int"),
    ("base64:standard", "base64/base64.id", "standard[{0}]", [(0, 128)], "int"),
    ("base64:safe", "base64/base64.id", "safe[{0}]", [(0, 128)], "int"),
    ("crc32:tab", "crc32/crc32.id", "tab[{0} + 1]", [(0, 256)], "int"),
    ("md5:shift", "md5/md5.id", "shift({0})", [(0, 64)], "int"),
    ("md5:slot", "md5/md5.id", "slot({0})", [(0, 64)], "int"),
    ("sha1:step", "sha1/sha1.id", "step({0})", [(0, 80)], "int"),
    ("toml:leap", "toml/toml.id", "leap({0})", [(0, 16384)], "bool"),
    ("date:leap", "date/date.id", "leap({0})", [(0, 16384)], "bool"),
    ("toml:mlen", "toml/toml.id", "mlen({0}, {1})", [(0, 2048), (1, 13)], "int"),
    ("date:monthlen", "date/date.id", "monthlen({0}, {1})", [(0, 2048), (1, 13)], "int"),
    ("date:weekday", "date/date.id", "weekday({0})", [(0, 65536)], "int"),
    ("qoi:wrap", "qoi/qoi.id", "wrap({0})", [(-256, 256)], "int"),
    ("qoi:dist", "qoi/qoi.id", "dist({0})", [(-256, 256)], "int"),
]


def bits_for(n):
    return max(0, (n - 1).bit_length())


def harness(call, dom):
    names = ["qa", "qb", "qc"][: len(dom)]
    lines, ind = [], ""
    for nm, (lo, hi) in zip(names, dom):
        lines += [f"{ind}{nm} = {lo}", f"{ind}while {nm} < {hi}"]
        ind += "    "
    lines.append(ind + "print(" + call.format(*names) + ")")
    for nm in reversed(names):
        lines.append(ind + f"{nm} = {nm} + 1")
        ind = ind[:-4]
    return "\n".join(lines) + "\n"


def run_tables(lib, idol, out):
    os.makedirs(out, exist_ok=True)
    rec = []
    for fid, unit, call, dom, kind in MANIFEST:
        with tempfile.TemporaryDirectory() as w:
            src = open(os.path.join(lib, unit)).read()
            h = harness(call, dom)
            open(os.path.join(w, "u.id"), "w").write(src + "\n" + h)
            c = subprocess.run([idol, "dump-c", "u.id"], cwd=w, capture_output=True, text=True)
            if c.returncode:
                raise SystemExit(f"{fid}: dump-c failed: {c.stderr[-400:]}")
            open(os.path.join(w, "u.c"), "w").write(c.stdout)
            subprocess.run(["cc", "-O2", "-w", "-o", "u", "u.c", "-lm"], cwd=w, check=True,
                           capture_output=True)
            runs = [subprocess.run(["./u"], cwd=w, capture_output=True, text=True, check=True).stdout
                    for _ in range(2)]
        assert runs[0] == runs[1], f"{fid}: two runs differ"
        vals = runs[0].split()
        n = 1
        for lo, hi in dom:
            n *= hi - lo
        assert len(vals) == n, f"{fid}: {len(vals)} values for {n} points"
        tab = []
        for v in vals:
            if kind == "bool":
                assert v in ("true", "false"), (fid, v)
                tab.append(1 if v == "true" else 0)
            else:
                tab.append(int(v))
        name = fid.replace(":", "_")
        json.dump({"id": fid, "unit": unit, "call": call, "domain": dom, "kind": kind,
                   "harness": h, "values": tab}, open(os.path.join(out, name + ".json"), "w"))
        rec.append({"id": fid, "points": n, "transcript_sha256": hashlib.sha256(runs[0].encode()).hexdigest(),
                    "harness_sha256": hashlib.sha256(h.encode()).hexdigest()})
        print(f"table {fid}: {n} points, sha {rec[-1]['transcript_sha256'][:12]}", flush=True)
    with open(os.path.join(out, "tables.jsonl"), "w") as f:
        for r in rec:
            f.write(json.dumps(r, sort_keys=True) + "\n")


# ---------------- the shared store (mirrors Automata.lean Part C) ----------------

class Store:
    def __init__(self, mutant=None):
        self.nodes = []        # ("L", b) or ("M", v, lo, hi)
        self.index = {}        # node -> id (hash-consing)
        self.memo = {}         # sub-table content -> id (Part B memo)
        self.mutant = mutant
        self.mk_calls = 0      # hash-cons lookups
        self.memo_hits = 0
        self.leaves_visited = 0
        self.cells = 0         # table cells hashed for memo lookups (the memo's real cost)

    def mk(self, node):
        self.mk_calls += 1
        key = node
        if self.mutant == "key-without-var" and node[0] == "M":
            key = ("M", None, node[2], node[3])
        i = self.index.get(key)
        if i is not None:
            return i
        self.nodes.append(node)
        self.index[key] = len(self.nodes) - 1
        return len(self.nodes) - 1

    def mk_mux(self, v, lo, hi):
        if lo == hi and self.mutant != "no-reduce":
            return lo
        if self.mutant == "swap-children":
            lo, hi = hi, lo
        return self.mk(("M", v, lo, hi))

    def synth(self, bits, sub):
        """sub: tuple of 0/1 of length 2**bits, index = assignment of variables < bits."""
        key = sub if self.mutant != "short-memo-key" else sub[:8]
        self.cells += len(key)
        if key in self.memo:
            self.memo_hits += 1
            return self.memo[key]
        if bits == 0:
            self.leaves_visited += 1
            r = self.mk(("L", sub[0]))
        else:
            half = len(sub) // 2
            lo = self.synth(bits - 1, sub[:half])
            hi = self.synth(bits - 1, sub[half:])
            r = self.mk_mux(bits - 1, lo, hi)
        self.memo[key] = r
        return r

    def reach(self, roots):
        seen, todo = set(), list(roots)
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            if self.nodes[i][0] == "M":
                todo += [self.nodes[i][2], self.nodes[i][3]]
        return seen

    def ev(self, i, x):
        """Independent iterative evaluator; x is the input index (bit j = variable j)."""
        while True:
            n = self.nodes[i]
            if n[0] == "L":
                return n[1]
            _, v, lo, hi = n
            i = hi if (x >> v) & 1 else lo

    def merkle(self):
        """Order-free name of every node: hash of its structure."""
        out = []
        for n in self.nodes:
            if n[0] == "L":
                h = hashlib.sha256(f"L{n[1]}".encode()).hexdigest()
            else:
                h = hashlib.sha256(f"M{n[1]}:{out[n[2]]}:{out[n[3]]}".encode()).hexdigest()
            out.append(h)
        return out


def encode(t):
    """Table of ints -> (width, unsigned two's complement codes)."""
    if not t:
        raise SystemExit("encode: empty table (a domain or automaton with no points)")
    lo, hi = min(t), max(t)
    if lo >= 0:
        w = max(1, hi.bit_length())
    else:
        w = max(hi.bit_length(), (-lo - 1).bit_length()) + 1
    return w, [v & ((1 << w) - 1) for v in t]


def layout(dom):
    """Input index -> point index, for every in-domain point (low argument in low bits)."""
    ks = [bits_for(hi - lo) for lo, hi in dom]
    pts = []
    sizes = [hi - lo for lo, hi in dom]
    total = 1
    for s in sizes:
        total *= s
    for p in range(total):
        rem, idx, shift = p, 0, 0
        # harness order: first argument is the outer loop
        coords = []
        for s in reversed(sizes):
            coords.append(rem % s)
            rem //= s
        coords = list(reversed(coords))
        for c, k in zip(coords, ks):
            idx |= c << shift
            shift += k
        pts.append(idx)
    return sum(ks), pts


def load(out):
    fs = []
    for fid, *_ in MANIFEST:
        fs.append(json.load(open(os.path.join(out, fid.replace(":", "_") + ".json"))))
    return fs


def prepare(f):
    nbits, pts = layout(f["domain"])
    w, codes = encode(f["values"])
    bitsub = []
    for b in range(w):
        full = [0] * (1 << nbits)
        for p, idx in enumerate(pts):
            full[idx] = (codes[p] >> b) & 1
        bitsub.append(tuple(full))
    return nbits, pts, w, codes, bitsub


def admit(store, f, prep):
    nbits, pts, w, codes, bitsub = prep
    return [store.synth(nbits, bitsub[b]) for b in range(w)]


def check(store, roots, prep):
    nbits, pts, w, codes, _ = prep
    bad = 0
    for p, idx in enumerate(pts):
        got = 0
        for b, r in enumerate(roots):
            got |= store.ev(r, idx) << b
        if got != codes[p]:
            bad += 1
    return bad


def history_order(lib):
    keyed = []
    for fid, unit, call, dom, kind in MANIFEST:
        name = call.split("(")[0].split("[")[0]
        pat = f"{name} = (" if "(" in call.split("[")[0] else f"{name} = "
        r = subprocess.run(["git", "-C", lib, "log", "--reverse", "--format=%ct", "-S", pat, "--", unit],
                           capture_output=True, text=True, check=True).stdout.split()
        keyed.append((int(r[0]) if r else 0, fid))
    return [fid for _, fid in sorted(keyed)]


def build(out, lib=None):
    fs = {f["id"]: f for f in load(out)}
    preps = {k: prepare(f) for k, f in fs.items()}
    ids = [m[0] for m in MANIFEST]
    orders = {}
    if lib:
        orders["history"] = history_order(lib)
    else:
        orders["history"] = ids
    orders["reverse"] = list(reversed(orders["history"]))
    for seed in (1, 2, 3):
        o = list(orders["history"]); random.Random(seed).shuffle(o); orders[f"shuffle{seed}"] = o

    lines, summary = [], {}
    final = {}
    for oname, order in orders.items():
        st = Store()
        reach = set()
        tot_scratch_mk = 0
        tot_scratch_leaves = 0
        tot_scratch_cells = 0
        steps = []
        for k, fid in enumerate(order):
            before = (len(st.nodes), st.mk_calls, st.memo_hits, st.leaves_visited, st.cells)
            roots = admit(st, fs[fid], preps[fid])
            bad = check(st, roots, preps[fid])
            assert bad == 0, (oname, fid, bad)
            mk = st.merkle()
            new_reach = reach | {(fid, b, mk[r]) for b, r in enumerate(roots)}
            assert reach <= new_reach
            reach = new_reach
            # scratch: rebuild a fresh store for everything admitted so far
            sc = Store()
            for g in order[: k + 1]:
                admit(sc, fs[g], preps[g])
            assert sorted(sc.merkle()) == sorted(mk), "scratch store differs from incremental"
            tot_scratch_mk += sc.mk_calls
            tot_scratch_leaves += sc.leaves_visited
            tot_scratch_cells += sc.cells
            steps.append({"order": oname, "step": k + 1, "id": fid, "bits": len(roots),
                          "inputs": preps[fid][0], "points": len(preps[fid][1]),
                          "new_nodes": len(st.nodes) - before[0], "mk_calls": st.mk_calls - before[1],
                          "memo_hits": st.memo_hits - before[2], "leaves": st.leaves_visited - before[3],
                          "cells": st.cells - before[4], "own_nodes": len(st.reach(roots)),
                          "reused_nodes": len(st.reach(roots)) - (len(st.nodes) - before[0]),
                          "scratch_cells": sc.cells,
                          "store_nodes": len(st.nodes), "scratch_mk_calls": sc.mk_calls,
                          "check_points": len(preps[fid][1]), "mismatches": bad, "reach": len(reach)})
        counters = (st.mk_calls, st.memo_hits, st.leaves_visited, st.cells)
        mk = st.merkle()
        final[oname] = {"nodes": len(st.nodes), "merkle_set": hashlib.sha256("\n".join(sorted(mk)).encode()).hexdigest(),
                        "roots": {fid: [mk[r] for r in admit(st, fs[fid], preps[fid])] for fid in ids}}
        summary[oname] = {"order": order, "store_nodes": len(st.nodes), "incremental_mk_calls": counters[0],
                          "memo_hits": counters[1], "leaves_visited": counters[2], "cells": counters[3],
                          "scratch_cells_total": tot_scratch_cells,
                          "scratch_mk_calls_total": tot_scratch_mk, "scratch_leaves_total": tot_scratch_leaves,
                          "merkle_set": final[oname]["merkle_set"]}
        lines += steps
    # order independence of the final store and of every function's roots
    ref = final["history"]
    for o, v in final.items():
        assert v["merkle_set"] == ref["merkle_set"] and v["nodes"] == ref["nodes"], o
        assert v["roots"] == ref["roots"], o
    return fs, preps, lines, summary, ref


def controls(fs, preps):
    """Controls on real data and planted mutants of the engine."""
    res = []
    ids = [m[0] for m in MANIFEST]
    # C-a: a one-bit perturbation of one Idol value is caught by the check, exactly once
    fid = "json:hv"
    st = Store(); roots = admit(st, fs[fid], preps[fid])
    nbits, pts, w, codes, bs = preps[fid]
    pert = list(codes); pert[0x41] ^= 1
    bad = sum(1 for p, idx in enumerate(pts)
              if sum(st.ev(r, idx) << b for b, r in enumerate(roots)) != pert[p])
    res.append({"control": "perturbed-idol-value", "id": fid, "mismatches": bad, "expect": 1, "ok": bad == 1})
    # mutants: each must make at least one exhaustive check fail
    for m in ("swap-children", "short-memo-key", "key-without-var"):
        st = Store(mutant=m); worst = 0; where = None
        for fid in ids:
            roots = admit(st, fs[fid], preps[fid])
            b = check(st, roots, preps[fid])
            if b > worst:
                worst, where = b, fid
        res.append({"control": f"mutant:{m}", "max_mismatches": worst, "at": where, "ok": worst > 0})
    # no-reduce keeps meaning but grows the store (reduction is an optimization, not a soundness need)
    st = Store(mutant="no-reduce"); bad = 0
    for fid in ids:
        roots = admit(st, fs[fid], preps[fid]); bad += check(st, roots, preps[fid])
    st2 = Store()
    for fid in ids:
        admit(st2, fs[fid], preps[fid])
    res.append({"control": "no-reduce", "mismatches": bad, "nodes": len(st.nodes), "reduced_nodes": len(st2.nodes),
                "ok": bad == 0 and len(st.nodes) > len(st2.nodes)})
    return res


def sequential(fs, preps, order, learned):
    """Circuitize each learned automaton (next state over byte and state, and its output)
    into the store that already holds the idol-lib functions; exhaustive over its finite table."""
    st = Store()
    func_nodes = set()
    for fid in order:
        func_nodes |= st.reach(admit(st, fs[fid], preps[fid]))
    rows = []
    for nm in sorted(learned):
        d = learned[nm]
        n = len(d["out"])
        nxt = {"id": f"auto:{nm}:next", "domain": [(0, n), (0, 256)],
               "values": [d["trans"][q][a] for q in range(n) for a in range(256)]}
        acc = {"id": f"auto:{nm}:out", "domain": [(0, n)], "values": list(d["out"])}
        res = {"automaton": nm, "states": n}
        for part, f in (("next", nxt), ("out", acc)):
            # byte in the low variables, state above: reverse the harness order for layout
            g = dict(f)
            if part == "next":
                g = {"id": f["id"], "domain": [(0, 256), (0, n)],
                     "values": [d["trans"][q][a] for a in range(256) for q in range(n)]}
            prep = prepare(g)
            before = len(st.nodes)
            roots = admit(st, g, prep)
            bad = check(st, roots, prep)
            own = st.reach(roots)
            fresh = Store(); fr = admit(fresh, g, prep)
            res[part] = {"inputs": prep[0], "bits": len(roots), "points": len(prep[1]), "mismatches": bad,
                         "own_nodes": len(own), "new_nodes": len(st.nodes) - before,
                         "shared_with_idol_functions": len(own & func_nodes),
                         "alone_nodes": len(fresh.reach(fr))}
        rows.append(res)
    return rows


def main():
    if sys.argv[1] == "tables":
        run_tables(sys.argv[2], sys.argv[3], sys.argv[4])
        return
    out = sys.argv[2]
    lib = sys.argv[3] if len(sys.argv) > 3 else None
    fs, preps, lines, summary, ref = build(out, lib)
    ctl = controls(fs, preps)
    seq = []
    if len(sys.argv) > 4:
        seq = sequential(fs, preps, summary["history"]["order"], json.load(open(sys.argv[4])))
        for r in seq:
            print("sequential", json.dumps(r, sort_keys=True))
    with open(os.path.join(out, "circuit-steps.jsonl"), "w") as f:
        for l in lines:
            f.write(json.dumps(l, sort_keys=True) + "\n")
    json.dump({"orders": summary, "controls": ctl, "sequential": seq, "final_nodes": ref["nodes"],
               "final_merkle_set": ref["merkle_set"]}, open(os.path.join(out, "circuit-summary.json"), "w"),
              indent=1, sort_keys=True)
    # the face on the one log: node edges and denotation edges, functions then automata
    items = [(fid, fs[fid], preps[fid], "circuit:exhaustive") for fid in summary["history"]["order"]]
    if len(sys.argv) > 4:
        learned = json.load(open(sys.argv[4]))
        for nm in sorted(learned):
            d = learned[nm]; n = len(d["out"])
            g = {"id": f"auto:{nm}:next", "domain": [(0, 256), (0, n)],
                 "values": [d["trans"][q][a] for a in range(256) for q in range(n)]}
            h = {"id": f"auto:{nm}:out", "domain": [(0, n)], "values": list(d["out"])}
            items += [(g["id"], g, prepare(g), "circuit:exhaustive-of-automaton"),
                      (h["id"], h, prepare(h), "circuit:exhaustive-of-automaton")]
    st = Store()
    with open(os.path.join(out, "face-circuit.jsonl"), "w") as f:
        seen = 0
        for fid, g, prep, color in items:
            roots = admit(st, g, prep)
            mk = st.merkle()
            for i in range(seen, len(st.nodes)):
                n = st.nodes[i]
                e = {"edge": "leaf", "id": mk[i], "value": n[1]} if n[0] == "L" else \
                    {"edge": "mux", "id": mk[i], "var": n[1], "lo": mk[n[2]], "hi": mk[n[3]]}
                e.update({"color": "circuit", "level": "bit"})
                f.write(json.dumps(e, sort_keys=True) + "\n")
            seen = len(st.nodes)
            for b, r in enumerate(roots):
                f.write(json.dumps({"edge": "denotes", "fn": fid, "bit": b, "node": mk[r],
                                    "color": color, "level": "bit",
                                    "domain": g["domain"], "points": len(prep[1])},
                                   sort_keys=True) + "\n")
    ok = all(c["ok"] for c in ctl) and all(r[p]["mismatches"] == 0 for r in seq for p in ("next", "out"))
    for o, s in summary.items():
        print(f"{o}: nodes {s['store_nodes']} mk {s['incremental_mk_calls']} memo_hits {s['memo_hits']} "
              f"cells {s['cells']} | scratch mk {s['scratch_mk_calls_total']} cells {s['scratch_cells_total']}")
    for c in ctl:
        print("control", json.dumps(c, sort_keys=True))
    print("CIRCUITS", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
