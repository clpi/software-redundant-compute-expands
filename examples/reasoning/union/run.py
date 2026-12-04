"""Run portfolio.py on every problem of a list, one problem at a time (each uses three cores).

usage: run.py PROBLEM_LIST ROOT OUT.jsonl [--limit S] [--proof-dir DIR] [portfolio options]
Appends one JSON line per problem and skips problems already in OUT, so it can be resumed.
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    lst, root, out = sys.argv[1:4]
    rest = sys.argv[4:]
    if "--proof-json" in rest:
        sys.exit("run.py: use --proof-dir DIR (one proof file per problem), not --proof-json")
    pdir = None
    if "--proof-dir" in rest:
        k = rest.index("--proof-dir")
        pdir = rest[k + 1]
        rest = rest[:k] + rest[k + 2:]
        os.makedirs(pdir, exist_ok=True)
    done = set()
    if os.path.exists(out):
        for line in open(out):
            try:
                done.add(json.loads(line)["problem_rel"])
            except (ValueError, KeyError):   # a line cut off by an interrupted run: that problem runs again
                pass
    probs = [p.strip() for p in open(lst) if p.strip()]
    if os.path.exists(out) and os.path.getsize(out) and not open(out, "rb").read().endswith(b"\n"):
        open(out, "a").write("\n")   # end a cut-off line so the next record starts on its own
    with open(out, "a") as fo:
        for k, p in enumerate(probs):
            if p in done:
                continue
            extra = []
            if pdir:
                extra = ["--proof-json", os.path.join(pdir, p.replace("/", "__") + ".json")]
            r = subprocess.run([sys.executable, os.path.join(HERE, "portfolio.py"), os.path.join(root, p), root] + rest + extra,
                               capture_output=True, text=True)
            try:
                rec = json.loads(r.stdout.strip().splitlines()[-1])
            except (IndexError, ValueError):
                rec = {"status": "Error", "stderr": r.stderr[-500:]}
            rec["problem_rel"] = p
            fo.write(json.dumps(rec) + "\n")
            fo.flush()
            done.add(p)
            print(f"{k + 1}/{len(probs)} {p} {rec.get('status')} {rec.get('winner')} {rec.get('wall')}", flush=True)


if __name__ == "__main__":
    main()
