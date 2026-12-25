"""Re-prove the stored floor circuits against freshly derived ones, deterministically.

  python3 -I verify.py FLOOR_DIR OUT

FLOOR_DIR holds the floor circuits floor.py chose (committed under receipts/floor). OUT is a
fresh wide.py output (OUT/aig). Every floor circuit must be proved equal, by our own SAT miter,
to the circuit derived from the Idol source in this run, and must be no larger than it.
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from floor import prove_equal, header  # noqa: E402


def main(floor_dir, out):
    rows, ok = [], True
    for name in sorted(os.listdir(os.path.join(out, "aig"))):
        if not name.endswith(".aig"):
            continue
        ours, fl = os.path.join(out, "aig", name), os.path.join(floor_dir, name)
        a, b = header(ours)[4], header(fl)[4]
        proved = prove_equal(ours, fl)
        good = proved and b <= a
        ok &= good
        rows.append({"circuit": name[:-4], "derived_ands": a, "floor_ands": b, "proved": proved})
        print(f"{name[:-4]}: derived {a}, floor {b}, proved equal {proved}", flush=True)
    with open(os.path.join(out, "floor_verify.jsonl"), "w") as fh:
        for r in rows:
            fh.write(json.dumps(r, sort_keys=True) + "\n")
    print("FLOOR", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main(*sys.argv[1:3])
