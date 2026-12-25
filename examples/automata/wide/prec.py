"""Check that Idol parses integer expressions exactly as Python does once binary ~ is ^.

  python3 -I prec.py IDOL OUT/prec.txt

For every ordered pair of the ten binary integer operators, `a op1 b op2 c` is compiled and run;
its value must equal Python's value of the same text (with ^ for binary ~) and the table of which
side binds tighter is written out. Also checks comparison vs bitwise and unary binding.
"""
import itertools, os, subprocess, sys, tempfile

OPS = ["+", "-", "*", "//", "%", "<<", ">>", "&", "|", "~"]
A, B, C = 1000003, 7, 3
EXTRA = ["6 & 3 == 2", "1 | 2 == 3", "~5 & 3", "-7 // 2", "-7 % 4", "-3 << 1", "1 + 2 < 4 & 1"]


def py(text):
    return eval(text.replace(" ~ ", " ^ "))  # inputs are literal arithmetic built here


def main(idol, out):
    exprs = [f"{A} {o1} {B} {o2} {C}" for o1, o2 in itertools.product(OPS, OPS)] + EXTRA
    with tempfile.TemporaryDirectory() as w:
        # print through a typed function so the value is an i64 (see the note in the report)
        src = "id = (x: i64)\n    x\n" + "\n".join(f"print(id({e}))" if "==" not in e and "<" not in e.replace("<<", "")
                                                    else f"print({e})" for e in exprs) + "\n"
        open(os.path.join(w, "p.id"), "w").write(src)
        c = subprocess.run([idol, "dump-c", "p.id"], cwd=w, capture_output=True, text=True, check=True)
        open(os.path.join(w, "p.c"), "w").write(c.stdout)
        subprocess.run(["cc", "-O0", "-w", "-o", "p", "p.c", "-lm"], cwd=w, check=True)
        got = subprocess.run(["./p"], cwd=w, capture_output=True, text=True, check=True).stdout.split()
    bad = []
    lines = []
    for e, v in zip(exprs, got):
        want = py(e)
        want = ("true" if want else "false") if isinstance(want, bool) else str(want)
        ok = v == want
        if not ok:
            bad.append(e)
        lines.append(f"{'ok ' if ok else 'BAD'} {e} = {v} (python {want})")
    lines.append(f"{len(exprs) - len(bad)}/{len(exprs)} agree")
    open(out, "w").write("\n".join(lines) + "\n")
    print(lines[-1])
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main(*sys.argv[1:3])
