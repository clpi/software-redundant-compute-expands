"""Observer: check an Idol file against idol-compiler SPEC.md surface rules (outside text and comments).

  python3 -I spec_check.py FILE [WORDLIST]
"""
import re, sys
CONTROL = {"if", "else", "elseif", "match", "for", "while", "until", "repeat", "loop", "break", "continue"}
NUMERIC = {"i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f64"}
path = sys.argv[1]
words = set(w.strip().lower() for w in open(sys.argv[2])) if len(sys.argv) > 2 else None
bad, names = [], set()
prev = 0
for n, raw in enumerate(open(path).read().split("\n"), 1):
    code = re.sub(r'"(?:[^"\\]|\\.)*"', '""', raw)
    code = code.split("#", 1)[0]
    if "\t" in raw: bad.append((n, "tab"))
    if code.strip():
        ind = len(code) - len(code.lstrip(" "))
        if ind % 4 or ind // 4 > prev + 1: bad.append((n, f"indent {ind}"))
        prev = ind // 4
    for ch in "{}[];@": 
        if ch in code: bad.append((n, f"symbol {ch}"))
    if re.search(r"[a-z0-9_)]\(", code): bad.append((n, "adjacent call"))
    if "()" in code.replace(" ", ""): bad.append((n, "empty parentheses"))
    for t in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", code):
        if t in CONTROL: bad.append((n, f"control word {t}"))
        elif t not in NUMERIC and not re.fullmatch(r"[a-z]+", t): bad.append((n, f"name {t}"))
        else: names.add(t)
for n, why in bad: print(f"{path}:{n}: {why}")
if words is not None:
    odd = sorted(t for t in names if t not in words and t not in NUMERIC and len(t) > 1)
    print("names not in the word list:", " ".join(odd) if odd else "none")
print("SPEC CHECK", "PASS" if not bad else f"FAIL ({len(bad)})")
sys.exit(1 if bad else 0)
