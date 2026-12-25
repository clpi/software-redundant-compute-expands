set -u
root=$(unset CDPATH; cd -- "$(dirname -- "$0")/.." && pwd)
cd "$root" || exit 2
base=gate/spec-census.tsv
policy="existing files may only go down; new files must be zero in indent, tab, name, gap and at (an @ magic word or @( stage); word, delimiter and call stay open for new files until the native compiler admits SPEC selection, lists and tables"
usage() { echo "usage: sh gate/spec-census.sh [check|write|scan FILE...|selftest]" >&2; exit 2; }
prog='
    function emit(f) { printf "%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n", f, ind, tab, wrd, nam, del, gap, cal, at }
    function reset() { at=0; ind=0; tab=0; wrd=0; nam=0; del=0; gap=0; cal=0; depth=0; prev=0; first=1 }
    BEGIN {
        split("if else elseif match for while until repeat loop break continue", w, " ")
        for (i in w) banned[w[i]] = 1
        split("i8 i16 i32 i64 u8 u16 u32 u64 f64", p, " ")
        for (i in p) prim[p[i]] = 1
        file = ""
    }
    FNR == 1 { if (file != "") emit(file); file = FILENAME; reset() }
    {
        line = $0; sub(/\r$/, "", line)
        if (depth == 0) {
            lead = match(line, /[^ ]/) ? RSTART - 1 : length(line)
            rest = substr(line, lead + 1)
            if (rest != "" && substr(rest, 1, 1) != "#") {
                if (substr(rest, 1, 1) == "\t" || lead % 4 != 0) ind++
                else {
                    d = lead / 4
                    if ((first && d > 0) || d > prev + 1) ind++
                    prev = d
                }
                first = 0
            }
        }
        n = length(line); i = 1; intext = 0
        while (i <= n) {
            c = substr(line, i, 1)
            if (intext) {
                if (c == "\\") { i += 2; continue }
                if (c == "\"") intext = 0
                i++; continue
            }
            if (c == "\"") { intext = 1; i++; continue }
            if (c == "#") break
            if (c == "\t") { tab++; i++; continue }
            if (c == "(") { depth++; i++; continue }
            if (c == ")") { if (depth > 0) depth--; i++; continue }
            if (c == "@") {
                before = (i > 1) ? substr(line, i - 1, 1) : ""
                after = substr(line, i + 1, 1)
                if (before !~ /[A-Za-z0-9_)]/ && after ~ /[A-Za-z_(]/) at++
                i++; continue
            }
            if (c == "[" || c == "]" || c == "{" || c == "}" || c == ";") { del++; i++; continue }
            if (c == ":" || c == ".") {
                if (c == "." && substr(line, i + 1, 1) == ".") { i += 2; continue }
                before = (i > 1) ? substr(line, i - 1, 1) : ""
                after = substr(line, i + 1, 1)
                leading = (substr(line, 1, i - 1) ~ /^ *$/)
                if (c == ":" && leading) { if (after == " " || after == "") gap++ }
                else if (before == " " || after == " " || (after == "" && depth == 0)) gap++
                i++; continue
            }
            if (c ~ /[A-Za-z_]/) {
                j = i
                while (j <= n && substr(line, j, 1) ~ /[A-Za-z0-9_]/) j++
                tok = substr(line, i, j - i)
                if (tok in banned) wrd++
                else if (tok ~ /[A-Z_]/ || (tok ~ /[0-9]/ && !(tok in prim))) nam++
                if (substr(line, j, 1) == "(") cal++
                i = j; continue
            }
            if (c ~ /[0-9]/) {
                while (i <= n && substr(line, i, 1) ~ /[0-9]/) i++
                if (substr(line, i, 1) == "." && substr(line, i + 1, 1) ~ /[0-9]/) {
                    i++; while (i <= n && substr(line, i, 1) ~ /[0-9]/) i++
                }
                continue
            }
            i++
        }
    }
    END { if (file != "") emit(file) }
'
scan() { awk "$prog" "$@"; }
current() { git ls-files -z '*.id' | xargs -0 -r awk "$prog" | sort; }
total() { awk -F'\t' '{for(k=2;k<=9;k++) s[k]+=$k} END {printf "indent %d, tab %d, word %d, name %d, delimiter %d, gap %d, call %d, at %d over %d files\n", s[2],s[3],s[4],s[5],s[6],s[7],s[8],s[9],NR}'; }
case "${1:-check}" in
    scan) shift; [ "$#" -gt 0 ] || usage; scan "$@" ;;
    write)
        current >"$base.new" && mv "$base.new" "$base"
        echo "spec-census: wrote $base: $(total <"$base")" ;;
    check)
        [ -f "$base" ] || { echo "spec-census: FAIL no $base (run: sh gate/spec-census.sh write)"; exit 1; }
        current >"${TMPDIR:-/tmp}/spec-census.$$"
        awk -F'\t' -v OFS='\t' '
            NR == FNR { for (k = 2; k <= 9; k++) b[$1, k] = $k; seen[$1] = 1; next }
            {
                for (k = 2; k <= 9; k++) {
                    if (!($1 in seen) && (k in open)) continue
                    limit = ($1 in seen) ? b[$1, k] : 0
                    if ($k > limit) { printf "spec-census: FAIL %s %s %d > %d\n", $1, name[k], $k, limit; bad++ }
                    if ($k < limit) lower++
                }
            }
            BEGIN { split("x indent tab word name delimiter gap call at", name, " "); open[4] = 1; open[6] = 1; open[8] = 1 }
            END { if (bad) { printf "spec-census: FAIL %d count(s) above the frozen baseline; new files must count zero\n", bad; exit 1 }
                  if (lower) printf "spec-census: %d count(s) went down; run: sh gate/spec-census.sh write\n", lower }
        ' "$base" "${TMPDIR:-/tmp}/spec-census.$$"
        st=$?
        echo "spec-census: now $(total <"${TMPDIR:-/tmp}/spec-census.$$")"
        echo "spec-census: rule: $policy"
        rm -f "${TMPDIR:-/tmp}/spec-census.$$"
        [ "$st" = 0 ] && echo "spec-census: PASS"
        exit "$st" ;;
    selftest)
        t=$(mktemp -d "${TMPDIR:-/tmp}/spec-census-test.XXXXXX") || exit 2
        trap 'rm -rf "$t"' EXIT
        printf '%s\n' 'offset origin:i64 stride:i64 index:i64 = origin+stride*index' 'mark n:i64 =' '    n:print' '    n' '' 'main:i64 =' '    relocate = (4000:mark):offset 8' '    # if while [ ] ; f(x)' '    "if [x]; f(y)":print' '    (1..3):print' '    0' >"$t/good.id"
        expect() {
            printf '%b' "$2" >"$t/case.id"
            got=$(scan "$t/case.id" | cut -f2-9)
            [ "$got" = "$3" ] || { echo "spec-census: FAIL control $1: got [$got] want [$3]"; exit 1; }
            echo "ok control $1"
        }
        got=$(scan "$t/good.id" | cut -f2-9)
        [ "$got" = "$(printf '0\t0\t0\t0\t0\t0\t0\t0')" ] || { echo "spec-census: FAIL canonical specimen counted [$got]"; exit 1; }
        echo "ok canonical specimen counts zero"
        expect indent 'a =\n  b\n' "$(printf '1\t0\t0\t0\t0\t0\t0\t0')"
        expect jump 'a =\n        b\n' "$(printf '1\t0\t0\t0\t0\t0\t0\t0')"
        expect tab 'a =\n\tb\n' "$(printf '1\t1\t0\t0\t0\t0\t0\t0')"
        expect word 'a = if b\n' "$(printf '0\t0\t1\t0\t0\t0\t0\t0')"
        expect name 'fooBar = big_one + x2\n' "$(printf '0\t0\t0\t3\t0\t0\t0\t0')"
        expect delimiter 'a = [1]\n' "$(printf '0\t0\t0\t0\t2\t0\t0\t0')"
        expect gap 'a: i64 = b . c\n' "$(printf '0\t0\t0\t0\t0\t2\t0\t0')"
        expect call 'a = f(b)\n' "$(printf '0\t0\t0\t0\t0\t0\t1\t0')"
        expect at 'x = @comp.dialect + y@world\n--- @export\nz = @(1)\n' "$(printf '0\t0\t0\t0\t0\t0\t0\t3')"
        expect continuation 'a = b\n    :c\n' "$(printf '0\t0\t0\t0\t0\t0\t0\t0')"
        for spec in SPEC.md docs/spec/SPEC.md; do
            [ -f "$spec" ] || continue
            mkdir -p "$t/fence"
            awk -v d="$t/fence" '/^```id/ { f = 1; n++; next } /^```/ { f = 0 } f { print > (d "/" n ".id") }' "$spec"
            for x in "$t"/fence/*.id; do
                [ -f "$x" ] || continue
                got=$(scan "$x" | cut -f2-9)
                [ "$got" = "$(printf '0\t0\t0\t0\t0\t0\t0\t0')" ] || { echo "spec-census: FAIL $spec example $(basename "$x" .id) counted [$got]"; exit 1; }
            done
            echo "ok every id example in $spec counts zero"
        done
        echo "spec-census: selftest PASS" ;;
    *) usage ;;
esac
