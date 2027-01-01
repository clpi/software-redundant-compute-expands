"""TPTP FOF/CNF reader shared by fof2cnf.py and check_fof.py.

Formulas are tuples: ('atom', name, args), ('eq', s, t), ('true',), ('false',), ('not', f),
('and', [f...]), ('or', [f...]), ('imp', a, b), ('iff', a, b), ('xor', a, b), ('nand', a, b), ('nor', a, b),
('all', [vars], f), ('ex', [vars], f). Terms: ('var', name) or ('fn', name, args).
read(path, root) -> [(name, role, formula)] with includes expanded (and their name selections applied);
a cnf(...) entry becomes its universal closure.
"""
import os
import re

_TOK = re.compile(r"""\s*(?:
    (?P<sq>'(?:[^'\\]|\\.)*')|(?P<dq>"(?:[^"\\]|\\.)*")|
    (?P<op><~>|<=>|=>|<=|~\||~&|!=|[(),\[\]:!?~&|=.])|
    (?P<w>\$\$?[A-Za-z0-9_]+|[A-Za-z_][A-Za-z0-9_]*|[+-]?[0-9]+(?:\.[0-9]+)?(?:/[0-9]+)?))""", re.X)


def _strip_comments(s):
    out, i, n = [], 0, len(s)
    while i < n:
        c = s[i]
        if c in "'\"":
            j = i + 1
            while j < n and s[j] != c:
                j += 2 if s[j] == "\\" else 1
            out.append(s[i:j + 1]); i = j + 1
        elif c == "%":
            j = s.find("\n", i); i = n if j < 0 else j
        elif s.startswith("/*", i):
            j = s.find("*/", i + 2); i = n if j < 0 else j + 2
        else:
            out.append(c); i += 1
    return "".join(out)


def tokens(s):
    s = _strip_comments(s); pos, out = 0, []
    while True:
        m = _TOK.match(s, pos)
        if not m or m.end() == pos:
            if s[pos:].strip():
                raise SyntaxError("cannot read near: " + s[pos:pos + 40])
            return out
        pos = m.end(); out.append(m.group(m.lastgroup))


class _P:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def eat(self, x=None):
        v = self.peek()
        if x is not None and v != x:
            raise SyntaxError(f"expected {x!r}, found {v!r}")
        self.i += 1
        return v

    def term(self):
        w = self.eat()
        if w == "_":                      # each anonymous variable is its own variable
            self.anon = getattr(self, "anon", 0) + 1
            return ("var", f"_#{self.anon}")   # '#' can't appear in a TPTP variable, so this never meets a written one
        if w[0].isupper() or w[0] == "_":
            return ("var", w)
        args = []
        if self.peek() == "(":
            self.eat("("); args.append(self.term())
            while self.peek() == ",":
                self.eat(","); args.append(self.term())
            self.eat(")")
        return ("fn", w, args)

    def unit(self):
        v = self.peek()
        if v == "(":
            self.eat("("); f = self.formula(); self.eat(")"); return f
        if v == "~":
            self.eat("~"); return ("not", self.unit())
        if v in ("!", "?"):
            self.eat(); self.eat("["); vs = [self.eat()]
            while self.peek() == ",":
                self.eat(","); vs.append(self.eat())
            self.eat("]"); self.eat(":")
            return ("all" if v == "!" else "ex", vs, self.unit())
        t = self.term()
        if self.peek() in ("=", "!="):
            op = self.eat(); s = self.term()
            return ("eq", t, s) if op == "=" else ("not", ("eq", t, s))
        if t[0] == "var":
            raise SyntaxError("variable as a formula")
        if t[1] == "$true" and not t[2]:
            return ("true",)
        if t[1] == "$false" and not t[2]:
            return ("false",)
        return ("atom", t[1], t[2])

    def formula(self):
        f = self.unit(); v = self.peek()
        if v in ("&", "|"):
            fs = [f]
            while self.peek() == v:
                self.eat(); fs.append(self.unit())
            return ("and" if v == "&" else "or", fs)
        bin_ = {"=>": "imp", "<=>": "iff", "<~>": "xor", "~&": "nand", "~|": "nor"}
        if v in bin_:
            self.eat(); return (bin_[v], f, self.unit())
        if v == "<=":
            self.eat(); g = self.unit(); return ("imp", g, f)
        return f


def _free(f, bound=frozenset()):
    k = f[0]
    if k in ("atom",):
        return set().union(*[_tfree(a) for a in f[2]]) - bound if f[2] else set()
    if k == "eq":
        return (_tfree(f[1]) | _tfree(f[2])) - bound
    if k in ("true", "false"):
        return set()
    if k == "not":
        return _free(f[1], bound)
    if k in ("and", "or"):
        return set().union(*[_free(g, bound) for g in f[1]])
    if k in ("all", "ex"):
        return _free(f[2], bound | set(f[1]))
    return _free(f[1], bound) | _free(f[2], bound)


def _tfree(t):
    if t[0] == "var":
        return {t[1]}
    return set().union(*[_tfree(a) for a in t[2]]) if t[2] else set()


MAX_DEPTH, MAX_FILES = 64, 2000   # include chains deeper than this, or more files read in all, are refused


def read(path, root, select=None, _state=None):
    """_state: (active include chain of real paths, [files read so far]); a cycle or a runaway chain raises"""
    chain, count = _state if _state else ((), [0])
    real = os.path.realpath(path)
    if real in chain:
        raise SyntaxError("include cycle: " + path)
    if len(chain) > MAX_DEPTH:            # chain holds the problem and the includes above this file
        raise SyntaxError("includes nest deeper than %d" % MAX_DEPTH)
    count[0] += _state is not None        # the problem itself is not an included file
    if count[0] > MAX_FILES:
        raise SyntaxError("more than %d included files" % MAX_FILES)
    chain = chain + (real,)
    with open(path) as fh:
        txt = fh.read()
    toks = tokens(txt); p = _P(toks); out = []
    while p.peek() is not None:
        kw = p.eat()
        if kw == "include":
            p.eat("("); fn = p.eat(); sel = None
            if p.peek() == ",":
                p.eat(","); p.eat("["); sel = set()
                while p.peek() != "]":
                    w = p.eat()
                    if w != ",":
                        sel.add(w)
                p.eat("]")
            p.eat(")"); p.eat(".")
            inc = os.path.realpath(os.path.join(root, fn.strip("'")))
            if os.path.commonpath([inc, os.path.realpath(root)]) != os.path.realpath(root):
                raise SyntaxError("include outside the root: " + fn)
            got = read(inc, root, None, (chain, count))
            out += got if sel is None else [e for e in got if e[0] in sel]   # a selection covers nested includes too
            continue
        if kw not in ("fof", "cnf"):
            raise SyntaxError("unsupported entry " + kw)
        p.eat("("); name = p.eat(); p.eat(","); role = p.eat(); p.eat(",")
        f = p.formula()
        if p.peek() not in (",", ")"):   # a formula never continues past its parse: refuse rather than cut it short
            raise SyntaxError(f"formula {name} does not end where it should: {p.peek()!r}")
        depth = 0
        while not (depth == 0 and p.peek() == ")"):   # annotations: skipped
            w = p.eat()
            depth += {"(": 1, "[": 1, ")": -1, "]": -1}.get(w, 0)
        p.eat(")"); p.eat(".")
        if kw == "cnf" or _free(f):
            fv = sorted(_free(f))
            if fv:
                f = ("all", fv, f)
        if select is None or name in select:
            out.append((name, role, f))
    return out
