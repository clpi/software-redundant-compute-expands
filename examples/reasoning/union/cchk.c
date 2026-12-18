/* cchk.c: a C port of check_hyp.py for native proofs, so the union's fast path can certify a native
 * proof in a millisecond instead of starting Python.
 *
 * It checks the same rules with the same tests as check_hyp.py: input steps (variants of problem
 * clauses, optionally rewritten by named problem definitions), the equality axioms of the --ep mode,
 * goal-naming definitions, reused lemmas with their own proofs, binary resolution, superposition
 * (also simultaneous), equality resolution, and hyperresolution proofs. Replayed steps ("ext",
 * "split") are not handled here: such a proof gets the verdict UNKNOWN and goes to check_hyp.py.
 *
 * Verdicts: 0 CHECKED, 1 REJECTED, 3 UNKNOWN (not handled here; the Python checker decides).
 * Anything malformed is REJECTED, as in check_hyp.py.
 *
 * build: cc -O2 -o cchk cchk.c -DCCHK_MAIN        usage: cchk PROBLEM.p PROOF.json --root ROOT
 */
#include <ctype.h>
#include <setjmp.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define V_OK 0
#define V_REJ 1
#define V_UNK 3

/* ---------- arena ---------- */
typedef struct Blk { struct Blk *next; size_t used, cap; char data[]; } Blk;
static Blk *arena;
static size_t arena_total;
static jmp_buf oom_jmp;
static int oom_set;

static void *xalloc(size_t n) {
    n = (n + 15) & ~(size_t)15;
    if (!arena || arena->used + n > arena->cap) {
        size_t cap = n > (1 << 20) ? n : (1 << 20);
        Blk *b = malloc(sizeof(Blk) + cap);
        if (!b) { if (oom_set) longjmp(oom_jmp, 2); exit(V_UNK); }
        b->next = arena; b->used = 0; b->cap = cap; arena = b;
        arena_total += cap;
        if (arena_total > ((size_t)3 << 30)) { if (oom_set) longjmp(oom_jmp, 2); exit(V_UNK); }
    }
    void *p = arena->data + arena->used;
    arena->used += n;
    return p;
}

/* ---------- symbols ---------- */
static char **syms;
static int nsyms, capsyms;
static int *symtab; static int symtab_cap;

static uint64_t hstr(const char *s, size_t n) {
    uint64_t h = 1469598103934665603ULL;
    for (size_t i = 0; i < n; i++) { h ^= (unsigned char)s[i]; h *= 1099511628211ULL; }
    return h;
}

static int intern_n(const char *s, size_t n) {
    if (symtab_cap == 0 || nsyms * 2 >= symtab_cap) {
        int nc = symtab_cap ? symtab_cap * 2 : 1024;
        int *nt = malloc(sizeof(int) * nc);
        for (int i = 0; i < nc; i++) nt[i] = -1;
        for (int i = 0; i < nsyms; i++) {
            uint64_t h = hstr(syms[i], strlen(syms[i])) & (nc - 1);
            while (nt[h] >= 0) h = (h + 1) & (nc - 1);
            nt[h] = i;
        }
        free(symtab); symtab = nt; symtab_cap = nc;
    }
    uint64_t h = hstr(s, n) & (symtab_cap - 1);
    while (symtab[h] >= 0) {
        const char *t = syms[symtab[h]];
        if (strlen(t) == n && memcmp(t, s, n) == 0) return symtab[h];
        h = (h + 1) & (symtab_cap - 1);
    }
    if (nsyms == capsyms) { capsyms = capsyms ? capsyms * 2 : 1024; syms = realloc(syms, sizeof(char *) * capsyms); }
    char *c = malloc(n + 1); memcpy(c, s, n); c[n] = 0;
    syms[nsyms] = c; symtab[h] = nsyms;
    return nsyms++;
}
static int intern(const char *s) { return intern_n(s, strlen(s)); }

static int SYM_EQ, SYM_TRUE, SYM_FALSE;

/* ---------- terms ---------- */
/* a variable has sym -1 and var = its id; renaming puts a tag in the high bits */
typedef struct Term { int sym; int n; int64_t var; struct Term *a[]; } Term;

static Term *mkvar(int64_t v) { Term *t = xalloc(sizeof(Term)); t->sym = -1; t->n = 0; t->var = v; return t; }
static Term *mkapp(int sym, int n) { Term *t = xalloc(sizeof(Term) + sizeof(Term *) * n); t->sym = sym; t->n = n; t->var = 0; return t; }
#define ISVAR(t) ((t)->sym < 0)

static int term_eq(const Term *x, const Term *y) {
    if (x == y) return 1;
    if (ISVAR(x) || ISVAR(y)) return ISVAR(x) && ISVAR(y) && x->var == y->var;
    if (x->sym != y->sym || x->n != y->n) return 0;
    for (int i = 0; i < x->n; i++) if (!term_eq(x->a[i], y->a[i])) return 0;
    return 1;
}

#define TAGSHIFT 40
static int64_t tagv(int64_t tag, int64_t v) { return (tag << TAGSHIFT) + v; }

static Term *rename_t(Term *t, int64_t tag) {
    if (ISVAR(t)) return mkvar(tagv(tag, t->var));
    if (t->n == 0) return t;
    Term *r = mkapp(t->sym, t->n);
    for (int i = 0; i < t->n; i++) r->a[i] = rename_t(t->a[i], tag);
    return r;
}

/* ---------- substitution: open-addressed map var -> term ---------- */
typedef struct { int64_t *k; Term **v; int cap, n; } Subst;
static void s_init(Subst *s) { s->cap = 64; s->n = 0; s->k = xalloc(sizeof(int64_t) * s->cap); s->v = xalloc(sizeof(Term *) * s->cap); memset(s->v, 0, sizeof(Term *) * s->cap); }
static Term *s_get(Subst *s, int64_t key) {
    uint64_t h = ((uint64_t)key * 11400714819323198485ULL) >> 20;
    for (int i = 0;; i++) {
        int j = (int)((h + i) & (s->cap - 1));
        if (!s->v[j]) return NULL;
        if (s->k[j] == key) return s->v[j];
    }
}
static void s_put(Subst *s, int64_t key, Term *val) {
    if ((s->n + 1) * 2 > s->cap) {
        Subst t; t.cap = s->cap * 2; t.n = 0; t.k = xalloc(sizeof(int64_t) * t.cap); t.v = xalloc(sizeof(Term *) * t.cap);
        memset(t.v, 0, sizeof(Term *) * t.cap);
        for (int j = 0; j < s->cap; j++) if (s->v[j]) s_put(&t, s->k[j], s->v[j]);
        *s = t;
    }
    uint64_t h = ((uint64_t)key * 11400714819323198485ULL) >> 20;
    for (int i = 0;; i++) {
        int j = (int)((h + i) & (s->cap - 1));
        if (!s->v[j]) { s->k[j] = key; s->v[j] = val; s->n++; return; }
        if (s->k[j] == key) { s->v[j] = val; return; }
    }
}

static Term *walk(Term *t, Subst *s) {
    while (ISVAR(t)) { Term *u = s_get(s, t->var); if (!u) break; t = u; }
    return t;
}
static int occurs(int64_t v, Term *t, Subst *s) {
    t = walk(t, s);
    if (ISVAR(t)) return t->var == v;
    for (int i = 0; i < t->n; i++) if (occurs(v, t->a[i], s)) return 1;
    return 0;
}
/* a work stack of pairs */
static Term **ustack; static int ucap;
static int unify(Term *a, Term *b, Subst *s) {
    int sp = 0;
    if (ucap < 2) { ucap = 1024; ustack = malloc(sizeof(Term *) * ucap); }
    ustack[sp++] = a; ustack[sp++] = b;
    while (sp) {
        Term *y = ustack[--sp], *x = ustack[--sp];
        x = walk(x, s); y = walk(y, s);
        if (term_eq(x, y)) continue;
        if (ISVAR(x)) { if (occurs(x->var, y, s)) return 0; s_put(s, x->var, y); }
        else if (ISVAR(y)) { if (occurs(y->var, x, s)) return 0; s_put(s, y->var, x); }
        else if (x->sym != y->sym || x->n != y->n) return 0;
        else {
            if (sp + 2 * x->n >= ucap) { while (sp + 2 * x->n >= ucap) ucap *= 2; ustack = realloc(ustack, sizeof(Term *) * ucap); }
            /* Python pushes zip pairs and pops from the end; order does not change the result */
            for (int i = 0; i < x->n; i++) { ustack[sp++] = x->a[i]; ustack[sp++] = y->a[i]; }
        }
    }
    return 1;
}
static Term *subst_t(Term *t, Subst *s) {
    t = walk(t, s);
    if (ISVAR(t) || t->n == 0) return t;
    Term *r = mkapp(t->sym, t->n);
    for (int i = 0; i < t->n; i++) r->a[i] = subst_t(t->a[i], s);
    return r;
}

/* one-way match: a is g with g's variables replaced */
static int inst_go(Term *x, Term *y, Subst *m) {
    if (ISVAR(y)) {
        Term *b = s_get(m, y->var);
        if (b) return term_eq(b, x);
        s_put(m, y->var, x);
        return 1;
    }
    if (ISVAR(x) || x->sym != y->sym || x->n != y->n) return 0;
    for (int i = 0; i < x->n; i++) if (!inst_go(x->a[i], y->a[i], m)) return 0;
    return 1;
}
static int instance_of(Term *a, Term *g) { Subst m; s_init(&m); return inst_go(a, g, &m); }

/* ---------- clauses ---------- */
typedef struct { Term *h; Term **b; int nb; } Clause;   /* h NULL: no head */

/* variant with a bijective variable map; maps are small arrays copied on branch */
typedef struct { int64_t *x, *y; int n, cap; } VMap;
static VMap vm_copy(const VMap *m) { VMap r; r.cap = m->cap; r.n = m->n; r.x = xalloc(sizeof(int64_t) * r.cap); r.y = xalloc(sizeof(int64_t) * r.cap); memcpy(r.x, m->x, sizeof(int64_t) * m->n); memcpy(r.y, m->y, sizeof(int64_t) * m->n); return r; }
static int vm_go(VMap *m, Term *x, Term *y) {
    if (ISVAR(x) || ISVAR(y)) {
        if (!ISVAR(x) || !ISVAR(y)) return 0;
        for (int i = 0; i < m->n; i++) {
            if (m->x[i] == x->var) return m->y[i] == y->var;
            if (m->y[i] == y->var) return 0;
        }
        if (m->n == m->cap) {
            int nc = m->cap ? m->cap * 2 : 16;
            int64_t *nx = xalloc(sizeof(int64_t) * nc), *ny = xalloc(sizeof(int64_t) * nc);
            if (m->n) { memcpy(nx, m->x, sizeof(int64_t) * m->n); memcpy(ny, m->y, sizeof(int64_t) * m->n); }
            m->x = nx; m->y = ny; m->cap = nc;
        }
        m->x[m->n] = x->var; m->y[m->n] = y->var; m->n++;
        return 1;
    }
    if (x->sym != y->sym || x->n != y->n) return 0;
    for (int i = 0; i < x->n; i++) if (!vm_go(m, x->a[i], y->a[i])) return 0;
    return 1;
}
static int dedupe(Term **b, int n, Term **out) {
    int k = 0;
    for (int i = 0; i < n; i++) {
        int dup = 0;
        for (int j = 0; j < k; j++) if (term_eq(out[j], b[i])) { dup = 1; break; }
        if (!dup) out[k++] = b[i];
    }
    return k;
}
static int body_match(VMap *m, Term **rest, int nr, Term **avail, int na, char *used) {
    if (nr == 0) return 1;
    for (int j = 0; j < na; j++) {
        if (used[j]) continue;
        VMap c = vm_copy(m);
        if (vm_go(&c, rest[0], avail[j])) {
            used[j] = 1;
            if (body_match(&c, rest + 1, nr - 1, avail, na, used)) return 1;
            used[j] = 0;
        }
    }
    return 0;
}
static int clause_variant(const Clause *c, const Clause *d) {
    Term **b1 = xalloc(sizeof(Term *) * (c->nb + 1)), **b2 = xalloc(sizeof(Term *) * (d->nb + 1));
    int n1 = dedupe(c->b, c->nb, b1), n2 = dedupe(d->b, d->nb, b2);
    if ((c->h == NULL) != (d->h == NULL) || n1 != n2) return 0;
    VMap m = {0};
    if (c->h && !vm_go(&m, c->h, d->h)) return 0;
    char *used = xalloc(n2 + 1); memset(used, 0, n2 + 1);
    return body_match(&m, b1, n1, b2, n2, used);
}

/* ---------- problem ---------- */
typedef struct { char *name; Clause c; } PClause;
static PClause *prob; static int nprob, capprob;
static int find_pc(const char *name) {
    /* later duplicates overwrite earlier ones in check_hyp.py's dict; keep the last */
    for (int i = nprob - 1; i >= 0; i--) if (strcmp(prob[i].name, name) == 0) return i;
    return -1;
}

/* lexer matching check_hyp.py's TOK */
typedef struct { char **t; int n, cap, i; } Toks;
static void tpush(Toks *T, const char *s, size_t n) {
    if (T->n == T->cap) { T->cap = T->cap ? T->cap * 2 : 4096; T->t = realloc(T->t, sizeof(char *) * T->cap); }
    char *c = malloc(n + 1); memcpy(c, s, n); c[n] = 0; T->t[T->n++] = c;
}
static int lex_file(const char *path, Toks *T) {
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    char *s = malloc(n + 1);
    if (fread(s, 1, n, f) != (size_t)n) { fclose(f); free(s); return 0; }
    s[n] = 0; fclose(f);
    long i = 0;
    while (i < n) {
        char c = s[i];
        if (isspace((unsigned char)c)) { i++; continue; }
        if (c == '%') { while (i < n && s[i] != '\n') i++; continue; }
        if (c == '/' && i + 1 < n && s[i + 1] == '*') {
            long j = i + 2;
            while (j + 1 < n && !(s[j] == '*' && s[j + 1] == '/')) j++;
            if (j + 1 >= n) { tpush(T, s + i, 1); i++; continue; }   /* unclosed: TOK falls to '.' */
            i = j + 2; continue;
        }
        if (c == '\'' || c == '"') {
            long j = i + 1;
            while (j < n && s[j] != c) { if (s[j] == '\\' && j + 1 < n) j++; j++; }
            if (j >= n) { tpush(T, s + i, 1); i++; continue; }
            tpush(T, s + i, j - i + 1); i = j + 1; continue;
        }
        if (isalnum((unsigned char)c) || c == '_' || c == '$') {
            long j = i;
            while (j < n && (isalnum((unsigned char)s[j]) || s[j] == '_' || s[j] == '$')) j++;
            tpush(T, s + i, j - i); i = j; continue;
        }
        if (c == '!' && i + 1 < n && s[i + 1] == '=') { tpush(T, s + i, 2); i += 2; continue; }
        tpush(T, s + i, 1); i++;
    }
    free(s);
    return 1;
}
static const char *tpeek(Toks *T) { return T->i < T->n ? T->t[T->i] : NULL; }
static jmp_buf parse_jmp;
static const char *ttake(Toks *T, const char *want) {
    if (T->i >= T->n) longjmp(parse_jmp, 1);
    const char *x = T->t[T->i];
    if (want && strcmp(x, want) != 0) longjmp(parse_jmp, 1);
    T->i++;
    return x;
}
typedef struct { char **name; int n, cap; } VarNames;
static Term *read_term(Toks *T, VarNames *vs) {
    const char *x = ttake(T, NULL);
    if (isupper((unsigned char)x[0]) || x[0] == '_') {
        for (int i = 0; i < vs->n; i++) if (strcmp(vs->name[i], x) == 0) return mkvar(i);
        if (vs->n == vs->cap) { vs->cap = vs->cap ? vs->cap * 2 : 16; vs->name = realloc(vs->name, sizeof(char *) * vs->cap); }
        vs->name[vs->n] = (char *)x;
        return mkvar(vs->n++);
    }
    int sym = intern(x);
    Term *args[256]; int na = 0;
    const char *p = tpeek(T);
    if (p && strcmp(p, "(") == 0) {
        ttake(T, "(");
        args[na++] = read_term(T, vs);
        while ((p = tpeek(T)) && strcmp(p, ",") == 0) {
            ttake(T, ",");
            if (na >= 256) longjmp(parse_jmp, 1);
            args[na++] = read_term(T, vs);
        }
        ttake(T, ")");
    }
    Term *t = mkapp(sym, na);
    for (int i = 0; i < na; i++) t->a[i] = args[i];
    return t;
}
static void add_pc(const char *name, Clause c) {
    int k = find_pc(name);
    if (k >= 0) { prob[k].c = c; return; }
    if (nprob == capprob) { capprob = capprob ? capprob * 2 : 256; prob = realloc(prob, sizeof(PClause) * capprob); }
    prob[nprob].name = strdup(name); prob[nprob].c = c; nprob++;
}
static int join_path(char *out, size_t cap, const char *root, const char *fn) {
    return snprintf(out, cap, "%s/%s", root, fn) < (int)cap;
}
/* returns 0 on success, 1 not CNF/Horn or unreadable (UNKNOWN: Python decides) */
static int read_problem(const char *path, const char *root, char **sel, int nsel) {
    Toks T = {0};
    if (!lex_file(path, &T)) return 1;
    if (setjmp(parse_jmp)) return 1;
    while (tpeek(&T)) {
        const char *kw = ttake(&T, NULL);
        if (strcmp(kw, "include") == 0) {
            ttake(&T, "(");
            const char *fq = ttake(&T, NULL);
            size_t fl = strlen(fq);
            if (fl < 2) return 1;
            char fn[4096]; snprintf(fn, sizeof fn, "%.*s", (int)(fl - 2), fq + 1);
            char **names = NULL; int nn = 0, has = 0;
            if (tpeek(&T) && strcmp(tpeek(&T), ",") == 0) {
                ttake(&T, ","); ttake(&T, "["); has = 1;
                while (tpeek(&T) && strcmp(tpeek(&T), "]") != 0) {
                    const char *x = ttake(&T, NULL);
                    if (strcmp(x, ",") != 0) { names = realloc(names, sizeof(char *) * (nn + 1)); names[nn++] = (char *)x; }
                }
                ttake(&T, "]");
            }
            ttake(&T, ")"); ttake(&T, ".");
            char full[8192];
            if (!join_path(full, sizeof full, root, fn)) return 1;
            jmp_buf save; memcpy(save, parse_jmp, sizeof save);
            int r = read_problem(full, root, has ? names : NULL, has ? nn : -1);
            memcpy(parse_jmp, save, sizeof save);
            if (r) return r;
            continue;
        }
        if (strcmp(kw, "cnf") != 0) return 1;
        ttake(&T, "(");
        const char *name = ttake(&T, NULL);
        ttake(&T, ","); ttake(&T, NULL); ttake(&T, ",");
        VarNames vs = {0};
        Term *lits[4096]; int neg[4096]; int nl = 0, depth = 0;
        for (;;) {
            const char *p = tpeek(&T);
            if (!p) longjmp(parse_jmp, 1);
            if (strcmp(p, "(") == 0) { depth++; ttake(&T, NULL); continue; }
            if (strcmp(p, ")") == 0) { if (depth == 0) break; depth--; ttake(&T, NULL); continue; }
            if (strcmp(p, "|") == 0) { ttake(&T, NULL); continue; }
            if (strcmp(p, ",") == 0) break;
            int ng = 0;
            if (strcmp(p, "~") == 0) { ng = 1; ttake(&T, NULL); }
            Term *a = read_term(&T, &vs);
            p = tpeek(&T);
            if (p && (strcmp(p, "=") == 0 || strcmp(p, "!=") == 0)) {
                int ne = strcmp(ttake(&T, NULL), "!=") == 0;
                Term *e = mkapp(SYM_EQ, 2); e->a[0] = a; e->a[1] = read_term(&T, &vs); a = e;
                ng = ng != ne;
            }
            if (nl >= 4096) return 1;
            lits[nl] = a; neg[nl] = ng; nl++;
        }
        int d = 0;
        while (!(tpeek(&T) && strcmp(tpeek(&T), ".") == 0 && d <= 0)) {
            const char *x = ttake(&T, NULL);
            d += strcmp(x, "(") == 0;
            d -= strcmp(x, ")") == 0;
        }
        ttake(&T, ".");
        if (nsel >= 0) {
            int in = 0;
            for (int i = 0; i < nsel; i++) if (strcmp(sel[i], name) == 0) { in = 1; break; }
            if (!in) continue;
        }
        int taut = 0;
        for (int i = 0; i < nl; i++)
            if ((lits[i]->sym == SYM_TRUE && !neg[i]) || (lits[i]->sym == SYM_FALSE && neg[i])) taut = 1;
        if (taut) continue;
        Clause c = {NULL, xalloc(sizeof(Term *) * (nl + 1)), 0};
        int heads = 0;
        for (int i = 0; i < nl; i++) {
            if (lits[i]->sym == SYM_TRUE || lits[i]->sym == SYM_FALSE) continue;
            if (!neg[i]) { heads++; c.h = lits[i]; }
            else c.b[c.nb++] = lits[i];
        }
        if (heads > 1) return 1;   /* non-Horn: check_hyp.py raises too */
        add_pc(name, c);
    }
    return 0;
}

/* ---------- JSON ---------- */
typedef enum { J_NULL, J_BOOL, J_NUM, J_STR, J_ARR, J_OBJ } JK;
typedef struct J { JK k; double num; char *str; int n; struct J **a; char **keys; char *raw; } J;
static const char *jp; static jmp_buf json_jmp;
static void jws(void) { while (*jp && isspace((unsigned char)*jp)) jp++; }
static J *jnew(JK k) { J *j = xalloc(sizeof(J)); memset(j, 0, sizeof(J)); j->k = k; return j; }
static J *jval(void);
static char *jstr(void) {
    if (*jp != '"') longjmp(json_jmp, 1);
    jp++;
    size_t cap = 32, n = 0; char *o = malloc(cap);
    while (*jp && *jp != '"') {
        char c = *jp++;
        if (c == '\\') {
            char e = *jp++;
            switch (e) {
            case 'n': c = '\n'; break; case 't': c = '\t'; break; case 'r': c = '\r'; break;
            case 'b': c = '\b'; break; case 'f': c = '\f'; break;
            case 'u': {   /* only ASCII escapes occur in these proofs; others are kept as an escape */
                unsigned v = 0;
                for (int i = 0; i < 4; i++) {
                    char h = *jp++;
                    v = v * 16 + (isdigit((unsigned char)h) ? h - '0' : (tolower((unsigned char)h) - 'a' + 10));
                }
                if (v < 128) c = (char)v; else { c = '?'; }
                break; }
            default: c = e;
            }
        }
        if (n + 2 > cap) { cap *= 2; o = realloc(o, cap); }
        o[n++] = c;
    }
    if (*jp != '"') longjmp(json_jmp, 1);
    jp++; o[n] = 0;
    char *r = xalloc(n + 1); memcpy(r, o, n + 1); free(o);
    return r;
}
static J *jval(void) {
    jws();
    const char *start = jp;
    J *j;
    if (*jp == 'n' && strncmp(jp, "null", 4) == 0) { jp += 4; j = jnew(J_NULL); }
    else if (*jp == 't' && strncmp(jp, "true", 4) == 0) { jp += 4; j = jnew(J_BOOL); j->num = 1; }
    else if (*jp == 'f' && strncmp(jp, "false", 5) == 0) { jp += 5; j = jnew(J_BOOL); j->num = 0; }
    else if (*jp == '"') { j = jnew(J_STR); j->str = jstr(); }
    else if (*jp == '-' || isdigit((unsigned char)*jp)) { char *e; j = jnew(J_NUM); j->num = strtod(jp, &e); if (e == jp) longjmp(json_jmp, 1); jp = e; }
    else if (*jp == '[') {
        jp++; j = jnew(J_ARR);
        int cap = 4; j->a = malloc(sizeof(J *) * cap);
        jws();
        if (*jp == ']') jp++;
        else for (;;) {
            if (j->n == cap) { cap *= 2; j->a = realloc(j->a, sizeof(J *) * cap); }
            j->a[j->n++] = jval(); jws();
            if (*jp == ',') { jp++; continue; }
            if (*jp == ']') { jp++; break; }
            longjmp(json_jmp, 1);
        }
    } else if (*jp == '{') {
        jp++; j = jnew(J_OBJ);
        int cap = 8; j->a = malloc(sizeof(J *) * cap); j->keys = malloc(sizeof(char *) * cap);
        jws();
        if (*jp == '}') jp++;
        else for (;;) {
            jws();
            if (j->n == cap) { cap *= 2; j->a = realloc(j->a, sizeof(J *) * cap); j->keys = realloc(j->keys, sizeof(char *) * cap); }
            char *k = jstr(); jws();
            if (*jp != ':') longjmp(json_jmp, 1);
            jp++;
            J *v = jval();
            int dup = -1;   /* a repeated key: the last one wins, as in Python's json */
            for (int i = 0; i < j->n; i++) if (strcmp(j->keys[i], k) == 0) dup = i;
            if (dup >= 0) j->a[dup] = v; else { j->keys[j->n] = k; j->a[j->n++] = v; }
            jws();
            if (*jp == ',') { jp++; continue; }
            if (*jp == '}') { jp++; break; }
            longjmp(json_jmp, 1);
        }
    } else longjmp(json_jmp, 1);
    if (j->k == J_NUM || j->k == J_STR || j->k == J_BOOL || j->k == J_NULL) {
        size_t n = jp - start; j->raw = xalloc(n + 1); memcpy(j->raw, start, n); j->raw[n] = 0;
    }
    return j;
}
static J *jget(J *o, const char *k) {
    if (!o || o->k != J_OBJ) return NULL;
    for (int i = 0; i < o->n; i++) if (strcmp(o->keys[i], k) == 0) return o->a[i];
    return NULL;
}

/* rejection carries a message; malformed input jumps out as REJECTED */
static jmp_buf bad_jmp;
static char why[512];
static void bad(void) { longjmp(bad_jmp, 1); }

/* from_json: "?N" is variable N; [f, args...] an application */
static Term *from_json(J *j) {
    if (j->k == J_STR) {
        if (j->str[0] != '?') bad();
        char *e; long v = strtol(j->str + 1, &e, 10);
        if (*e || e == j->str + 1 || v < 0 || v >= ((long)1 << 36)) bad();   /* out of range here: Python decides */
        return mkvar(v);
    }
    if (j->k != J_ARR || j->n < 1 || j->a[0]->k != J_STR) bad();
    Term *t = mkapp(intern(j->a[0]->str), j->n - 1);
    for (int i = 1; i < j->n; i++) t->a[i - 1] = from_json(j->a[i]);
    return t;
}

/* ids: Python compares dict keys; ints and strings differ, so the key is the type and text */
static const char *idkey(J *j) {
    if (!j) bad();
    if (j->k == J_ARR || j->k == J_OBJ) bad();   /* unhashable in Python: TypeError, REJECTED */
    if (j->k == J_NUM) {
        /* Python: 1 and 1.0 and True are equal keys */
        static char b[64]; snprintf(b, sizeof b, "n%.17g", j->num);
        char *r = xalloc(strlen(b) + 1); strcpy(r, b); return r;
    }
    if (j->k == J_BOOL) return j->num ? "n1" : "n0";
    if (j->k == J_NULL) return "z";
    char *r = xalloc(strlen(j->str) + 2); r[0] = 's'; strcpy(r + 1, j->str); return r;
}

typedef struct { const char **k; Clause *c; Term **atom; int n, cap; } Have;
static int have_find(Have *h, const char *k) {
    for (int i = h->n - 1; i >= 0; i--) if (strcmp(h->k[i], k) == 0) return i;
    return -1;
}
/* linear search is too slow for long proofs: index by hash */
typedef struct { int *slot; int cap; } HIdx;
static int hidx_find(HIdx *x, Have *h, const char *k) {
    if (!x->cap) return -1;
    uint64_t hh = hstr(k, strlen(k)) & (x->cap - 1);
    while (x->slot[hh] >= 0) { if (strcmp(h->k[x->slot[hh]], k) == 0) return x->slot[hh]; hh = (hh + 1) & (x->cap - 1); }
    return -1;
}
static void hidx_put(HIdx *x, Have *h, int idx) {
    if ((h->n + 1) * 2 > x->cap) {
        int nc = x->cap ? x->cap * 2 : 1024;
        int *ns = malloc(sizeof(int) * nc);
        for (int i = 0; i < nc; i++) ns[i] = -1;
        free(x->slot); x->slot = ns; x->cap = nc;
        for (int i = 0; i < h->n; i++) if (i != idx) {
            uint64_t hh = hstr(h->k[i], strlen(h->k[i])) & (nc - 1);
            while (x->slot[hh] >= 0 && strcmp(h->k[x->slot[hh]], h->k[i]) != 0) hh = (hh + 1) & (nc - 1);
            x->slot[hh] = i;
        }
    }
    uint64_t hh = hstr(h->k[idx], strlen(h->k[idx])) & (x->cap - 1);
    while (x->slot[hh] >= 0 && strcmp(h->k[x->slot[hh]], h->k[idx]) != 0) hh = (hh + 1) & (x->cap - 1);
    x->slot[hh] = idx;
}
static void have_set(Have *h, HIdx *x, const char *k, Clause c, Term *atom) {
    int i = hidx_find(x, h, k);
    if (i >= 0) { h->c[i] = c; h->atom[i] = atom; return; }
    if (h->n == h->cap) {
        h->cap = h->cap ? h->cap * 2 : 256;
        h->k = realloc(h->k, sizeof(char *) * h->cap); h->c = realloc(h->c, sizeof(Clause) * h->cap); h->atom = realloc(h->atom, sizeof(Term *) * h->cap);
    }
    h->k[h->n] = k; h->c[h->n] = c; h->atom[h->n] = atom; h->n++;
    hidx_put(x, h, h->n - 1);
}

/* ---------- problem symbols, unfold, goal naming, ep axioms ---------- */
static char *psym_mark;   /* symbol id -> occurs in the problem */
static int psym_n;        /* symbols interned when the marks were made; later ones are not problem symbols */
static void mark_syms(Term *t) {
    if (ISVAR(t)) return;
    psym_mark[t->sym] = 1;
    for (int i = 0; i < t->n; i++) mark_syms(t->a[i]);
}
static void problem_symbols(void) {
    psym_n = nsyms;
    psym_mark = calloc(nsyms + 1, 1);
    for (int i = 0; i < nprob; i++) {
        if (prob[i].c.h) mark_syms(prob[i].c.h);
        for (int k = 0; k < prob[i].c.nb; k++) mark_syms(prob[i].c.b[k]);
    }
}
static int is_psym(int s) { return s >= 0 && psym_mark && s < psym_n && psym_mark[s]; }

typedef struct { int sym, n; int64_t *vars; Term *rhs; } URule;
static URule *urules; static int nurules;
static long ubudget;
static jmp_buf unfold_jmp;
static Term *put_t(Term *t, int64_t *vars, Term **vals, int n) {
    if (ISVAR(t)) { for (int i = 0; i < n; i++) if (vars[i] == t->var) return vals[i]; return t; }
    if (t->n == 0) return t;
    Term *r = mkapp(t->sym, t->n);
    for (int i = 0; i < t->n; i++) r->a[i] = put_t(t->a[i], vars, vals, n);
    return r;
}
static Term *nf(Term *t) {
    if (--ubudget < 0) longjmp(unfold_jmp, 1);
    if (ISVAR(t)) return t;
    Term *r = t;
    if (t->n) { r = mkapp(t->sym, t->n); for (int i = 0; i < t->n; i++) r->a[i] = nf(t->a[i]); }
    for (int k = 0; k < nurules; k++)
        if (urules[k].sym == r->sym && urules[k].n == r->n)
            return nf(put_t(urules[k].rhs, urules[k].vars, r->a, r->n));
    return r;
}
static void vars_set(Term *t, int64_t *acc, int *n) {
    if (ISVAR(t)) { for (int i = 0; i < *n; i++) if (acc[i] == t->var) return; acc[(*n)++] = t->var; return; }
    for (int i = 0; i < t->n; i++) vars_set(t->a[i], acc, n);
}
static int term_size(Term *t) { int s = 1; for (int i = 0; i < t->n; i++) s += term_size(t->a[i]); return s; }
/* returns 0 and the rewritten clause, or 1 when check_hyp.py's unfold_clause returns None */
static int unfold_clause(Clause cl, J *defs, Clause *out) {
    if (!defs || defs->k != J_ARR) bad();
    nurules = 0;
    urules = xalloc(sizeof(URule) * (defs->n + 1));
    for (int i = 0; i < defs->n; i++) {
        J *d = defs->a[i];
        if (d->k != J_ARR || d->n != 2) bad();   /* "for name, side in defs" unpacks two */
        if (d->a[0]->k != J_STR) return 1;       /* cls.get of a non-string finds nothing */
        int side;
        if (d->a[1]->k == J_NUM && (d->a[1]->num == 0 || d->a[1]->num == 1)) side = (int)d->a[1]->num;
        else if (d->a[1]->k == J_BOOL) side = (int)d->a[1]->num;
        else return 1;
        int pi = find_pc(d->a[0]->str);
        if (pi < 0) return 1;
        Clause c = prob[pi].c;
        if (c.nb || !c.h || c.h->sym != SYM_EQ) return 1;
        Term *lhs = c.h->a[side], *rhs = c.h->a[1 - side];
        if (ISVAR(lhs)) return 1;
        for (int k = 0; k < lhs->n; k++) if (!ISVAR(lhs->a[k])) return 1;
        for (int k = 0; k < lhs->n; k++) for (int m = k + 1; m < lhs->n; m++) if (lhs->a[k]->var == lhs->a[m]->var) return 1;
        int64_t rv[1024]; int nrv = 0;
        if (term_size(rhs) > 1024) return 1;
        vars_set(rhs, rv, &nrv);
        for (int k = 0; k < nrv; k++) {
            int in = 0;
            for (int m = 0; m < lhs->n; m++) if (lhs->a[m]->var == rv[k]) in = 1;
            if (!in) return 1;
        }
        for (int k = 0; k < nurules; k++) if (urules[k].sym == lhs->sym && urules[k].n == lhs->n) return 1;
        URule u = {lhs->sym, lhs->n, xalloc(sizeof(int64_t) * (lhs->n + 1)), rhs};
        for (int k = 0; k < lhs->n; k++) u.vars[k] = lhs->a[k]->var;
        urules[nurules++] = u;
    }
    ubudget = 200000;
    if (setjmp(unfold_jmp)) return 1;
    out->h = NULL;
    if (cl.h) { Term *a = cl.h; Term *r = mkapp(a->sym, a->n); for (int k = 0; k < a->n; k++) r->a[k] = nf(a->a[k]); out->h = r; if (a->n == 0) out->h = a; }
    out->nb = cl.nb; out->b = xalloc(sizeof(Term *) * (cl.nb + 1));
    for (int i = 0; i < cl.nb; i++) {
        Term *a = cl.b[i];
        if (a->n == 0) { out->b[i] = a; continue; }
        Term *r = mkapp(a->sym, a->n);
        for (int k = 0; k < a->n; k++) r->a[k] = nf(a->a[k]);
        out->b[i] = r;
    }
    return 0;
}

typedef struct { int *c; Term **t; int n, cap; } TgtDefs;   /* $tgtcK constant symbol -> named term */
static int starts(const char *s, const char *p) { return strncmp(s, p, strlen(p)) == 0; }
static int tgt_ok(Term *t, long k, TgtDefs *td) {
    if (ISVAR(t)) return 0;
    const char *nm = syms[t->sym];
    if (starts(nm, "$tgtc")) {
        char *e; long j = strtol(nm + 5, &e, 10);
        if (*e || e == nm + 5) return 0;
        if (!(j < k && t->n == 0)) return 0;
        for (int i = 0; i < td->n; i++) if (td->c[i] == t->sym) return 1;
        return 0;
    }
    if (!is_psym(t->sym)) return 0;
    for (int i = 0; i < t->n; i++) if (!tgt_ok(t->a[i], k, td)) return 0;
    return 1;
}
static const char *tgt_def(const char *name, Clause cl, TgtDefs *td) {
    const char *num = name + 5;
    char *e; long k = strtol(num, &e, 10);
    /* Python int() also takes spaces, a sign and underscores; such names never occur, so they are refused */
    if (*e || e == num) return "bad goal-naming step name";
    char cn[64]; snprintf(cn, sizeof cn, "$tgtc%ld", k);
    int c = intern(cn);
    if (cl.nb || !cl.h || cl.h->sym != SYM_EQ || cl.h->n != 2) return "a goal-naming step must be a unit equation";
    Term *lhs = NULL;
    Term *cc = cl.h->a[1], *cl0 = cl.h->a[0];
    if (!ISVAR(cc) && cc->sym == c && cc->n == 0) lhs = cl0;
    else if (!ISVAR(cl0) && cl0->sym == c && cl0->n == 0) lhs = cc;
    if (!lhs) return "a goal-naming step must have the constant on one side";
    if (is_psym(c)) return "the constant occurs in the problem";
    if (!tgt_ok(lhs, k, td) || lhs->n == 0) return "the named term must be a ground compound term over problem symbols and earlier names";
    for (int i = 0; i < td->n; i++) if (td->c[i] == c) { if (!term_eq(td->t[i], lhs)) return "named twice"; return NULL; }
    if (td->n == td->cap) { td->cap = td->cap ? td->cap * 2 : 16; td->c = realloc(td->c, sizeof(int) * td->cap); td->t = realloc(td->t, sizeof(Term *) * td->cap); }
    td->c[td->n] = c; td->t[td->n] = lhs; td->n++;
    return NULL;
}

static int ep_cong(Term *l, Term *r, Term *e) {
    if (ISVAR(l) || ISVAR(r) || l->sym != r->sym || l->n != r->n || l->n < 1) return 0;
    for (int i = 0; i < l->n; i++) if (!ISVAR(l->a[i]) || !ISVAR(r->a[i])) return 0;
    for (int i = 0; i < l->n; i++) for (int j = i + 1; j < l->n; j++) if (l->a[i]->var == l->a[j]->var) return 0;
    int nd = 0, d = -1;
    for (int i = 0; i < l->n; i++) if (l->a[i]->var != r->a[i]->var) { nd++; d = i; }
    if (nd != 1) return 0;
    if (!term_eq(l->a[d], e->a[0]) || !term_eq(r->a[d], e->a[1])) return 0;
    for (int i = 0; i < l->n; i++) if (term_eq(l->a[i], e->a[1])) return 0;
    if (term_eq(e->a[0], e->a[1])) return 0;
    return 1;
}
static const char *ep_axiom(Clause cl) {
    Term *h = cl.h;
    if (!h || (h->sym == SYM_EQ && h->n != 2)) return "not an equality axiom";
    for (int i = 0; i < cl.nb; i++) if (cl.b[i]->sym == SYM_EQ && cl.b[i]->n != 2) return "not an equality axiom";
#define V(t) ISVAR(t)
    if (h->sym == SYM_EQ && V(h->a[0]) && term_eq(h->a[0], h->a[1]) && cl.nb == 0) return NULL;
    if (h->sym == SYM_EQ && cl.nb == 1 && cl.b[0]->sym == SYM_EQ && V(h->a[0]) && V(h->a[1]) && V(cl.b[0]->a[0]) && V(cl.b[0]->a[1]))
        if (term_eq(h->a[0], cl.b[0]->a[1]) && term_eq(h->a[1], cl.b[0]->a[0]) && !term_eq(h->a[0], h->a[1])) return NULL;
    if (h->sym == SYM_EQ && cl.nb == 2 && cl.b[0]->sym == SYM_EQ && cl.b[1]->sym == SYM_EQ) {
        Term *x = cl.b[0]->a[0], *y = cl.b[0]->a[1], *z = cl.b[1]->a[1];
        if (V(x) && V(y) && V(z) && !term_eq(x, y) && !term_eq(x, z) && !term_eq(y, z) && term_eq(cl.b[1]->a[0], y) && term_eq(h->a[0], x) && term_eq(h->a[1], z)) return NULL;
    }
    if (h->sym == SYM_EQ && cl.nb == 1 && cl.b[0]->sym == SYM_EQ && ep_cong(h->a[0], h->a[1], cl.b[0])) return NULL;
    if (h->sym != SYM_EQ && cl.nb == 2 && cl.b[1]->sym == SYM_EQ && ep_cong(cl.b[0], h, cl.b[1])) return NULL;
#undef V
    return "not an equality axiom";
}

/* ---------- the checker ---------- */
static Clause json_clause(J *st) {
    J *h = jget(st, "head"), *b = jget(st, "body");
    if (!h || !b || b->k != J_ARR) bad();   /* KeyError / TypeError in Python */
    Clause c = {h->k == J_NULL ? NULL : from_json(h), xalloc(sizeof(Term *) * (b->n + 1)), b->n};
    for (int i = 0; i < b->n; i++) c.b[i] = from_json(b->a[i]);
    return c;
}
static int jint(J *j, long *out) {
    if (!j) bad();
    if (j->k == J_BOOL) { *out = (long)j->num; return 1; }
    if (j->k != J_NUM || j->num != (double)(long)j->num) bad();
    if (strpbrk(j->raw, ".eE")) bad();   /* a float: Python's indexing raises TypeError */
    *out = (long)j->num;
    return 1;
}
static Term *put_path(Term *t, J *path, int depth, Term *x) {
    if (depth == path->n) return x;
    long q; jint(path->a[depth], &q);
    Term *r = mkapp(t->sym, t->n);
    memcpy(r->a, t->a, sizeof(Term *) * t->n);
    r->a[q] = put_path(t->a[q], path, depth + 1, x);
    return r;
}
static Term *rall(Term *t, Term *u, Term *v) {
    if (term_eq(t, u)) return v;
    if (ISVAR(t)) return t;
    if (t->n == 0) return t;
    Term *r = mkapp(t->sym, t->n);
    for (int i = 0; i < t->n; i++) r->a[i] = rall(t->a[i], u, v);
    return r;
}
static Term *mkeq(Term *a, Term *b) { Term *e = mkapp(SYM_EQ, 2); e->a[0] = a; e->a[1] = b; return e; }

static int check_steps(J *steps, TgtDefs *td, int depth, Clause *last);

#define REJ(...) do { snprintf(why, sizeof why, __VA_ARGS__); return V_REJ; } while (0)

static int check_steps(J *steps, TgtDefs *td, int depth, Clause *last) {
    if (steps->k != J_ARR) bad();
    Have hv = {0}; HIdx hx = {0};
    for (int n = 0; n < steps->n; n++) {
        J *st = steps->a[n];
        if (st->k != J_OBJ) bad();
        Clause cl = json_clause(st);
        J *rule = jget(st, "rule"), *input = jget(st, "input");
        const char *rs = rule && rule->k == J_STR ? rule->str : NULL;
        if (rs && (strcmp(rs, "ext") == 0 || strcmp(rs, "split") == 0 || strcmp(rs, "chain") == 0)) { snprintf(why, sizeof why, "replayed step"); return V_UNK; }
        if (input && input->k != J_STR) bad();   /* .startswith on a non-string */
        const char *in = input ? input->str : NULL;
        if (in && starts(in, "$lem_") && find_pc(in) < 0) {
            J *sub = jget(st, "lemma_proof");
            if (!sub || sub->k != J_ARR || sub->n == 0 || depth > 0) REJ("step %d: a lemma needs its proof", n);
            for (int i = 0; i < sub->n; i++) {
                J *x = jget(sub->a[i], "input");
                if (sub->a[i]->k != J_OBJ) bad();
                const char *xs = NULL; char tmp[64];
                if (x && x->k == J_STR) xs = x->str;
                else if (x) { snprintf(tmp, sizeof tmp, "%s", x->raw ? x->raw : ""); xs = tmp; }   /* str(x) */
                if (xs && (starts(xs, "$tgt_") || starts(xs, "$lem_") || starts(xs, "$ep_"))) REJ("step %d: a lemma proof may cite only problem clauses", n);
            }
            TgtDefs td2 = {0}; Clause lc;
            int r = check_steps(sub, &td2, depth + 1, &lc);
            if (r == V_UNK) return V_UNK;
            if (r != V_OK) { char w[512]; snprintf(w, sizeof w, "%s", why); REJ("step %d: lemma proof: %s", n, w); }
            if (!clause_variant(&cl, &lc)) REJ("step %d: the lemma is not what its proof proves", n);
        } else if (in && starts(in, "$ep_") && find_pc(in) < 0) {
            const char *w = ep_axiom(cl);
            if (w) REJ("step %d: %s", n, w);
        } else if (in && starts(in, "$tgt_") && find_pc(in) < 0) {
            const char *w = tgt_def(in, cl, td);
            if (w) REJ("step %d: %s", n, w);
        } else if (input) {
            int pi = find_pc(in);
            Clause src; int have_src = pi >= 0;
            if (have_src) src = prob[pi].c;
            J *uf = jget(st, "unfold");
            if (have_src && uf) { if (unfold_clause(src, uf, &src)) have_src = 0; }
            if (!have_src || !clause_variant(&cl, &src)) REJ("step %d: not a variant of problem clause %s", n, in);
        } else if (rs && strcmp(rs, "sup") == 0) {
            J *fr = jget(st, "from"), *dj = jget(st, "dir"), *path = jget(st, "path");
            if (!fr || fr->k != J_ARR || fr->n != 3 || !dj || !path) bad();
            int fi = hidx_find(&hx, &hv, idkey(fr->a[0])), ii = hidx_find(&hx, &hv, idkey(fr->a[1]));
            long slot; jint(fr->a[2], &slot);
            if (fi < 0 || ii < 0) REJ("step %d: a premise is not established earlier", n);
            Clause F = hv.c[fi], I = hv.c[ii];
            long d = -1;
            if ((dj->k == J_NUM && !strpbrk(dj->raw, ".eE")) || dj->k == J_BOOL) { if (dj->num == 0) d = 0; else if (dj->num == 1) d = 1; }
            if (!F.h || F.h->sym != SYM_EQ || d < 0) REJ("step %d: the first premise has no equation head", n);
            if (F.h->n != 2) bad();
            Term *lhs = F.h->a[d], *rhs = F.h->a[1 - d];
            Term *target = NULL;
            if (slot == -1) target = I.h; else if (slot >= 0 && slot < I.nb) target = I.b[slot];
            if (path->k != J_ARR) bad();
            if (!target || path->n == 0) REJ("step %d: no such literal or position", n);
            Term *sub = target;
            for (int q = 0; q < path->n; q++) { long p; jint(path->a[q], &p); if (p < 0) { snprintf(why, sizeof why, "negative path"); return V_UNK; } }
            for (int q = 0; q < path->n; q++) {
                long p; jint(path->a[q], &p);
                if (ISVAR(sub)) REJ("step %d: no such position", n);
                long idx = 1 + p;   /* sub[1 + q]: index into the tuple (name, args...) */
                long len = 1 + sub->n;
                if (idx < 0) idx += len;
                if (idx < 0 || idx >= len) REJ("step %d: no such position", n);
                if (idx == 0) bad();   /* the name string: indexing it gives a str, later a TypeError */
                sub = sub->a[idx - 1];
            }
            if (ISVAR(sub)) REJ("step %d: superposition into a variable", n);
            Subst s; s_init(&s);
            Term *rl = rename_t(lhs, 2), *rsub = rename_t(sub, 3);
            if (!unify(rl, rsub, &s)) REJ("step %d: the equation side and the subterm do not unify", n);
            Term *newlit = put_path(rename_t(target, 3), path, 0, rename_t(rhs, 2));
            Clause res;
            res.h = slot == -1 ? subst_t(newlit, &s) : (I.h ? subst_t(rename_t(I.h, 3), &s) : NULL);
            res.nb = I.nb + F.nb; res.b = xalloc(sizeof(Term *) * (res.nb + 1));
            long sl = slot;
            for (int q = 0; q < I.nb; q++) res.b[q] = subst_t(q == sl && slot != -1 ? newlit : rename_t(I.b[q], 3), &s);
            for (int q = 0; q < F.nb; q++) res.b[I.nb + q] = subst_t(rename_t(F.b[q], 2), &s);
            J *sim = jget(st, "sim");
            int simv = sim && !(sim->k == J_NULL || ((sim->k == J_BOOL || sim->k == J_NUM) && sim->num == 0) || (sim->k == J_STR && !sim->str[0]) || ((sim->k == J_ARR || sim->k == J_OBJ) && sim->n == 0));
            if (simv) {
                Term *u = subst_t(rsub, &s), *v = subst_t(rename_t(rhs, 2), &s);
                if (res.h) res.h = rall(res.h, u, v);
                for (int q = 0; q < I.nb; q++) res.b[q] = rall(res.b[q], u, v);
            }
            if (!clause_variant(&cl, &res)) REJ("step %d: not a variant of the superposition", n);
        } else if (rs && strcmp(rs, "eqres") == 0) {
            J *fr = jget(st, "from");
            if (!fr || fr->k != J_ARR || fr->n != 2) bad();
            int ci = hidx_find(&hx, &hv, idkey(fr->a[0]));
            long k; jint(fr->a[1], &k);
            if (ci < 0) REJ("step %d: a premise is not established earlier", n);
            Clause C = hv.c[ci];
            if (!(0 <= k && k < C.nb) || C.b[k]->sym != SYM_EQ) REJ("step %d: no negative equation there", n);
            if (C.b[k]->n != 2) bad();
            Subst s; s_init(&s);
            if (!unify(C.b[k]->a[0], C.b[k]->a[1], &s)) REJ("step %d: the sides do not unify", n);
            Clause res = {C.h ? subst_t(C.h, &s) : NULL, xalloc(sizeof(Term *) * (C.nb + 1)), 0};
            for (int q = 0; q < C.nb; q++) if (q != k) res.b[res.nb++] = subst_t(C.b[q], &s);
            if (!clause_variant(&cl, &res)) REJ("step %d: not a variant of the equality resolvent", n);
        } else {
            J *fr = jget(st, "from");
            if (!fr || fr->k != J_ARR || fr->n != 3) bad();
            int ii = hidx_find(&hx, &hv, idkey(fr->a[0])), ji = hidx_find(&hx, &hv, idkey(fr->a[1]));
            long k; jint(fr->a[2], &k);
            if (ii < 0 || ji < 0) REJ("step %d: a premise is not established earlier", n);
            Clause A = hv.c[ii], B = hv.c[ji];
            if (!A.h || !(0 <= k && k < B.nb)) REJ("step %d: no such head or body literal", n);
            int good = 0;
            Term *cands[2] = {A.h, NULL};
            if (A.h->sym == SYM_EQ) { if (A.h->n != 2) bad(); cands[1] = mkeq(A.h->a[1], A.h->a[0]); }
            for (int c = 0; c < 2 && cands[c] && !good; c++) {
                Subst s; s_init(&s);
                if (!unify(rename_t(cands[c], 3), rename_t(B.b[k], 4), &s)) continue;
                Clause res = {B.h ? subst_t(rename_t(B.h, 4), &s) : NULL, xalloc(sizeof(Term *) * (B.nb + A.nb + 1)), 0};
                for (int q = 0; q < B.nb; q++) if (q != k) res.b[res.nb++] = subst_t(rename_t(B.b[q], 4), &s);
                for (int q = 0; q < A.nb; q++) res.b[res.nb++] = subst_t(rename_t(A.b[q], 3), &s);
                if (clause_variant(&cl, &res)) good = 1;
            }
            if (!good) REJ("step %d: not a variant of the resolvent of the head and the body literal", n);
        }
        J *id = jget(st, "id");
        have_set(&hv, &hx, idkey(id), cl, NULL);
        if (last) *last = cl;
    }
    if (steps->n == 0) bad();   /* steps[-1] on an empty list: IndexError */
    return V_OK;
}

static int check_hyper(J *steps) {
    Have hv = {0}; HIdx hx = {0};
    for (int n = 0; n < steps->n; n++) {
        J *st = steps->a[n];
        if (st->k != J_OBJ) bad();
        J *rule = jget(st, "rule");
        if (!rule) bad();
        if (rule->k != J_STR) { if (rule->k == J_ARR || rule->k == J_OBJ) bad(); REJ("step %d: no clause", n); }
        int pi = find_pc(rule->str);
        if (pi < 0) REJ("step %d: no clause %s", n, rule->str);
        Clause rc = prob[pi].c;
        J *uf = jget(st, "unfold");
        if (uf && unfold_clause(rc, uf, &rc)) REJ("step %d: no clause %s", n, rule->str);
        J *par = jget(st, "parents");
        if (!par || par->k != J_ARR) bad();
        int *pidx = xalloc(sizeof(int) * (par->n + 1));
        for (int i = 0; i < par->n; i++) {
            pidx[i] = hidx_find(&hx, &hv, idkey(par->a[i]));
            if (pidx[i] < 0) REJ("step %d: a parent is not established earlier", n);
        }
        if (par->n != rc.nb) REJ("step %d: %d parents for %d body literals of %s", n, par->n, rc.nb, rule->str);
        Subst s; s_init(&s);
        for (int k = 0; k < rc.nb; k++)
            if (!unify(rename_t(rc.b[k], 1), rename_t(hv.atom[pidx[k]], 10 + k), &s)) REJ("step %d: body literal %d of %s does not unify with its parent", n, k, rule->str);
        int lastp = n == steps->n - 1;
        J *aj = jget(st, "atom");
        if (!aj) bad();
        if (aj->k == J_NULL) {
            if (rc.h || !lastp) REJ("step %d: an empty conclusion needs a clause without a head, as the last step", n);
            return V_OK;
        }
        if (!rc.h) REJ("step %d: %s has no head", n, rule->str);
        Term *atom = from_json(aj);
        if (!instance_of(atom, subst_t(rename_t(rc.h, 1), &s))) REJ("step %d: atom is not an instance of the head of %s under the unifier", n, rule->str);
        J *id = jget(st, "id");
        have_set(&hv, &hx, idkey(id), (Clause){0}, atom);
    }
    REJ("no empty conclusion");
}

/* check a proof file against a problem: V_OK, V_REJ or V_UNK; the message goes to msg */
int cchk_check(const char *probpath, const char *proofpath, const char *root, char *msg, size_t msgn) {
    if (!SYM_EQ) { SYM_EQ = intern("="); SYM_TRUE = intern("$true"); SYM_FALSE = intern("$false"); }
    nprob = 0;
    if (read_problem(probpath, root, NULL, -1)) { snprintf(msg, msgn, "problem not read here"); return V_UNK; }
    FILE *f = fopen(proofpath, "rb");
    if (!f) { snprintf(msg, msgn, "no proof file"); return V_UNK; }
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    char *s = malloc(n + 1);
    if (fread(s, 1, n, f) != (size_t)n) { fclose(f); free(s); snprintf(msg, msgn, "proof unreadable"); return V_UNK; }
    s[n] = 0; fclose(f);
    oom_set = 1;
    if (setjmp(oom_jmp)) { snprintf(msg, msgn, "out of memory here"); return V_UNK; }
    if (setjmp(json_jmp)) { snprintf(msg, msgn, "proof is not JSON this checker reads"); return V_UNK; }
    jp = s;
    J *root_j = jval();
    jws();
    if (*jp) { snprintf(msg, msgn, "trailing data"); return V_UNK; }
    free(s);
    if (setjmp(bad_jmp)) { snprintf(msg, msgn, "REJECTED: malformed proof"); return V_REJ; }
    problem_symbols();
    int r;
    if (root_j->k != J_ARR) bad();
    if (root_j->n && root_j->a[0]->k == J_OBJ && (jget(root_j->a[0], "input") || jget(root_j->a[0], "from"))) {
        TgtDefs td = {0}; Clause last;
        r = check_steps(root_j, &td, 0, &last);
        if (r == V_OK && !(last.h == NULL && last.nb == 0)) { snprintf(why, sizeof why, "the last clause is not empty"); r = V_REJ; }
    } else {
        if (root_j->n && root_j->a[0]->k != J_OBJ) bad();
        r = check_hyper(root_j);
    }
    if (r == V_OK) snprintf(msg, msgn, "CHECKED");
    else if (r == V_REJ) snprintf(msg, msgn, "REJECTED: %s", why);
    else snprintf(msg, msgn, "UNKNOWN: %s", why);
    return r;
}

#ifdef CCHK_MAIN
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: cchk PROBLEM.p PROOF.json --root ROOT\n"); return 2; }
    const char *root = NULL;
    for (int i = 3; i + 1 < argc; i++) if (strcmp(argv[i], "--root") == 0) root = argv[i + 1];
    char rb[4096];
    if (!root) {   /* as check_hyp.py: three directories up from the problem */
        snprintf(rb, sizeof rb, "%s", argv[1]);
        for (int k = 0; k < 3; k++) { char *p = strrchr(rb, '/'); if (p) *p = 0; else { strcpy(rb, "."); break; } }
        root = rb;
    }
    char msg[700];
    int r = cchk_check(argv[1], argv[2], root, msg, sizeof msg);
    puts(msg);
    return r;
}
#endif
