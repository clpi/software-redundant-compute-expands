/* hyper: positive unit hyperresolution for Horn CNF with function symbols and no equality.

   Every derived clause is a positive unit (an atom, possibly with variables). A given-clause loop
   picks units by weight with an age turn every few picks; a picked unit becomes active and is
   resolved against every body literal of every rule, the other body literals taking active units.
   New units are dropped when an existing unit subsumes them, and they remove the existing units
   they subsume. A rule without a head (a negated conjecture) that fires is a refutation.
   Positive hyperresolution is refutation complete for Horn clauses, and the loop is fair, so on an
   unsatisfiable input it finds a refutation given time; it never answers Satisfiable.

   Terms are hash-consed. Unification is structure sharing over banks (one per clause copy) with an
   occurs check. Discrimination trees give candidate units for subsumption and unification.

   Usage: hyper PROBLEM.p [--root DIR] [--limit SECONDS] [--proof-json FILE]
   Prints "% SZS status Unsatisfiable|GaveUp|Timeout for NAME", then counts. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <ctype.h>

static void die(const char *m) { fprintf(stderr, "hyper: %s\n", m); exit(2); }
static void *xmalloc(size_t n) { void *p = malloc(n ? n : 1); if (!p) die("out of memory"); return p; }
static void *xrealloc(void *p, size_t n) { p = realloc(p, n ? n : 1); if (!p) die("out of memory"); return p; }
static double now_s(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec / 1e9; }

/* ---------------- symbols */
typedef struct { char *name; int arity; } sym;
static sym *SY; static int NSY, CSY;
static int *SYH; static int SYHC;
static uint64_t hstr(const char *s, int a) { uint64_t h = 1469598103934665603ULL ^ (uint64_t)a; while (*s) h = (h ^ (unsigned char)*s++) * 1099511628211ULL; return h; }
static char *INC[64]; static int NINC;   /* the files the problem includes, for hints */
static int sym_of(const char *s, int a) {
    if (!SYHC) { SYHC = 1024; SYH = xmalloc(SYHC * sizeof(int)); for (int i = 0; i < SYHC; i++) SYH[i] = -1; }
    uint64_t h = hstr(s, a) & (SYHC - 1);
    while (SYH[h] >= 0) { sym *y = &SY[SYH[h]]; if (y->arity == a && !strcmp(y->name, s)) return SYH[h]; h = (h + 1) & (SYHC - 1); }
    if (NSY == CSY) { CSY = CSY ? CSY * 2 : 256; SY = xrealloc(SY, CSY * sizeof(sym)); }
    SY[NSY].name = strdup(s); SY[NSY].arity = a; SYH[h] = NSY;
    if ((NSY + 1) * 2 > SYHC) {
        int nc = SYHC * 2; int *nt = xmalloc(nc * sizeof(int)); for (int i = 0; i < nc; i++) nt[i] = -1;
        for (int i = 0; i <= NSY; i++) { uint64_t g = hstr(SY[i].name, SY[i].arity) & (nc - 1); while (nt[g] >= 0) g = (g + 1) & (nc - 1); nt[g] = i; }
        free(SYH); SYH = nt; SYHC = nc;
    }
    return NSY++;
}

/* ---------------- hash-consed terms: f >= 0 a symbol, f < 0 the variable -f-1 */
typedef struct { int f, n, a0, w, gr, vo; } term;   /* vo = variable occurrences */   /* args in AR[a0 .. a0+n), w = symbol count, gr = ground */
static term *T; static int NT, CT;
static int *AR; static long NAR, CAR;
static int *TH; static long THC, THN;
static uint64_t hterm(int f, int n, const int *a) { uint64_t h = (uint64_t)(f + 7) * 0x9E3779B97F4A7C15ULL; for (int i = 0; i < n; i++) h = (h ^ (uint64_t)(unsigned)a[i]) * 1099511628211ULL; return h; }
static int mk(int f, int n, const int *a) {
    if (!THC) { THC = 1 << 16; TH = xmalloc(THC * sizeof(int)); for (long i = 0; i < THC; i++) TH[i] = -1; }
    uint64_t h = hterm(f, n, a) & (THC - 1);
    while (TH[h] >= 0) { term *t = &T[TH[h]]; if (t->f == f && t->n == n && !memcmp(AR + t->a0, a, n * sizeof(int))) return TH[h]; h = (h + 1) & (THC - 1); }
    if (NT == CT) { CT = CT ? CT * 2 : 1 << 16; T = xrealloc(T, CT * sizeof(term)); }
    if (NAR + n > CAR) { while (NAR + n > CAR) CAR = CAR ? CAR * 2 : 1 << 16; AR = xrealloc(AR, CAR * sizeof(int)); }
    int id = NT++; T[id].f = f; T[id].n = n; T[id].a0 = (int)NAR; memcpy(AR + NAR, a, n * sizeof(int)); NAR += n;
    int w = 1, gr = f >= 0, vo = f < 0;
    for (int i = 0; i < n; i++) { w += T[a[i]].w; gr &= T[a[i]].gr; vo += T[a[i]].vo; } T[id].w = w; T[id].gr = gr; T[id].vo = vo;
    TH[h] = id; THN++;
    if (THN * 2 > THC) {
        long nc = THC * 2; int *nt = xmalloc(nc * sizeof(int)); for (long i = 0; i < nc; i++) nt[i] = -1;
        for (int i = 0; i < NT; i++) { uint64_t g = hterm(T[i].f, T[i].n, AR + T[i].a0) & (nc - 1); while (nt[g] >= 0) g = (g + 1) & (nc - 1); nt[g] = i; }
        free(TH); TH = nt; THC = nc;
    }
    return id;
}
static int mkvar(int v) { return mk(-v - 1, 0, NULL); }
#define ISVAR(t) (T[t].f < 0)
#define VNO(t) (-T[t].f - 1)
#define ARG(t, i) (AR[T[t].a0 + (i)])

/* ---------------- banks: bindings for clause copies */
#define MAXV 256
#define MAXB 66
static int BT[MAXB][MAXV], BB[MAXB][MAXV];   /* BT = bound term or -1, BB = its bank */
static int TRB[1 << 16], TRV[1 << 16]; static int NTR;
static void bind(int b, int v, int t, int tb) { BT[b][v] = t; BB[b][v] = tb; TRB[NTR] = b; TRV[NTR] = v; NTR++; if (NTR >= (1 << 16)) die("trail overflow"); }
static void undo_to(int m) { while (NTR > m) { NTR--; BT[TRB[NTR]][TRV[NTR]] = -1; } }
static inline void deref(int *t, int *b) { while (ISVAR(*t)) { int v = VNO(*t); if (v >= MAXV) die("too many variables"); int u = BT[*b][v]; if (u < 0) return; *b = BB[*b][v]; *t = u; } }
static int occurs(int v, int vb, int t, int b) {
    deref(&t, &b);
    if (ISVAR(t)) return VNO(t) == v && b == vb;
    for (int i = 0; i < T[t].n; i++) if (occurs(v, vb, ARG(t, i), b)) return 1;
    return 0;
}
static int unify(int s, int sb, int t, int tb) {
    deref(&s, &sb); deref(&t, &tb);
    if (s == t && (sb == tb || T[s].gr)) return 1;
    if (ISVAR(s)) { if (ISVAR(t) && VNO(s) == VNO(t) && sb == tb) return 1; if (occurs(VNO(s), sb, t, tb)) return 0; bind(sb, VNO(s), t, tb); return 1; }
    if (ISVAR(t)) { if (occurs(VNO(t), tb, s, sb)) return 0; bind(tb, VNO(t), s, sb); return 1; }
    if (T[s].f != T[t].f || T[s].n != T[t].n) return 0;
    for (int i = 0; i < T[s].n; i++) if (!unify(ARG(s, i), sb, ARG(t, i), tb)) return 0;
    return 1;
}
/* one-way match: variables of general g (bank MB) may bind; specific s is taken literally (and read in MATCH_BANK) */
static int MATCH_BANK = 0;
#define MB (MAXB - 1)
static int match(int g, int s) {
    if (ISVAR(g)) { int v = VNO(g); if (BT[MB][v] >= 0) return BT[MB][v] == s; bind(MB, v, s, MATCH_BANK); return 1; }
    if (g == s && T[g].gr) return 1;
    if (ISVAR(s) || T[g].f != T[s].f || T[g].n != T[s].n) return 0;
    for (int i = 0; i < T[g].n; i++) if (!match(ARG(g, i), ARG(s, i))) return 0;
    return 1;
}
/* instantiate under bindings, renaming variables to 0.. in order of first occurrence */
static int RMB[1 << 14], RMV[1 << 14], RMN;
static int inst_rec(int t, int b) {
    deref(&t, &b);
    if (ISVAR(t)) { int v = VNO(t); for (int i = 0; i < RMN; i++) if (RMB[i] == b && RMV[i] == v) return mkvar(i); if (RMN >= MAXV) die("too many variables in a unit"); RMB[RMN] = b; RMV[RMN] = v; return mkvar(RMN++); }
    if (!T[t].n) return t;
    int a[64]; if (T[t].n > 64) die("arity above 64");
    for (int i = 0; i < T[t].n; i++) a[i] = inst_rec(ARG(t, i), b);
    return mk(T[t].f, T[t].n, a);
}
static int inst(int t, int b, int *nv) { RMN = 0; int r = inst_rec(t, b); if (nv) *nv = RMN; return r; }


/* ---------------- discrimination trees: preorder symbol strings, a variable stored as STAR */
#define STAR (-1)
#define QVAR (-3)
typedef struct { int sym, parent, child, sib; int *ent; int nent, cent; } dnode;
typedef struct { dnode *N; int nn, cn; int *H; long HC, HN; } dtree;
static void dt_init(dtree *d) {
    d->cn = 1024; d->N = xmalloc(d->cn * sizeof(dnode)); d->nn = 1;
    d->N[0] = (dnode){ -2, -1, -1, -1, NULL, 0, 0 };
    d->HC = 4096; d->H = xmalloc(d->HC * sizeof(int)); for (long i = 0; i < d->HC; i++) d->H[i] = -1; d->HN = 0;
}
static uint64_t dh(int p, int s) { return ((uint64_t)(unsigned)p * 0x9E3779B97F4A7C15ULL) ^ ((uint64_t)(unsigned)(s + 3) * 0xC2B2AE3D27D4EB4FULL); }
static int dt_get(dtree *d, int p, int s) {
    uint64_t h = dh(p, s) & (d->HC - 1);
    while (d->H[h] >= 0) { int c = d->H[h]; if (d->N[c].parent == p && d->N[c].sym == s) return c; h = (h + 1) & (d->HC - 1); }
    return -1;
}
static int dt_add(dtree *d, int p, int s) {
    if (d->nn == d->cn) { d->cn *= 2; d->N = xrealloc(d->N, d->cn * sizeof(dnode)); }
    int c = d->nn++; d->N[c] = (dnode){ s, p, -1, d->N[p].child, NULL, 0, 0 }; d->N[p].child = c;
    if ((d->HN + 1) * 2 > d->HC) {
        long nc = d->HC * 2; int *nt = xmalloc(nc * sizeof(int)); for (long i = 0; i < nc; i++) nt[i] = -1;
        for (int i = 1; i < d->nn; i++) { uint64_t g = dh(d->N[i].parent, d->N[i].sym) & (nc - 1); while (nt[g] >= 0) g = (g + 1) & (nc - 1); nt[g] = i; }
        free(d->H); d->H = nt; d->HC = nc; d->HN = d->nn - 1;
    } else {
        uint64_t h = dh(p, s) & (d->HC - 1); while (d->H[h] >= 0) h = (h + 1) & (d->HC - 1); d->H[h] = c; d->HN++;
    }
    return c;
}
static void dt_insert_rec(dtree *d, int *node, int t) {
    int s = ISVAR(t) ? STAR : T[t].f;
    int c = dt_get(d, *node, s); if (c < 0) c = dt_add(d, *node, s); *node = c;
    if (!ISVAR(t)) for (int i = 0; i < T[t].n; i++) dt_insert_rec(d, node, ARG(t, i));
}
static void dt_insert(dtree *d, int t, int e) {
    int node = 0; dt_insert_rec(d, &node, t);
    dnode *n = &d->N[node]; if (n->nent == n->cent) { n->cent = n->cent ? n->cent * 2 : 2; n->ent = xrealloc(n->ent, n->cent * sizeof(int)); }
    n->ent[n->nent++] = e;
}
/* the query, flattened */
static int QS[1 << 16], QE[1 << 16], QN, QEND;   /* QEND: where the query ends (a subterm query ends early) */
static int flat_rec(int t) {
    int i = QN++; if (QN >= (1 << 16)) die("query too large");
    if (ISVAR(t)) QS[i] = QVAR; else { QS[i] = T[t].f; for (int k = 0; k < T[t].n; k++) flat_rec(ARG(t, k)); }
    QE[i] = QN; return i;
}
static void flatten(int t) { QN = 0; flat_rec(t); QEND = QN; }
/* the query is a term under bindings: flatten through them, without building it */
static int flat_rec_b(int t, int b) {
    deref(&t, &b);
    int i = QN++; if (QN >= (1 << 16)) die("query too large");
    if (ISVAR(t)) QS[i] = QVAR; else { QS[i] = T[t].f; for (int k = 0; k < T[t].n; k++) flat_rec_b(ARG(t, k), b); }
    QE[i] = QN; return i;
}
static void flatten_b(int t, int b) { QN = 0; flat_rec_b(t, b); QEND = QN; }
static int *CAND; static long NCAND, CCAND;
static void take(dnode *n) { if (NCAND + n->nent > CCAND) { while (NCAND + n->nent > CCAND) CCAND = CCAND ? CCAND * 2 : 1024; CAND = xrealloc(CAND, CCAND * sizeof(int)); } memcpy(CAND + NCAND, n->ent, n->nent * sizeof(int)); NCAND += n->nent; }
static int sym_arity(int s) { return s == STAR ? 0 : SY[s].arity; }
/* generalizations of the query: stored terms that may match onto it */
static void dt_gen(dtree *d, int node, int i) {
    if (i == QEND) { take(&d->N[node]); return; }
    int c = dt_get(d, node, STAR); if (c >= 0) dt_gen(d, c, QE[i]);
    if (QS[i] >= 0) { c = dt_get(d, node, QS[i]); if (c >= 0) dt_gen(d, c, i + 1); }
}
static void dt_inst(dtree *d, int node, int i);
static void dt_unif(dtree *d, int node, int i);
/* skip k stored subterms below node, then continue the query at position i in mode m */
static void dt_skip(dtree *d, int node, int k, int i, int m) {
    if (k == 0) { if (m) dt_unif(d, node, i); else dt_inst(d, node, i); return; }
    for (int c = d->N[node].child; c >= 0; c = d->N[c].sib) dt_skip(d, c, k - 1 + sym_arity(d->N[c].sym), i, m);
}
/* instances of the query */
static void dt_inst(dtree *d, int node, int i) {
    if (i == QN) { take(&d->N[node]); return; }
    if (QS[i] == QVAR) { dt_skip(d, node, 1, QE[i], 0); return; }
    int c = dt_get(d, node, QS[i]); if (c >= 0) dt_inst(d, c, i + 1);
}
/* terms that may unify with the query */
static void dt_unif(dtree *d, int node, int i) {
    if (i == QN) { take(&d->N[node]); return; }
    if (QS[i] == QVAR) { dt_skip(d, node, 1, QE[i], 1); return; }
    int c = dt_get(d, node, STAR); if (c >= 0) dt_unif(d, c, QE[i]);
    c = dt_get(d, node, QS[i]); if (c >= 0) dt_unif(d, c, i + 1);
}

/* ---------------- clauses and units */
typedef struct { int head, nb, *body, nv, name, orig, guard, conj; } rule;   /* conj: a negated conjecture or hypothesis */   /* orig: problem clause, -1 for a magic rule; guard: body[0] is the magic literal */
static rule *R; static int NR, CR;
typedef struct { int atom, rule, np, par0, w; long age; char st; } unit;   /* st: 0 passive, 1 active, 2 dead */
static unit *U; static int NU, CU;
static int *PAR; static long NPAR, CPAR;
static dtree KEPT, ACT;
static char *SINEOFF;   /* --sine: input clauses left out of this attempt */
static int SINE_N;      /* rules the mask covers; rules added later (magic sets) are kept */
static int OUT_OF_CLASS, MAGIC, RES, SINGLE, MAXW, DROPPED, EQ = -1, HAS_EQ, SCHED_RATIO = 5, SELMODE;   /* DROPPED: the weight bound discarded a clause, so saturation proves nothing */ static const char *WHY = "";

/* ---------------- TPTP CNF reader with nested terms */
typedef struct { char *s; int kind; } tok;   /* kind: 'w' word, 'V' variable, 'q' quoted, 'p' punctuation */
static tok *TK; static int NTK, CTK, TI;
static void lex(const char *b) {
    NTK = 0; TI = 0;
    for (const char *p = b; *p;) {
        if (isspace((unsigned char)*p)) { p++; continue; }
        if (*p == '%') { while (*p && *p != '\n') p++; continue; }
        if (p[0] == '/' && p[1] == '*') { p += 2; while (*p && !(p[0] == '*' && p[1] == '/')) p++; if (*p) p += 2; continue; }
        const char *st = p; int kind;
        if (*p == '\'' || *p == '"') { char q = *p++; while (*p && *p != q) { if (*p == '\\' && p[1]) p++; p++; } if (*p) p++; kind = 'q'; }
        else if (isalnum((unsigned char)*p) || *p == '_' || *p == '$') { int up = isupper((unsigned char)*p) || *p == '_'; while (isalnum((unsigned char)*p) || *p == '_' || *p == '$') p++; kind = up ? 'V' : 'w'; }
        else if (p[0] == '!' && p[1] == '=') { p += 2; kind = 'p'; }
        else { p++; kind = 'p'; }
        if (NTK == CTK) { CTK = CTK ? CTK * 2 : 4096; TK = xrealloc(TK, CTK * sizeof(tok)); }
        TK[NTK].s = strndup(st, p - st); TK[NTK].kind = kind; NTK++;
    }
}
static int at(const char *s) { return TI < NTK && !strcmp(TK[TI].s, s); }
static void expect(const char *s) { if (!at(s)) { OUT_OF_CLASS = 1; WHY = "syntax"; } else TI++; }
static char *CVN[MAXV]; static int CNV;
static int term_p(void) {
    if (TI >= NTK) { OUT_OF_CLASS = 1; WHY = "syntax"; return mkvar(0); }
    tok *k = &TK[TI++];
    if (k->kind == 'V') {
        for (int i = 0; i < CNV; i++) if (!strcmp(CVN[i], k->s)) return mkvar(i);
        if (CNV == MAXV) die("clause has too many variables");
        CVN[CNV] = k->s; return mkvar(CNV++);
    }
    int a[64], n = 0;
    if (at("(")) { TI++; do { if (n == 64) die("arity above 64"); a[n++] = term_p(); } while (at(",") && ++TI); expect(")"); }
    return mk(sym_of(k->s, n), n, a);
}
static char *readall(const char *path) {
    FILE *f = fopen(path, "rb"); if (!f) return NULL;
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    char *b = xmalloc(n + 1); if (fread(b, 1, n, f) != (size_t)n) die("read"); b[n] = 0; fclose(f); return b;
}
static void parse_file(const char *path, const char *root, char **sel, int nsel);
static void parse_toks(const char *root, char **sel, int nsel) {
    while (TI < NTK && !OUT_OF_CLASS) {
        char *kw = TK[TI++].s;
        if (!strcmp(kw, "include")) {
            expect("("); char *fn = TK[TI++].s; char *sub[4096]; int ns = 0, has = 0;
            if (at(",")) { TI++; expect("["); has = 1; while (TI < NTK && !at("]")) { if (!at(",")) { if (ns < 4096) sub[ns++] = TK[TI].s; } TI++; } expect("]"); }
            expect(")"); expect(".");
            char name[4096]; size_t L = strlen(fn); snprintf(name, sizeof name, "%s/%.*s", root, (int)(L - 2), fn + 1);
            if (NINC < 64) INC[NINC++] = strndup(fn + 1, L - 2);
            int savTI = TI, savN = NTK; tok *savT = TK; int savC = CTK; TK = NULL; NTK = CTK = 0;
            parse_file(name, root, has ? sub : NULL, has ? ns : -1);
            TK = savT; NTK = savN; CTK = savC; TI = savTI;
            continue;
        }
        if (strcmp(kw, "cnf")) { OUT_OF_CLASS = 1; WHY = "non-CNF formula"; return; }
        expect("("); char *name = TK[TI++].s; expect(","); const char *role = TI < NTK ? TK[TI].s : ""; int isconj = !strcmp(role, "negated_conjecture") || !strcmp(role, "hypothesis"); TI++; expect(",");
        int keep = 1; if (nsel >= 0) { keep = 0; for (int i = 0; i < nsel; i++) if (!strcmp(sel[i], name)) keep = 1; }
        CNV = 0; int lits[1024], neg[1024], nl = 0, taut = 0, depth = 0;
        while (TI < NTK) {
            if (at("(")) { depth++; TI++; continue; }
            if (at(")")) { if (depth == 0) break; depth--; TI++; continue; }
            if (at("|")) { TI++; continue; }
            if (at(",")) break;
            int ng = 0; if (at("~")) { ng = 1; TI++; }
            int t = term_p();
            if (at("=") || at("!=")) {   /* an equation is the atom =(l, r); != negates it */
                int ne = at("!="); TI++; int t2 = term_p(); if (EQ < 0) EQ = sym_of("=", 2);
                int a2[2] = { t, t2 }; t = mk(EQ, 2, a2); if (ne) ng = !ng; HAS_EQ = 1;
            }
            const char *pn = SY[T[t].f].name;
            if (!strcmp(pn, "$true")) { if (!ng) taut = 1; continue; }
            if (!strcmp(pn, "$false")) { if (ng) taut = 1; continue; }
            if (nl == 1024) die("clause too long");
            lits[nl] = t; neg[nl] = ng; nl++;
        }
        int depth2 = 0; while (TI < NTK && !(at(".") && depth2 <= 0)) { if (at("(")) depth2++; if (at(")")) depth2--; TI++; }
        TI++;
        if (!keep || taut) continue;
        int npos = 0, head = -1; for (int i = 0; i < nl; i++) if (!neg[i]) { npos++; head = lits[i]; }
        if (npos > 1) { OUT_OF_CLASS = 1; WHY = "non-Horn clause"; return; }
        if (NR == CR) { CR = CR ? CR * 2 : 256; R = xrealloc(R, CR * sizeof(rule)); }
        rule *r = &R[NR++]; r->head = head; r->nb = nl - npos; r->body = xmalloc((r->nb + 1) * sizeof(int)); r->nv = CNV; r->name = sym_of(name, -1); r->orig = NR - 1; r->guard = 0; r->conj = isconj;
        int k = 0; for (int i = 0; i < nl; i++) if (neg[i]) r->body[k++] = lits[i];
        if (r->nb + 1 >= MAXB - 3) { OUT_OF_CLASS = 1; WHY = "rule body too long"; return; }
    }
}
static void parse_file(const char *path, const char *root, char **sel, int nsel) {
    char *b = readall(path); if (!b) { OUT_OF_CLASS = 1; WHY = "cannot open an included file"; return; }
    lex(b); free(b); parse_toks(root, sel, nsel);
}

/* ---------------- magic sets: hyperresolution that only derives what the goal can use.
   Each rule H <- B1..Bn becomes H <- m(H), B1..Bn, with m(Bi) <- m(H), B1..B(i-1); a goal
   <- G1..Gm adds m(Gi) <- G1..G(i-1). The m predicates are fresh, so reading every m atom as true
   turns each new clause into a problem clause or a tautology: a refutation of the new set is a
   refutation of the problem. Arguments are kept whole, so m atoms are subgoals with variables and
   the loop runs as tabled top-down resolution. Proofs drop the m steps and m parents; a kept step
   is then an instance of what the problem clause gives, which the checker accepts. */
static int magic_of(int a) { int n = T[a].n; int args[64]; for (int i = 0; i < n; i++) args[i] = ARG(a, i); char nm[4096]; snprintf(nm, sizeof nm, "$m_%s", SY[T[a].f].name); return mk(sym_of(nm, n), n, args); }
static int is_magic(int a) { return !strncmp(SY[T[a].f].name, "$m_", 3); }
static void add_rule(int head, int nb, const int *body, int nv, int name, int orig, int guard) {
    if (NR == CR) { CR = CR ? CR * 2 : 256; R = xrealloc(R, CR * sizeof(rule)); }
    rule *r = &R[NR++]; r->head = head; r->nb = nb; r->body = xmalloc((nb + 1) * sizeof(int)); if (nb) memcpy(r->body, body, nb * sizeof(int));
    r->nv = nv; r->name = name; r->orig = orig; r->guard = guard; r->conj = 0;
}
static void magic_transform(void) {
    int n0 = NR; rule *old = R; R = NULL; NR = CR = 0;
    for (int r = 0; r < n0; r++) {
        rule *o = &old[r]; int b[MAXB];
        if (o->nb == 0) { add_rule(o->head, 0, NULL, o->nv, o->name, r, 0); continue; }
        if (o->head >= 0) {
            b[0] = magic_of(o->head); memcpy(b + 1, o->body, o->nb * sizeof(int));
            add_rule(o->head, o->nb + 1, b, o->nv, o->name, r, 1);
            for (int i = 0; i < o->nb; i++) add_rule(magic_of(o->body[i]), i + 1, b, o->nv, o->name, -1, 0);
        } else {
            add_rule(-1, o->nb, o->body, o->nv, o->name, r, 0);
            for (int i = 0; i < o->nb; i++) add_rule(magic_of(o->body[i]), i, o->body, o->nv, o->name, -1, 0);
        }
    }
}

/* ---------------- given-clause loop */
static long AGE, KEPTN, GIVEN, GENERATED, SUBS_FWD, SUBS_BWD;
/* search counts (HYPER_STATS): subsumption tests (one per candidate pair after the index), genuine
   backtracks inside them (a literal matched, the rest then failed), and inference unification attempts */
static long NSUBS, NSUBBT, NUNI;
#define UNI(...) (NUNI++, unify(__VA_ARGS__))   /* counts the res engine's inference unifications only (HYPER_STATS) */
static int REF_RULE = -1, REF_PAR[MAXB];
static int *HW, *HA; static long NHW, NHA, CHW, CHA;   /* heaps by weight and by age */
static int lessw(int a, int b) { return U[a].w < U[b].w || (U[a].w == U[b].w && U[a].age < U[b].age); }
static int lessa(int a, int b) { return U[a].age < U[b].age; }
static void hpush(int **h, long *n, long *c, int x, int (*lt)(int, int)) {
    if (*n == *c) { *c = *c ? *c * 2 : 1024; *h = xrealloc(*h, *c * sizeof(int)); }
    long i = (*n)++; (*h)[i] = x;
    while (i > 0) { long p = (i - 1) / 2; if (!lt((*h)[i], (*h)[p])) break; int t = (*h)[i]; (*h)[i] = (*h)[p]; (*h)[p] = t; i = p; }
}
static int hpop(int *h, long *n, int (*lt)(int, int)) {
    if (!*n) return -1;
    int top = h[0]; h[0] = h[--(*n)]; long i = 0;
    for (;;) { long l = 2 * i + 1, r = l + 1, m = i; if (l < *n && lt(h[l], h[m])) m = l; if (r < *n && lt(h[r], h[m])) m = r; if (m == i) break; int t = h[i]; h[i] = h[m]; h[m] = t; i = m; }
    return top;
}
/* DISCOUNT loop: only active units simplify. A new unit is dropped if it is a variant of any kept
   unit (variants are one hash-consed term) or an active unit subsumes it; a picked unit is checked
   again, and retires the active units it subsumes, before it becomes active itself. */
static char *SEEN; static long CSEEN;
static int seen(int a) { if (a >= CSEEN) { long n = CSEEN ? CSEEN : 1 << 16; while (n <= a) n *= 2; SEEN = xrealloc(SEEN, n); memset(SEEN + CSEEN, 0, n - CSEEN); CSEEN = n; } return SEEN[a]; }
static int subsumed(int a) {   /* forward: a live active unit matches onto a */
    flatten(a); NCAND = 0; dt_gen(&ACT, 0, 0);
    for (long i = 0; i < NCAND; i++) { int c = CAND[i]; if (U[c].st == 2) continue; NSUBS++; int m = NTR; int ok = match(U[c].atom, a); undo_to(m); if (ok) return 1; }
    return 0;
}
static int CH[MAXB];
static int add_unit(int a, int r, int np, const int *par) {
    if (NU == CU) { CU = CU ? CU * 2 : 4096; U = xrealloc(U, CU * sizeof(unit)); }
    int id = NU++; unit *u = &U[id]; u->atom = a; u->rule = r; u->np = np; u->par0 = (int)NPAR; u->w = T[a].w; u->age = AGE++; u->st = 0;
    if (NPAR + np > CPAR) { while (NPAR + np > CPAR) CPAR = CPAR ? CPAR * 2 : 4096; PAR = xrealloc(PAR, CPAR * sizeof(int)); }
    memcpy(PAR + NPAR, par, np * sizeof(int)); NPAR += np;
    seen(a); SEEN[a] = 1; KEPTN++;
    hpush(&HW, &NHW, &CHW, id, lessw); hpush(&HA, &NHA, &CHA, id, lessa);
    /* a one-literal goal that unifies refutes at once */
    for (int g = 0; g < NR && REF_RULE < 0; g++) if (R[g].head < 0 && R[g].nb == 1) {
        int m = NTR; if (unify(R[g].body[0], MAXB - 2, a, MAXB - 3)) { REF_RULE = g; REF_PAR[0] = id; } undo_to(m);   /* own banks: a rule's bindings may be live */
    }
    return id;
}
static int GU, GJ;
static double DEADLINE; static long TICK;
static void conclude(int r) {
    GENERATED++;
    rule *ru = &R[r];
    if (ru->head < 0) { REF_RULE = r; for (int k = 0; k < ru->nb; k++) REF_PAR[k] = CH[k]; return; }
    int a = inst(ru->head, 0, NULL);
    if (MAXW && T[a].w > MAXW) { DROPPED = 1; return; }   /* weight bound: incomplete, like Otter's max_weight */
    if (seen(a) || subsumed(a)) { SUBS_FWD++; return; }
    add_unit(a, r, ru->nb, CH);
}
static void extend(int r, int k) {
    if (REF_RULE >= 0) return;
    if ((++TICK & 1023) == 0 && now_s() > DEADLINE) return;
    rule *ru = &R[r];
    if (k == ru->nb) { conclude(r); return; }
    if (k == GJ) { extend(r, k + 1); return; }
    flatten_b(ru->body[k], 0); NCAND = 0; dt_unif(&ACT, 0, 0);
    long n = NCAND; int *cs = xmalloc((n + 1) * sizeof(int)); memcpy(cs, CAND, n * sizeof(int));
    for (long i = 0; i < n && REF_RULE < 0; i++) {
        int c = cs[i]; if (U[c].st != 1) continue; if (k < GJ && c == GU) continue;
        int m = NTR;
        if (unify(ru->body[k], 0, U[c].atom, k + 1)) { CH[k] = c; extend(r, k + 1); }
        undo_to(m);
    }
    free(cs);
}
static void give(int u) {
    int a = U[u].atom;
    if (subsumed(a)) { U[u].st = 2; SUBS_FWD++; return; }
    flatten(a); NCAND = 0; dt_inst(&ACT, 0, 0);
    for (long i = 0; i < NCAND; i++) { int c = CAND[i]; if (U[c].st != 1) continue; int m = NTR; int ok = match(a, U[c].atom); undo_to(m); if (ok) { U[c].st = 2; SUBS_BWD++; } }
    U[u].st = 1; dt_insert(&ACT, a, u); GIVEN++;
    for (int r = 0; r < NR && REF_RULE < 0; r++) for (int j = 0; j < R[r].nb && REF_RULE < 0; j++) {
        int m = NTR;
        if (unify(R[r].body[j], 0, U[u].atom, j + 1)) { GU = u; GJ = j; CH[j] = u; extend(r, 0); }
        undo_to(m);
    }
}

/* ---------------- proof output */
static void put_str(FILE *f, const char *s) { fputc('"', f); for (; *s; s++) { if (*s == '"' || *s == '\\') fputc('\\', f); fputc(*s, f); } fputc('"', f); }
static void put_unfold(FILE *f); static void put_lemma_proof(FILE *f, int src);
static void put_term(FILE *f, int t) {
    if (ISVAR(t)) { fprintf(f, "\"?%d\"", VNO(t)); return; }
    fputc('[', f); put_str(f, SY[T[t].f].name);
    for (int i = 0; i < T[t].n; i++) { fputc(',', f); put_term(f, ARG(t, i)); }
    fputc(']', f);
}
static char *NEED;
static void need(int u) { if (NEED[u]) return; NEED[u] = 1; for (int i = 0; i < U[u].np; i++) need(PAR[U[u].par0 + i]); }
static long proof(FILE *f) {
    NEED = xmalloc(NU + 1); memset(NEED, 0, NU + 1);
    for (int k = 0; k < R[REF_RULE].nb; k++) need(REF_PAR[k]);
    long n = 0; if (f) fputc('[', f);
    for (int u = 0; u < NU; u++) if (NEED[u] && !is_magic(U[u].atom)) {   /* magic steps and magic parents are left out */
        int g = R[U[u].rule].guard;
        if (f) { if (n) fputs(",\n", f); fprintf(f, "{\"id\":%d,\"atom\":", u); put_term(f, U[u].atom); fputs(",\"rule\":", f); put_str(f, SY[R[U[u].rule].name].name);
            fputs(",\"parents\":[", f); for (int i = g; i < U[u].np; i++) fprintf(f, "%s%d", i > g ? "," : "", PAR[U[u].par0 + i]); fputc(']', f); put_unfold(f); fputc('}', f); }
        n++;
    }
    if (f) { if (n) fputs(",\n", f); fputs("{\"atom\":null,\"rule\":", f); put_str(f, SY[R[REF_RULE].name].name); fputs(",\"parents\":[", f);
        for (int k = 0; k < R[REF_RULE].nb; k++) fprintf(f, "%s%d", k ? "," : "", REF_PAR[k]);
        fputc(']', f); put_unfold(f); fputs("}]\n", f); }
    return n + 1;
}

/* ---------------- ordered resolution over Horn clauses (--res): rules compose into lemmas.
   Binary resolution of a head with a body literal, restricted to literals that are maximal in
   their clause under a Knuth-Bendix order (all symbols weight 1, precedence by arity then symbol
   number), in a DISCOUNT given-clause loop with clause subsumption. Ordered resolution is
   refutation complete for Horn clauses. */
#define KGT 1
#define KLT 2
#define KEQ 3
#define KINC 0
static int VC[1 << 14]; static int VT[1 << 14], NVT;
static void vcount(int t, int d) {
    if (ISVAR(t)) { int v = VNO(t); if (!VC[v]) VT[NVT++] = v; VC[v] += d; if (!VC[v]) VC[v] = 0; return; }
    for (int i = 0; i < T[t].n; i++) vcount(ARG(t, i), d);
}
static int EQSYM = -1;   /* set to EQ once known: equality is the smallest symbol, so a conditional equation resolves its conditions first */
/* precedence (--prec P): 0 by arity then symbol number; 1 rarer symbols in the input above more
   frequent ones (then arity); 2 more frequent above rarer. Equality stays smallest. */
static int PREC = 0; static int *SFREQ; static int NSFREQ;
static void sfreq_rec(int t) { if (ISVAR(t)) return; if (T[t].f < NSFREQ) SFREQ[T[t].f]++; for (int i = 0; i < T[t].n; i++) sfreq_rec(ARG(t, i)); }
static int prec_gt(int f, int g) {
    if (f == EQSYM) return 0; if (g == EQSYM) return 1;
    if (PREC && SFREQ && f < NSFREQ && g < NSFREQ && SFREQ[f] != SFREQ[g]) return PREC == 1 ? SFREQ[f] < SFREQ[g] : SFREQ[f] > SFREQ[g];
    return SY[f].arity != SY[g].arity ? SY[f].arity > SY[g].arity : f > g;
}
/* KBO symbol weights (--kw 1): E's invfreqrank, the most frequent input symbol weighs 1 and each
   rarer frequency class one more; variables weigh 1. Off, every symbol weighs 1 (KW not used). */
static int KWON = 0; static int *SWT; static int *KWM; static long CKWM;
static int kw(int t) {
    if (!KWON) return T[t].w;
    if (ISVAR(t)) return 1;
    if (t < CKWM && KWM[t] > 0) return KWM[t];
    int w = T[t].f < NSFREQ ? SWT[T[t].f] : 1; for (int i = 0; i < T[t].n; i++) w += kw(ARG(t, i));
    if (t >= CKWM) { long n = CKWM ? CKWM : 1 << 16; while (n <= t) n *= 2; KWM = xrealloc(KWM, n * sizeof(int)); memset(KWM + CKWM, 0, (n - CKWM) * sizeof(int)); CKWM = n; }
    return KWM[t] = w;
}
static int kbo_rec(int s, int t) {   /* lexicographic part, both sides already weighed */
    if (s == t) return KEQ;
    if (ISVAR(s) || ISVAR(t)) return KINC;
    int ws = kw(s), wt = kw(t);
    if (ws != wt) return ws > wt ? KGT : KLT;
    if (T[s].f != T[t].f) return prec_gt(T[s].f, T[t].f) ? KGT : KLT;
    for (int i = 0; i < T[s].n; i++) { int r = kbo_rec(ARG(s, i), ARG(t, i)); if (r != KEQ) return r; }
    return KEQ;
}
static int kbo(int s, int t) {
    if (s == t) return KEQ;
    int r = kbo_rec(s, t);
    if (r != KGT && r != KLT) return r;
    if (T[t].gr && r == KGT) return KGT;   /* nothing to check: t has no variables */
    if (T[s].gr && r == KLT) return KLT;
    NVT = 0; vcount(s, 1); vcount(t, -1);
    int ge = 1, le = 1; for (int i = 0; i < NVT; i++) { int v = VT[i]; if (VC[v] < 0) ge = 0; if (VC[v] > 0) le = 0; VC[v] = 0; }
    /* a weight or precedence decision counts only if the variable condition agrees */
    if (r == KGT) return ge ? KGT : KINC;
    if (r == KLT) return le ? KLT : KINC;
    return r;
}
typedef struct { int head, nb, b0, w, w2, sw, p1, p2, lit, src, pp0, plen; long age; char st, eh, kind, dir, sos, sim, hnt; uint64_t eb; } clause;   /* src: problem clause for an input; kind 0 resolution, 1 superposition (dir, path), 2 equality resolution */
static clause *C; static int NC, CC;
static int FW = 2, VW = 1, LP = 0; static double HM = 1.0;   /* clause weight: symbols FW, variables VW, head times HM, LP per body literal */
/* goal-relative weight (--gw G): a symbol that occurs in a goal clause of the input weighs G instead of FW */
static int GW = 0; static char *GSYM; static int *GSC; static long CGSC;
static int gcount(int t) {
    if (ISVAR(t)) return 0;
    if (t >= CGSC) { long n = CGSC ? CGSC : 1 << 16; while (n <= t) n *= 2; GSC = xrealloc(GSC, n * sizeof(int)); for (long i = CGSC; i < n; i++) GSC[i] = -1; CGSC = n; }
    if (GSC[t] >= 0) return GSC[t];
    int c = GSYM[T[t].f] ? 1 : 0; for (int i = 0; i < T[t].n; i++) c += gcount(ARG(t, i));
    return GSC[t] = c;
}
static void gmark(int t) { if (ISVAR(t)) return; GSYM[T[t].f] = 1; for (int i = 0; i < T[t].n; i++) gmark(ARG(t, i)); }
/* a second weight (--wt2 FW,VW,GW, picked by cycle letter v): E mixes goal-relative weights with
   different goal factors in one schedule of picks */
static int W2ON = 0, FW2 = 10, VW2 = 10, GW2 = 1, SOSM = 0;   /* SOSM (--sos 1): goal picks and goal symbols follow the conjecture and hypotheses and every clause derived from them, as E's set of support */
static int lwt2(int t) { int g = gcount(t); return FW2 * (T[t].w - T[t].vo - g) + GW2 * g + VW2 * T[t].vo; }
/* goal terms (--gt W, after Twee's goal transformation as in Vampire's tgt=ground): a ground
   compound subterm of a goal clause weighs W, as if it had been named by a fresh constant, so
   clauses that build the goal's own terms rank first; only the clause choice changes */
static int GTW = 0, *GTV, NGTV, CGTV;
static int in_gt(int t) { int lo = 0, hi = NGTV - 1; while (lo <= hi) { int m = (lo + hi) / 2; if (GTV[m] == t) return 1; if (GTV[m] < t) lo = m + 1; else hi = m - 1; } return 0; }
static int lwt_gt(int t, int d) { if (ISVAR(t)) return VW; if (d > 0 && in_gt(t)) return GTW; int w = GW && GSYM && GSYM[T[t].f] ? GW : FW; for (int i = 0; i < T[t].n; i++) w += lwt_gt(ARG(t, i), d + 1); return w; }
static void gt_add(int t) { if (ISVAR(t) || !T[t].n) return; if (T[t].gr) { if (NGTV == CGTV) { CGTV = CGTV ? 2 * CGTV : 64; GTV = xrealloc(GTV, CGTV * sizeof(int)); } GTV[NGTV++] = t; } for (int i = 0; i < T[t].n; i++) gt_add(ARG(t, i)); }
static int icmp(const void *a, const void *b) { int x = *(const int *)a, y = *(const int *)b; return x < y ? -1 : x > y; }
static int lwt(int t) { if (GTW) return lwt_gt(t, 0); if (!GW) return FW * (T[t].w - T[t].vo) + VW * T[t].vo; int g = gcount(t); return FW * (T[t].w - T[t].vo - g) + GW * g + VW * T[t].vo; }
static int *CB; static long NCB, CCB;
static dtree RH, RB, SH, SU, SG;   /* SH: heads of active non-units, SU: active units */   /* active: eligible heads, eligible body literals; subsumption: heads, first literal of headless */
static int HINTW = 0; static int hint_match(int c); static void hints_on(void);
static int *QW, *QA, *QS2, *QW2; static long NQW, NQA, CQW, CQA, NQS, CQS, NQW2, CQW2;   /* by weight, by age, goal clauses (no head) by weight */
static int clw(int a, int b) { return C[a].w < C[b].w || (C[a].w == C[b].w && C[a].age < C[b].age); }
static int clw2(int a, int b) { return C[a].w2 < C[b].w2 || (C[a].w2 == C[b].w2 && C[a].age < C[b].age); }
static int cla(int a, int b) { return C[a].age < C[b].age; }
static int RREF = -1; static int GOAL1[256], NGOAL1;   /* input goal clauses with one literal */
#define LIT(c, k) (CB[C[c].b0 + (k)])
/* literal selection: a Horn clause whose head is its unique maximal literal resolves on the head;
   any other clause selects its heaviest body literal (the first among equals) and resolves on that
   alone. Selecting a body literal in every clause that has one keeps ordered resolution complete. */
static void eligible(int c) {
    clause *x = &C[c]; x->eh = 0; x->eb = 0;
    if (SELMODE == 7 && x->nb) {   /* E's SelectMaxLComplexAvoidPosPred: with one maximal literal resolve on it unselected, else select a maximal negative literal, ground and most instantiated first, avoiding the head's predicate */
        int n = x->nb + (x->head >= 0), lit[64], maxl[64], nmax = 0;
        for (int i = 0; i < x->nb; i++) lit[i] = LIT(c, i); if (x->head >= 0) lit[x->nb] = x->head;
        for (int i = 0; i < n; i++) { maxl[i] = 1; for (int j = 0; j < n && maxl[i]; j++) if (j != i && kbo(lit[j], lit[i]) == KGT) maxl[i] = 0; nmax += maxl[i]; }
        if (nmax <= 1) { for (int i = 0; i < x->nb; i++) if (maxl[i]) x->eb |= 1ULL << i; if (x->head >= 0 && maxl[x->nb]) x->eh = 1; if (x->eb || x->eh) return; }
        int best = -1; long bk = 0;
        for (int i = 0; i < x->nb; i++) { int a = lit[i];
            long w1 = (maxl[i] ? 0 : 100) + (T[a].f == EQ && ISVAR(ARG(a, 0)) && ISVAR(ARG(a, 1)) ? 0 : 10) + (T[a].gr ? 0 : 1);
            long w2 = -(long)(T[a].w - T[a].vo), w3 = x->head >= 0 && T[x->head].f == T[a].f;
            long k = (w1 * 1000000 + (w2 + 500000)) * 2 + w3;
            if (best < 0 || k < bk) { bk = k; best = i; } }
        x->eb = 1ULL << best; return;
    }
    if ((SELMODE == 8 || SELMODE == 9) && x->nb) {   /* E's selection as E applies it: a clause with a negative literal always selects one, even
                                                         when its head is maximal, so units feed rules forward. 8: SelectNewComplexAHP (lightest ground
                                                         literal, else lightest non-equational, else heaviest equation); 9: the most instantiated literal,
                                                         ground first (SelectComplexG). Ties avoid the head's predicate. Selection keeps ordered resolution complete. */
        int best = 0; long bk = 0;
        for (int i = 0; i < x->nb; i++) { int a = LIT(c, i); long k;
            long w3 = x->head >= 0 && T[x->head].f == T[a].f;
            if (SELMODE == 8) { long w1 = T[a].gr ? 0 : T[a].f != EQ ? 10 : 20, w2 = w1 == 20 ? -T[a].w : T[a].w; k = (w1 * 100000 + (w2 + 50000)) * 2 + w3; }
            else { long w1 = T[a].gr ? 0 : 1, w2 = -(long)(T[a].w - T[a].vo); k = (w1 * 1000000 + (w2 + 500000)) * 2 + w3; }
            if (i == 0 || k < bk) { bk = k; best = i; } }
        x->eb = 1ULL << best; return;
    }
    if (x->head >= 0) {
        int top = 1; for (int i = 0; i < x->nb && top; i++) if (kbo(x->head, LIT(c, i)) != KGT) top = 0;
        if (top) { x->eh = 1; return; }
        if (SELMODE == 4) {   /* no selection while the head is maximal: every maximal literal is eligible */
            int dom = 0; for (int i = 0; i < x->nb && !dom; i++) if (kbo(LIT(c, i), x->head) == KGT) dom = 1;
            if (!dom) {
                x->eh = 1;
                for (int i = 0; i < x->nb; i++) { int m = 1; if (kbo(x->head, LIT(c, i)) == KGT) m = 0;
                    for (int j = 0; j < x->nb && m; j++) if (j != i && kbo(LIT(c, j), LIT(c, i)) == KGT) m = 0;
                    if (m) x->eb |= 1ULL << i; }
                return;
            }
        }
    }
    if (!x->nb) { x->eh = 1; return; }
    if (SELMODE == 5 && x->head >= 0 && T[x->head].f != EQ) x->eh = 1;   /* the head of a non-equational clause stays eligible beside the selected literal: extra inferences, still sound and complete */
    int best = 0;
    if (SELMODE == 6) {   /* E's SelectNewComplexAHP: lightest ground literal, else lightest non-equational one, else heaviest equation; ties avoid the head's predicate */
        long bk = 0;
        for (int i = 0; i < x->nb; i++) { int a = LIT(c, i);
            long w1 = T[a].gr ? 0 : T[a].f != EQ ? 10 : 20, w2 = w1 == 20 ? -T[a].w : T[a].w, w3 = x->head >= 0 && T[x->head].f == T[a].f;
            long k = (w1 * 100000 + (w2 + 50000)) * 2 + w3;
            if (i == 0 || k < bk) { bk = k; best = i; } }
        x->eb = 1ULL << best; return;
    }
    for (int i = 1; i < x->nb; i++) { int a = LIT(c, i), b = LIT(c, best);
        int better = SELMODE == 1 || SELMODE == 5 ? T[a].w < T[b].w : SELMODE == 2 ? (T[a].w - 2 * T[a].vo) > (T[b].w - 2 * T[b].vo) : SELMODE == 3 ? (T[a].gr && !T[b].gr) || (T[a].gr == T[b].gr && T[a].w > T[b].w) : T[a].w > T[b].w;
        if (better) best = i; }
    x->eb = 1ULL << best;
}
/* subsumption of clause d by clause s: one substitution sends s's head to d's head and every body literal of s to some body literal of d; equations match either way round */
static int swap_eq(int a) { int b[2] = { ARG(a, 1), ARG(a, 0) }; return mk(EQ, 2, b); }
static int sub_body(int s, int k, int d, uint64_t used) {   /* multiset: distinct literals of d */
    if (k == C[s].nb) return 1;
    int a = LIT(s, k);
    for (int j = 0; j < C[d].nb; j++) { if (used >> j & 1) continue; int b = LIT(d, j); if (T[b].f != T[a].f || T[b].w < T[a].w) continue;
        for (int sw = 0; sw < (T[a].f == EQ ? 2 : 1); sw++) {
            int m = NTR; if (match(a, sw ? swap_eq(b) : b)) { if (sub_body(s, k + 1, d, used | 1ULL << j)) { undo_to(m); return 1; } NSUBBT++; } undo_to(m); } }
    return 0;
}
static int subsumes(int s, int d) {
    if (C[s].nb > C[d].nb || C[s].sw > C[d].sw) return 0;   /* an instance is never lighter */
    NSUBS++;
    if ((C[s].head >= 0) != 0 && C[d].head < 0) return 0;
    if (C[s].head < 0) { int m = NTR; int ok = sub_body(s, 0, d, 0); undo_to(m); return ok; }
    for (int sw = 0; sw < (T[C[s].head].f == EQ ? 2 : 1); sw++) {
        int m = NTR; int ok = match(C[s].head, sw ? swap_eq(C[d].head) : C[d].head) && sub_body(s, 0, d, 0); undo_to(m); if (ok) return 1; }
    return 0;
}
static int csubsumed(int d) {
    if (C[d].head >= 0)
        for (int sw = 0; sw < (T[C[d].head].f == EQ ? 2 : 1); sw++) { int h = sw ? swap_eq(C[d].head) : C[d].head;
            flatten(h);
            NCAND = 0; dt_gen(&SU, 0, 0); for (long i = 0; i < NCAND; i++) { int s = CAND[i]; if (s != d && C[s].st == 1) { NSUBS++; int m = NTR; int ok = match(C[s].head, h); undo_to(m); if (ok) return 1; } } }
    /* clauses with a body are indexed by their heaviest body literal, which must match one of d's */
    for (int j = 0; j < C[d].nb; j++) for (int sw = 0; sw < (T[LIT(d, j)].f == EQ ? 2 : 1); sw++) { flatten(sw ? swap_eq(LIT(d, j)) : LIT(d, j)); NCAND = 0; dt_gen(&SG, 0, 0);
        for (long i = 0; i < NCAND; i++) { int s = CAND[i]; if (s == d || C[s].st != 1 || C[s].nb > C[d].nb || C[s].sw > C[d].sw) continue; if (subsumes(s, d)) return 1; } }
    return 0;
}
/* equality subsumption: an active unit l = r makes s = t redundant when s and t differ at one
   position only, where they are an instance of l and r (either way round) */
static int eq_pair_known(int a, int b) {
    int e2[2] = { a, b }; int e = mk(EQ, 2, e2);
    for (int sw = 0; sw < 2; sw++) { int q = sw ? swap_eq(e) : e; flatten(q); NCAND = 0; dt_gen(&SU, 0, 0);
        for (long i = 0; i < NCAND; i++) { int s = CAND[i]; if (C[s].st != 1 || T[C[s].head].f != EQ) continue; NSUBS++; int m = NTR; int ok = match(C[s].head, q); undo_to(m); if (ok) return 1; } }
    return 0;
}
static int esubsumed(int c) {
    int h = C[c].head; if (h < 0 || T[h].f != EQ) return 0;
    int a = ARG(h, 0), b = ARG(h, 1);
    for (int depth = 0; depth < 500; depth++) {
        if (a == b) return 0;
        if (depth > 0 && eq_pair_known(a, b)) return 1;
        if (ISVAR(a) || ISVAR(b) || T[a].f != T[b].f || T[a].n != T[b].n) return 0;
        int k = -1, nd = 0; for (int i = 0; i < T[a].n; i++) if (ARG(a, i) != ARG(b, i)) { nd++; k = i; }
        if (nd != 1) return 0;
        a = ARG(a, k); b = ARG(b, k);
    }
    return 0;
}
/* build a clause from literals under bindings, renaming variables jointly; -1 if a tautology */
/* the replacement for a superposition: literal REP_I of the list (-2 the head, -3 none) has the
   subterm at REP_PATH replaced by REP_T under bank REP_B */
static int REP_I = -3, REP_LEN, REP_T, REP_B; static const int *REP_PATH;
static int inst_replace(int t, int b, const int *path, int len) {
    if (len == 0) return inst_rec(REP_T, REP_B);
    deref(&t, &b);
    int a[64]; for (int i = 0; i < T[t].n; i++) a[i] = i == path[0] ? inst_replace(ARG(t, i), b, path + 1, len - 1) : inst_rec(ARG(t, i), b);
    return mk(T[t].f, T[t].n, a);
}
/* E-style clause weights (--ew / --ew2 FW,VW,MT,ML,PM,CM, as E's Refinedweight and
   ConjectureRelativeSymbolWeight): FW per symbol (times CM for a symbol of the conjecture and
   hypotheses), VW per variable; the maximal sides of each equation (a predicate atom is its own
   maximal side, against $true) times MT, maximal literals times ML, the positive literal times PM */
static int EW1 = 0, EW2 = 0; static double EP1[6], EP2[6];
static double eterm(int t, const double *p) { if (ISVAR(t)) return p[1]; double w = p[0] * (GSYM && GSYM[T[t].f] ? p[5] : 1.0); for (int i = 0; i < T[t].n; i++) w += eterm(ARG(t, i), p); return w; }
static double elit(int a, const double *p) {
    if (T[a].f != EQ) return eterm(a, p) * p[2] + p[0];
    int s = ARG(a, 0), t = ARG(a, 1), k = kbo(s, t); double ws = eterm(s, p), wt = eterm(t, p);
    return (k == KLT ? ws : ws * p[2]) + (k == KGT ? wt : wt * p[2]);
}
static int ewt(int c, const double *p) {
    clause *x = &C[c]; int n = 0, lit[64]; for (int i = 0; i < x->nb; i++) lit[n++] = CB[x->b0 + i]; if (x->head >= 0) lit[n++] = x->head;
    double w = 0;
    for (int i = 0; i < n; i++) { int mx = 1; for (int j = 0; j < n && mx; j++) if (j != i && kbo(lit[j], lit[i]) == KGT) mx = 0;
        double l = elit(lit[i], p); if (mx) l *= p[3]; if (x->head >= 0 && i == n - 1) l *= p[4]; w += l; }
    return (int)(10 * w + 0.5);
}
/* E's clause queues (--eh SPEC): segments joined by '/', each "<picks><kind><params>": kind s is
   ConjectureRelativeSymbolWeight with the set of support first (E's SimulateSOS), c the same with no
   priority, n non-goals first, r Refinedweight with the set of support first, R with no priority, f
   FIFO; CRSW params conj,fw,vw,maxterm,maxlit,pos and Refinedweight params fw,vw,maxterm,maxlit,pos.
   Picks go round the queues in proportion to their counts, as in E's weighted round robin. */
static char *MNEG; static long CMNEG; static double MPEN = 3;   /* learned selection, below: clauses scored unlikely */
typedef struct { int pr, w; long age; int c; } hent;
static int NEHQ = 0, EHN[8], ECYC[128], NECYC; static char EHK[8]; static double EHP[8][6];
static hent *EHH[8]; static long NEHH[8], CEHH[8];
static int hlt(const hent *a, const hent *b) { return a->pr != b->pr ? a->pr < b->pr : a->w != b->w ? a->w < b->w : a->age < b->age; }
static void ehpush(int q, hent e) {
    if (NEHH[q] == CEHH[q]) { CEHH[q] = CEHH[q] ? 2 * CEHH[q] : 1024; EHH[q] = xrealloc(EHH[q], CEHH[q] * sizeof(hent)); }
    hent *h = EHH[q]; long i = NEHH[q]++; h[i] = e;
    while (i > 0) { long pa = (i - 1) / 2; if (!hlt(&h[i], &h[pa])) break; hent t = h[i]; h[i] = h[pa]; h[pa] = t; i = pa; }
}
static int ehpop(int q) {
    if (!NEHH[q]) return -1; hent *h = EHH[q]; int top = h[0].c; h[0] = h[--NEHH[q]]; long i = 0, n = NEHH[q];
    for (;;) { long l = 2 * i + 1, r = l + 1, m = i; if (l < n && hlt(&h[l], &h[m])) m = l; if (r < n && hlt(&h[r], &h[m])) m = r; if (m == i) break; hent t = h[i]; h[i] = h[m]; h[m] = t; i = m; }
    return top;
}
static void eh_parse(const char *spec) {
    NEHQ = 0; NECYC = 0; const char *p = spec;
    while (*p && NEHQ < 8) {
        int n = 0; while (*p >= '0' && *p <= '9') n = n * 10 + (*p++ - '0'); if (n <= 0) n = 1;
        char k = *p ? *p++ : 'f'; double v[6] = { 0 }; int nv = 0;
        while (*p && *p != '/' && nv < 6) { v[nv++] = strtod(p, (char **)&p); if (*p == ',') p++; }
        if (*p == '/') p++;
        double *e = EHP[NEHQ];   /* FW,VW,MT,ML,PM,CM */
        if (k == 's' || k == 'c' || k == 'n') { e[5] = v[0]; e[0] = v[1]; e[1] = v[2]; e[2] = v[3]; e[3] = v[4]; e[4] = v[5]; }
        else if (k == 'r' || k == 'R') { e[0] = v[0]; e[1] = v[1]; e[2] = v[2]; e[3] = v[3]; e[4] = v[4]; e[5] = 1; }
        EHK[NEHQ] = k; EHN[NEHQ] = n; NEHQ++;
    }
    /* spread the picks: queue q at slots (j + 0.5) * total / n_q */
    int tot = 0; for (int q = 0; q < NEHQ; q++) tot += EHN[q]; if (tot > 128) tot = 128;
    double nextp[8]; for (int q = 0; q < NEHQ; q++) nextp[q] = 0.5 * tot / EHN[q];
    for (int i = 0; i < tot; i++) { int b = 0; for (int q = 1; q < NEHQ; q++) if (nextp[q] < nextp[b]) b = q; ECYC[NECYC++] = b; nextp[b] += (double)tot / EHN[b]; }
}
static void eh_keep(int c) {
    for (int q = 0; q < NEHQ; q++) { hent e; e.c = c; e.age = C[c].age; char k = EHK[q];
        e.pr = (k == 's' || k == 'r') ? !C[c].sos : k == 'n' ? C[c].head < 0 : 0;
        e.w = k == 'f' ? 0 : ewt(c, EHP[q]); if (C[c].hnt && HINTW) e.w = e.w / HINTW + 1;
        if (c < CMNEG && MNEG[c] && k != 'f') e.w = (int)(e.w * MPEN) + 1;
        ehpush(q, e); }
}
/* ---------------- learned clause selection (HYPER_MODEL, HYPER_DUMP), in the manner of ENIGMA:
   a clause is described by hashed features (each literal's sign and predicate, each parent-child
   symbol pair in its terms, its length, weight and variable count), symbols by name so a model carries
   across problems. A linear model scores the features; a clause scored as unlikely to be in a proof
   gets its weight multiplied by HYPER_MPEN (default 3), so it is picked later, never dropped: the
   search stays complete, only its order changes. HYPER_DUMP writes the features of every given clause
   and whether it was in the proof, for training. */
#define FD (1 << 15)
static uint64_t *SYHS; static int NSYHS;
static uint64_t symh(int f) {
    if (f >= NSYHS) { int n = NSYHS ? NSYHS : 256; while (n <= f) n *= 2; SYHS = xrealloc(SYHS, n * sizeof(uint64_t)); for (int i = NSYHS; i < n; i++) SYHS[i] = 0; NSYHS = n; }
    if (!SYHS[f]) SYHS[f] = hstr(f == EQ ? "=" : SY[f].name, 0) | 1;
    return SYHS[f];
}
static uint64_t fmix(uint64_t a, uint64_t b, uint64_t c) { uint64_t h = a * 0x9E3779B97F4A7C15ULL ^ b; h = (h ^ (h >> 29)) * 0xBF58476D1CE4E5B9ULL ^ c; return h ^ (h >> 32); }
static int FEAT[4096], NFEAT;
static void feat_add(uint64_t h) { if (NFEAT < 4096) FEAT[NFEAT++] = (int)(h & (FD - 1)); }
static void feat_term(int t, uint64_t ph, int sign, int depth) {
    if (ISVAR(t)) { feat_add(fmix(ph, 0x5555, sign)); return; }
    uint64_t sh = symh(T[t].f); feat_add(fmix(ph, sh, sign));
    if (depth < 12) for (int i = 0; i < T[t].n; i++) feat_term(ARG(t, i), sh, sign, depth + 1);
}
static void feat_clause(int c) {
    NFEAT = 0; clause *x = &C[c]; int nv = 0;
    for (int i = -1; i < x->nb; i++) { int a = i < 0 ? x->head : LIT(c, i); if (a < 0) continue; int sign = i < 0 ? 1 : 2;
        uint64_t ph = symh(T[a].f); feat_add(fmix(0, ph, sign)); for (int k = 0; k < T[a].n; k++) feat_term(ARG(a, k), ph, sign, 1); nv += T[a].vo; }
    int lw = 0; for (int w = x->sw; w > 1 && lw < 15; w >>= 1) lw++;   /* the unpenalized weight: the same feature with or without a model */
    feat_add(fmix(0xA1, x->nb < 7 ? x->nb : 7, x->head >= 0)); feat_add(fmix(0xA2, lw, 0)); feat_add(fmix(0xA3, nv < 7 ? nv : 7, 0));
}
static float *MODELW; static float MODELB; static int MODEL_ON = -1;
static void model_load(void) {
    MODEL_ON = 0; const char *p = getenv("HYPER_MODEL"); if (!p || !*p) return;
    FILE *f = fopen(p, "r"); if (!f) return;
    MODELW = xmalloc(FD * sizeof(float)); for (int i = 0; i < FD; i++) MODELW[i] = 0;
    if (fscanf(f, "%f", &MODELB) != 1) { fclose(f); return; }
    int i; float w; while (fscanf(f, "%d %f", &i, &w) == 2) if (i >= 0 && i < FD) MODELW[i] = w;
    fclose(f); MODEL_ON = 1;
    const char *m = getenv("HYPER_MPEN"); if (m) MPEN = atof(m);
}
static void model_apply(int c) {
    if (MODEL_ON < 0) model_load();
    if (c >= CMNEG) { long n = CMNEG ? CMNEG : 4096; while (n <= c) n *= 2; MNEG = xrealloc(MNEG, n); memset(MNEG + CMNEG, 0, n - CMNEG); CMNEG = n; }
    MNEG[c] = 0;
    if (!MODEL_ON) return;
    feat_clause(c); float sc = MODELB; for (int i = 0; i < NFEAT; i++) sc += MODELW[FEAT[i]];
    if (sc < 0) { MNEG[c] = 1; C[c].w = (int)(C[c].w * MPEN) + 1; C[c].w2 = (int)(C[c].w2 * MPEN) + 1; }
}
static char *GVN; static long CGVN;
static void mark_given(int c) { if (c >= CGVN) { long n = CGVN ? CGVN : 4096; while (n <= c) n *= 2; GVN = xrealloc(GVN, n); memset(GVN + CGVN, 0, n - CGVN); CGVN = n; } GVN[c] = 1; }
static void put_term(FILE *f, int t);
static void dump_given(const char *inproof) {
    const char *p = getenv("HYPER_DUMP"); if (!p || !*p) return;
    FILE *f = fopen(p, "a"); if (!f) return;
    for (int c = 0; c < NC; c++) { if (c >= CGVN || !GVN[c]) continue;
        fprintf(f, "%d\t", inproof ? inproof[c] : 0);
        if (C[c].head >= 0) put_term(f, C[c].head); else fputs("null", f); fputs("\t[", f);
        for (int i = 0; i < C[c].nb; i++) { if (i) fputc(',', f); put_term(f, LIT(c, i)); } fputs("]\t", f);
        feat_clause(c); for (int i = 0; i < NFEAT; i++) fprintf(f, "%s%d", i ? " " : "", FEAT[i]); fputc('\n', f); }
    fclose(f);
}
static void set_w0(int c);
static void set_w(int c) { set_w0(c); C[c].sw = C[c].w; model_apply(c); }   /* sw: the weight before any selection penalty or bonus, for the filters that compare weights */
static void set_w0(int c) {
    clause *x = &C[c]; int h = x->head, nb = x->nb; const int *b = CB + x->b0;
    if (EW1 || EW2) { if (EW1) x->w = ewt(c, EP1); else { x->w = h >= 0 ? (int)(HM * lwt(h)) : 0; for (int i = 0; i < nb; i++) x->w += lwt(b[i]); x->w += LP * nb; }
        x->w2 = 0; if (W2ON) { if (EW2) x->w2 = ewt(c, EP2); else { x->w2 = h >= 0 ? (int)(HM * lwt2(h)) : 0; for (int i = 0; i < nb; i++) x->w2 += lwt2(b[i]); x->w2 += LP * nb; } }
        return; }
    x->w = h >= 0 ? (int)(HM * lwt(h)) : 0; for (int i = 0; i < nb; i++) x->w += lwt(b[i]); x->w += LP * nb;
    x->w2 = 0; if (W2ON) { x->w2 = h >= 0 ? (int)(HM * lwt2(h)) : 0; for (int i = 0; i < nb; i++) x->w2 += lwt2(b[i]); x->w2 += LP * nb; }
}
static int new_clause(int hd, int hb, int *lits, int *banks, int n, int p1, int p2, int lit, int src) {
    RMN = 0; int h = hd >= 0 ? (REP_I == -2 ? inst_replace(hd, hb, REP_PATH, REP_LEN) : inst_rec(hd, hb)) : -1; int b[1024], nb = 0;
    if (n > 1000) return -1;
    if (h >= 0 && T[h].f == EQ && ARG(h, 0) == ARG(h, 1)) return -1;   /* t = t holds */
    for (int i = 0; i < n; i++) { int a = i == REP_I ? inst_replace(lits[i], banks[i], REP_PATH, REP_LEN) : inst_rec(lits[i], banks[i]); int dup = 0; for (int j = 0; j < nb; j++) if (b[j] == a) dup = 1; if (!dup) b[nb++] = a; if (a == h) return -1; }
    if (nb > 62) return -1;
    if (NC == CC) { CC = CC ? CC * 2 : 4096; C = xrealloc(C, CC * sizeof(clause)); }
    if (NCB + nb > CCB) { while (NCB + nb > CCB) CCB = CCB ? CCB * 2 : 1 << 16; CB = xrealloc(CB, CCB * sizeof(int)); }
    int c = NC++; clause *x = &C[c]; x->head = h; x->nb = nb; x->b0 = (int)NCB; memcpy(CB + NCB, b, nb * sizeof(int)); NCB += nb;
    set_w(c);
    x->p1 = p1; x->p2 = p2; x->lit = lit; x->src = src; x->age = AGE++; x->st = 0; x->kind = 0; x->dir = 0; x->sim = 0; x->hnt = 0; x->pp0 = 0; x->plen = 0;
    x->sos = src >= 0 ? (char)R[src].conj : (char)((p1 >= 0 && C[p1].sos) || (p2 >= 0 && C[p2].sos));
    return c;
}
static char *KEPTF; static long CKEPTF;
static void keep_clause(int c) {
    if (C[c].head < 0 && C[c].nb == 0) { RREF = c; return; }
    if (c >= CKEPTF) { long n = CKEPTF ? CKEPTF : 1 << 16; while (n <= c) n *= 2; KEPTF = xrealloc(KEPTF, n); memset(KEPTF + CKEPTF, 0, n - CKEPTF); CKEPTF = n; }
    KEPTF[c] = 1;
    if (NEHQ) eh_keep(c);
    hpush(&QW, &NQW, &CQW, c, clw); hpush(&QA, &NQA, &CQA, c, cla); if (SOSM ? C[c].sos : C[c].head < 0) hpush(&QS2, &NQS, &CQS, c, clw); if (W2ON) hpush(&QW2, &NQW2, &CQW2, c, clw2); KEPTN++;
}
static void finish(int c);
static void resolvent(int hc, int bc, int k) {   /* head of hc (bank 1) against body literal k of bc (bank 2), unified already */
    GENERATED++;
    int lits[1024], banks[1024], n = 0;
    for (int i = 0; i < C[bc].nb && n < 1000; i++) if (i != k) { lits[n] = LIT(bc, i); banks[n++] = 2; }
    for (int i = 0; i < C[hc].nb && n < 1000; i++) { lits[n] = LIT(hc, i); banks[n++] = 1; }
    int c = new_clause(C[bc].head, 2, lits, banks, n, hc, bc, k, -1);
    if (c < 0) return;
    finish(c);
}
/* ---------------- equality: superposition and equality resolution (--res with = in the input).
   From an eligible positive equation l = r (l not smaller than r, l not a variable) into a
   non-variable subterm of an eligible literal of another clause: replace it by r under the
   unifier and add the equation's body. Equality resolution removes an eligible negative
   equation s = t whose sides unify. With resolution this is complete for Horn clauses. */
typedef struct { int c, slot, pp0, plen; } spos;   /* slot -1 the head, k body literal k */
static spos *SP; static int NSP, CSP;
static int *PB; static long NPB, CPB;
static dtree RSUB, RHE, RALL;   /* RALL: every position of every active clause, for backward demodulation */
static dtree *POS_TREE;
static int PTMP[512];
static int lit_of(int c, int slot) { return slot < 0 ? C[c].head : LIT(c, slot); }
static int sub_at(int t, const int *path, int len) { for (int i = 0; i < len; i++) t = ARG(t, path[i]); return t; }
static int savepath(const int *p, int len) {
    if (NPB + len > CPB) { while (NPB + len > CPB) CPB = CPB ? CPB * 2 : 1 << 16; PB = xrealloc(PB, CPB * sizeof(int)); }
    memcpy(PB + NPB, p, len * sizeof(int)); NPB += len; return (int)(NPB - len);
}
static void pos_rec(int c, int slot, int t, int depth) {
    if (ISVAR(t) || depth > 500) return;
    if (NSP == CSP) { CSP = CSP ? CSP * 2 : 4096; SP = xrealloc(SP, CSP * sizeof(spos)); }
    int id = NSP++; SP[id].c = c; SP[id].slot = slot; SP[id].plen = depth; SP[id].pp0 = savepath(PTMP, depth);
    dt_insert(POS_TREE, t, id);
    for (int j = 0; j < T[t].n; j++) { PTMP[depth] = j; pos_rec(c, slot, ARG(t, j), depth + 1); }
}
static void add_positions_to(dtree *d, int c, int slot) { POS_TREE = d; int a = lit_of(c, slot); for (int i = 0; i < T[a].n; i++) { PTMP[0] = i; pos_rec(c, slot, ARG(a, i), 1); } }
static void add_positions(int c, int slot) { add_positions_to(&RSUB, c, slot); }
/* simultaneous superposition (--sim 1, E's ParamodSim): every other occurrence of the instance u of
   the rewritten subterm in the new clause is replaced by the instance v of the other side too, which
   is sound under the same equation instance. The checker redoes it (step field "sim"). */
static int SIMM = 0;
static int rall(int t, int u, int v) {
    if (t == u) return v; if (ISVAR(t) || T[t].n == 0) return t;
    int a[64], ch = 0; for (int i = 0; i < T[t].n; i++) { a[i] = rall(ARG(t, i), u, v); ch |= a[i] != ARG(t, i); }
    return ch ? mk(T[t].f, T[t].n, a) : t;
}
static int sim_rewrite(int c, int ic, int fc, int slot, const int *path, int len, int dir) {   /* -1 if c became a tautology or too long (removed) */
    /* only literals from the target clause are rewritten: the equation's own conditions stay as they are,
       since rewriting them by the equation they guard would be unsound */
    int u = inst_rec(sub_at(lit_of(ic, slot), path, len), 2), v = inst_rec(ARG(C[fc].head, 1 - dir), 1); if (u == v) return 0;
    REP_T = ARG(C[fc].head, 1 - dir); REP_B = 1; REP_PATH = path; REP_LEN = len;
    int h = -1, ch = 0;
    if (C[ic].head >= 0) { int h0 = slot < 0 ? inst_replace(C[ic].head, 2, path, len) : inst_rec(C[ic].head, 2); h = rall(h0, u, v); ch |= h != h0; }
    int b[64], nb = 0;
    for (int i = 0; i < C[ic].nb; i++) { int a0 = i == slot ? inst_replace(LIT(ic, i), 2, path, len) : inst_rec(LIT(ic, i), 2), a = rall(a0, u, v); ch |= a != a0;
        int dup = 0; for (int j = 0; j < nb; j++) if (b[j] == a) dup = 1; if (!dup) { if (nb == 62) return -1; b[nb++] = a; } }
    for (int i = 0; i < C[fc].nb; i++) { int a = inst_rec(LIT(fc, i), 1); int dup = 0; for (int j = 0; j < nb; j++) if (b[j] == a) dup = 1; if (!dup) { if (nb == 62) return -1; b[nb++] = a; } }
    REP_I = -3;
    if (!ch) return 0;
    clause *x = &C[c];
    int taut = h >= 0 && T[h].f == EQ && ARG(h, 0) == ARG(h, 1); for (int i = 0; i < nb; i++) if (b[i] == h) taut = 1;
    if (taut) { if (c == NC - 1) { NCB = x->b0; NC--; } return -1; }
    if (c != NC - 1) return 0;   /* only the newest clause can be rewritten in place */
    if (NCB - x->nb + nb > CCB) { while (NCB - x->nb + nb > CCB) CCB *= 2; CB = xrealloc(CB, CCB * sizeof(int)); }
    x->head = h; memcpy(CB + x->b0, b, nb * sizeof(int)); NCB = x->b0 + nb; x->nb = nb; x->sim = 1; set_w(c);
    return 0;
}
static long NSUPC, NRESC, NEQRC;
static void superpose(int fc, int dir, int rec) {   /* fc in bank 1, the target in bank 2, unified already */
    GENERATED++; NSUPC++;
    int ic = SP[rec].c, slot = SP[rec].slot, len = SP[rec].plen; int path[512]; memcpy(path, PB + SP[rec].pp0, len * sizeof(int));   /* PB may move */
    int lits[1024], banks[1024], n = 0;
    for (int i = 0; i < C[ic].nb && n < 1000; i++) { lits[n] = LIT(ic, i); banks[n++] = 2; }
    for (int i = 0; i < C[fc].nb && n < 1000; i++) { lits[n] = LIT(fc, i); banks[n++] = 1; }
    REP_I = slot < 0 ? -2 : slot; REP_PATH = path; REP_LEN = len; REP_T = ARG(C[fc].head, 1 - dir); REP_B = 1;
    int c = new_clause(C[ic].head, 2, lits, banks, n, fc, ic, slot, -1);
    REP_I = -3;
    if (c < 0) return;
    if (SIMM && sim_rewrite(c, ic, fc, slot, path, len, dir) < 0) return;
    C[c].kind = 1; C[c].dir = dir; C[c].pp0 = savepath(path, len); C[c].plen = len;
    finish(c);
}
static void eq_resolve(int g, int k) {   /* sides of body literal k unified in bank 1 */
    GENERATED++; NEQRC++;
    int lits[1024], banks[1024], n = 0;
    for (int i = 0; i < C[g].nb; i++) if (i != k) { lits[n] = LIT(g, i); banks[n++] = 1; }
    int c = new_clause(C[g].head, 1, lits, banks, n, g, -1, k, -1);
    if (c < 0) return;
    C[c].kind = 2;
    finish(c);
}
/* forward demodulation by active oriented unit equations l = r (l > r in the order, so every
   instance is oriented too): each rewrite is recorded as a superposition step with that unit */
static dtree RDEM;
static int ORW = 1, ORW0 = 1;
static int inst_nr(int t, int b) {   /* instantiate without renaming; an unbound variable of bank MB becomes a fresh one */
    deref(&t, &b);
    if (ISVAR(t)) return b == MB ? mkvar(MAXV - 1 - VNO(t)) : t;
    if (!T[t].n) return t;
    int a[64]; for (int i = 0; i < T[t].n; i++) a[i] = inst_nr(ARG(t, i), b);
    return mk(T[t].f, T[t].n, a);
}
static int wsub(int t) {   /* KBO weight of t under the match bindings of bank MB, without building it */
    if (T[t].gr) return kw(t);
    if (ISVAR(t)) { int u = BT[MB][VNO(t)]; return u >= 0 ? kw(u) : 1; }
    int w = KWON && T[t].f < NSFREQ ? SWT[T[t].f] : 1; for (int i = 0; i < T[t].n; i++) w += wsub(ARG(t, i)); return w;
}
/* a term found irreducible stays irreducible under the rules it was checked against (rules are
   only ever retired otherwise), so terms, being shared, remember how many rules they were checked
   against (NFV, plus one) and a later check of the same term tries only the rules added since */
static int *NFV; static long CNFV; static int *RL; static int NRL, CRL;
static void add_rule_dem(int l, int code) { dt_insert(&RDEM, l, code); if (NRL == CRL) { CRL = CRL ? CRL * 2 : 1024; RL = xrealloc(RL, CRL * sizeof(int)); } RL[NRL++] = code; }
static int dem_try(int t, int code, int depth, int *u, int *d) {
    int c = code / 2, dd = code % 2; if (C[c].st != 1) return -1;
    int m = NTR; if (match(ARG(C[c].head, dd), t)) {
        /* an unorientable unit rewrites only where its instance decreases (ordered rewriting) */
        int rr = ARG(C[c].head, 1 - dd);
        if (kbo(ARG(C[c].head, dd), rr) == KGT || (wsub(rr) <= kw(t) && kbo(t, inst_nr(rr, MB)) == KGT)) { *u = c; *d = dd; return depth; } }
    undo_to(m); return -1;
}
static int dem_find_q(int t, int qi, int depth, int *u, int *d) {   /* t flattened at query index qi */
    if (ISVAR(t) || depth > 500) return -1;
    int done = t < CNFV ? NFV[t] - 1 : -1;
    if (done == NRL) return -1;
    if (done < 0) {
        QEND = QE[qi]; NCAND = 0; dt_gen(&RDEM, 0, qi);
        for (long i = 0; i < NCAND; i++) { int r = dem_try(t, CAND[i], depth, u, d); if (r >= 0) return r; }
    } else for (int k = done; k < NRL; k++) { int r = dem_try(t, RL[k], depth, u, d); if (r >= 0) return r; }
    for (int j = 0, q = qi + 1; j < T[t].n; j++, q = QE[q]) { PTMP[depth] = j; int r = dem_find_q(ARG(t, j), q, depth + 1, u, d); if (r >= 0) return r; }
    if (t >= CNFV) { long n = CNFV ? CNFV : 1 << 16; while (n <= t) n *= 2; NFV = xrealloc(NFV, n * sizeof(int)); memset(NFV + CNFV, 0, (n - CNFV) * sizeof(int)); CNFV = n; }
    NFV[t] = NRL + 1;
    return -1;
}
static int dem_find(int t, int depth, int *u, int *d) {   /* outermost first; PTMP holds the path */
    if (ISVAR(t) || (t < CNFV && NFV[t] - 1 == NRL)) return -1;
    flatten(t); return dem_find_q(t, 0, depth, u, d);
}
static int demod(int c) {
    int start_nc = NC; long start_cb = NCB; (void)start_nc; (void)start_cb;
    for (int steps = 0; steps < 1000; steps++) {
        int slot = -2, u = -1, d = 0, len = -1, m = NTR;
        MATCH_BANK = 3;
        if (C[c].head >= 0) { int a = C[c].head; for (int i = 0; i < T[a].n && len < 0; i++) { PTMP[0] = i; len = dem_find(ARG(a, i), 1, &u, &d); } if (len >= 0) slot = -1; }
        for (int k = 0; k < C[c].nb && len < 0; k++) { int a = LIT(c, k); for (int i = 0; i < T[a].n && len < 0; i++) { PTMP[0] = i; len = dem_find(ARG(a, i), 1, &u, &d); } if (len >= 0) slot = k; }
        MATCH_BANK = 0;
        if (len < 0) { undo_to(m); return c; }
        int path[512]; memcpy(path, PTMP, len * sizeof(int));
        int lits[64], banks[64], n = C[c].nb; for (int i = 0; i < n; i++) { lits[i] = LIT(c, i); banks[i] = 3; }
        REP_I = slot < 0 ? -2 : slot; REP_PATH = path; REP_LEN = len; REP_T = ARG(C[u].head, 1 - d); REP_B = MB;
        int c2 = new_clause(C[c].head, 3, lits, banks, n, u, c, slot, -1);
        REP_I = -3; undo_to(m);
        if (c2 < 0) return -1;   /* became a tautology */
        C[c2].kind = 1; C[c2].dir = d; C[c2].pp0 = savepath(path, len); C[c2].plen = len; C[c2].st = 3;   /* 3: a step on the way */
        c = c2;
    }
    return c;
}
/* the ordering side conditions of superposition, on the instances: r must not exceed l, and a
   target equation is entered on a side the other side does not exceed */
static int inst_free(int t, int b) { RMN = 0; return inst_rec(t, b); }
static int sup_ok(int fc, int dir, int rec) {
    /* both sides are instantiated with one renaming, so shared variables stay shared */
    int h = C[fc].head; int l = inst_free(ARG(h, dir), 1), r = inst_rec(ARG(h, 1 - dir), 1);
    if (kbo(r, l) == KGT) return 0;
    spos *q = &SP[rec]; int tl = lit_of(q->c, q->slot);
    if (T[tl].f == EQ) { int side = PB[q->pp0]; int a = inst_free(ARG(tl, side), 2), o = inst_rec(ARG(tl, 1 - side), 2); if (kbo(o, a) == KGT) return 0; }
    return 1;
}
/* unit simplification: a body literal that is an instance of an active positive unit, or an
   equation t = t, is deleted. Each deletion is recorded as the binary resolvent with that unit
   (which binds only the unit's variables) or as equality resolution with no unifier. */
static int USIMP = 1, ESUB = 1;
static int simplify_lits(int c) {
    for (int pass = 0; pass < 64; pass++) {
        int del = -1, by = -1, kind = 0;
        for (int k = 0; k < C[c].nb && del < 0; k++) { int a = LIT(c, k);
            if (T[a].f == EQ && ARG(a, 0) == ARG(a, 1)) { del = k; kind = 2; break; }
            for (int sw = 0; sw < (T[a].f == EQ ? 2 : 1) && del < 0; sw++) { int a2 = sw ? swap_eq(a) : a;
                flatten(a2); NCAND = 0; dt_gen(&SU, 0, 0);
                for (long i = 0; i < NCAND; i++) { int s = CAND[i]; if (C[s].st != 1) continue; int m = NTR; int ok = match(C[s].head, a2); undo_to(m); if (ok) { del = k; by = s; break; } } } }
        if (del < 0) return c;
        int lits[64], banks[64], n = 0; for (int i = 0; i < C[c].nb; i++) if (i != del) { lits[n] = LIT(c, i); banks[n++] = 3; }
        int c2 = kind == 2 ? new_clause(C[c].head, 3, lits, banks, n, c, -1, del, -1) : new_clause(C[c].head, 3, lits, banks, n, by, c, del, -1);
        if (c2 < 0) return -1;
        C[c2].kind = kind; C[c2].st = 3; c = c2;
    }
    return c;
}
/* every new clause ends here: refutation, weight bound, demodulation, subsumption, kept */
static void finish(int c) {
    if (C[c].head < 0 && C[c].nb == 0) { RREF = c; return; }
    if (HAS_EQ) { int c2 = demod(c); if (c2 < 0) return; c = c2; C[c].st = 0;
        if (C[c].head < 0 && C[c].nb == 0) { RREF = c; return; }
    }
    if (USIMP) { int c3 = simplify_lits(c); if (c3 < 0) return; if (c3 != c) { c = c3; C[c].st = 0; if (C[c].head < 0 && C[c].nb == 0) { RREF = c; return; } } }
    if (MAXW && C[c].sw > MAXW) { DROPPED = 1; return; }
    if (csubsumed(c)) { SUBS_FWD++; return; }
    if (HAS_EQ && ESUB && esubsumed(c)) { SUBS_FWD++; return; }
    if (HINTW && hint_match(c)) { C[c].hnt = 1; C[c].w = C[c].w / HINTW + 1; C[c].w2 = C[c].w2 / HINTW + 1; }
    keep_clause(c);
    /* a positive unit that unifies with a one-literal goal refutes at once */
    if (C[c].head >= 0 && C[c].nb == 0)
        for (int i = 0; i < NGOAL1 && RREF < 0; i++) { int g = GOAL1[i]; int m = NTR;
            if (UNI(C[c].head, 4, LIT(g, 0), 5)) { int e = new_clause(-1, 0, NULL, NULL, 0, c, g, 0, -1); if (e >= 0) RREF = e; }
            undo_to(m); }
}
/* backward demodulation: active clauses with an instance of l are retired and come back rewritten */
static void back_demod(int u, int l) {
    flatten(l); NCAND = 0; dt_inst(&RALL, 0, 0);
    long n = NCAND; int *cs = xmalloc((n + 1) * sizeof(int)); memcpy(cs, CAND, n * sizeof(int));
    for (long i = 0; i < n && RREF < 0; i++) { spos *q = &SP[cs[i]]; int c = q->c; if (c == u || C[c].st != 1) continue;
        int sub = sub_at(lit_of(c, q->slot), PB + q->pp0, q->plen);
        int m = NTR; int ok = match(l, sub); undo_to(m); if (!ok) continue;
        C[c].st = 2; SUBS_BWD++;
        int c2 = demod(c); if (c2 < 0 || c2 == c) continue;
        C[c2].st = 0; finish(c2);
    }
    free(cs);
}
static void eq_give(int g) {
    /* index g: its eligible literals' positions, and its eligible equation sides */
    if (C[g].eh) add_positions(g, -1);
    for (int k = 0; k < C[g].nb; k++) if (C[g].eb >> k & 1) add_positions(g, k);
    if (C[g].head >= 0) add_positions_to(&RALL, g, -1);
    for (int k = 0; k < C[g].nb; k++) add_positions_to(&RALL, g, k);
    int h = C[g].head;
    if (C[g].eh && h >= 0 && T[h].f == EQ)
        for (int d = 0; d < 2; d++) { int l = ARG(h, d), r = ARG(h, 1 - d); if (!ISVAR(l) && kbo(r, l) != KGT) dt_insert(&RHE, l, g * 2 + d);
            if (!C[g].nb && !ISVAR(l)) { int o = kbo(l, r); if (o == KGT) { add_rule_dem(l, g * 2 + d); back_demod(g, l); } else if (ORW && o == KINC) add_rule_dem(l, g * 2 + d); } }
    /* from g into active positions (g's own included) */
    if (C[g].eh && h >= 0 && T[h].f == EQ)
        for (int d = 0; d < 2 && RREF < 0; d++) {
            int l = ARG(h, d), r = ARG(h, 1 - d); if (ISVAR(l) || kbo(r, l) == KGT) continue;
            flatten(l); NCAND = 0; dt_unif(&RSUB, 0, 0);
            long n = NCAND; int *cs = xmalloc((n + 1) * sizeof(int)); memcpy(cs, CAND, n * sizeof(int));
            for (long i = 0; i < n && RREF < 0; i++) { spos *q = &SP[cs[i]]; if (C[q->c].st != 1) continue;
                int sub = sub_at(lit_of(q->c, q->slot), PB + q->pp0, q->plen);
                int m = NTR; if (UNI(l, 1, sub, 2) && sup_ok(g, d, cs[i])) superpose(g, d, cs[i]); undo_to(m); }
            free(cs);
        }
    /* from active equations into g's positions */
    for (int rec = 0; rec < NSP && RREF < 0; rec++) { if (SP[rec].c != g) continue;
        int sub = sub_at(lit_of(g, SP[rec].slot), PB + SP[rec].pp0, SP[rec].plen);
        flatten(sub); NCAND = 0; dt_unif(&RHE, 0, 0);
        long n = NCAND; int *cs = xmalloc((n + 1) * sizeof(int)); memcpy(cs, CAND, n * sizeof(int));
        for (long i = 0; i < n && RREF < 0; i++) { int fc = cs[i] / 2, d = cs[i] % 2; if (fc == g || C[fc].st != 1) continue;
            int m = NTR; if (UNI(ARG(C[fc].head, d), 1, sub, 2) && sup_ok(fc, d, rec)) superpose(fc, d, rec); undo_to(m); }
        free(cs);
    }
    /* equality resolution on g's eligible negative equations */
    for (int k = 0; k < C[g].nb && RREF < 0; k++) if ((C[g].eb >> k & 1) && T[LIT(g, k)].f == EQ) {
        int a = LIT(g, k); int m = NTR; if (UNI(ARG(a, 0), 1, ARG(a, 1), 1)) eq_resolve(g, k); undo_to(m);
    }
}
static void res_give(int g) {
    if (HAS_EQ) { int g2 = demod(g); if (g2 < 0) { C[g].st = 2; return; } if (g2 != g) { C[g].st = 2; g = g2; C[g].st = 0; if (C[g].head < 0 && C[g].nb == 0) { RREF = g; return; } } }
    if (USIMP) { int g2 = simplify_lits(g); if (g2 < 0) { C[g].st = 2; return; } if (g2 != g) { C[g].st = 2; g = g2; C[g].st = 0; if (C[g].head < 0 && C[g].nb == 0) { RREF = g; return; } } }
    if (csubsumed(g) || (HAS_EQ && ESUB && esubsumed(g))) { C[g].st = 2; SUBS_FWD++; return; }
    eligible(g);
    /* backward subsumption among active clauses */
    if (C[g].head >= 0) for (int sw = 0; sw < (T[C[g].head].f == EQ ? 2 : 1); sw++) { flatten(sw ? swap_eq(C[g].head) : C[g].head); NCAND = 0; dt_inst(&SH, 0, 0); if (!C[g].nb) dt_inst(&SU, 0, 0); for (long i = 0; i < NCAND; i++) { int s = CAND[i]; if (s != g && C[s].st == 1 && subsumes(g, s)) { C[s].st = 2; SUBS_BWD++; } } }
    C[g].st = 1; GIVEN++; mark_given(g);
    if (C[g].head >= 0) dt_insert(C[g].nb ? &SH : &SU, C[g].head, g);   /* SH serves backward subsumption */
    if (C[g].nb) { int key = 0; for (int k = 1; k < C[g].nb; k++) if (T[LIT(g, k)].w > T[LIT(g, key)].w) key = k; dt_insert(&SG, LIT(g, key), g); }
    if (C[g].eh) dt_insert(&RH, C[g].head, g);
    for (int k = 0; k < C[g].nb; k++) if (C[g].eb >> k & 1) dt_insert(&RB, LIT(g, k), g * 64 + k);
    /* g's eligible body literals against active eligible heads */
    for (int k = 0; k < C[g].nb && RREF < 0; k++) if (C[g].eb >> k & 1) {
        flatten(LIT(g, k)); NCAND = 0; dt_unif(&RH, 0, 0);
        long n = NCAND; int *cs = xmalloc((n + 1) * sizeof(int)); memcpy(cs, CAND, n * sizeof(int));
        for (long i = 0; i < n && RREF < 0; i++) { int h = cs[i]; if (C[h].st != 1) continue; int m = NTR; if (UNI(C[h].head, 1, LIT(g, k), 2)) resolvent(h, g, k); undo_to(m); if (C[g].st != 1) break; }
        free(cs);
    }
    /* g's eligible head against active eligible body literals */
    if (C[g].eh && RREF < 0) {
        flatten(C[g].head); NCAND = 0; dt_unif(&RB, 0, 0);
        long n = NCAND; int *cs = xmalloc((n + 1) * sizeof(int)); memcpy(cs, CAND, n * sizeof(int));
        for (long i = 0; i < n && RREF < 0; i++) { int b = cs[i] / 64, k = cs[i] % 64; if (C[b].st != 1 || b == g) continue; int m = NTR; if (UNI(C[g].head, 1, LIT(b, k), 2)) resolvent(g, b, k); undo_to(m); }
        free(cs);
    }
    if (HAS_EQ && RREF < 0 && C[g].st == 1) eq_give(g);
}
static void put_clause(FILE *f, int c) {
    fprintf(f, "{\"id\":%d,\"head\":", c); if (C[c].head >= 0) put_term(f, C[c].head); else fputs("null", f);
    fputs(",\"body\":[", f); for (int i = 0; i < C[c].nb; i++) { if (i) fputc(',', f); put_term(f, LIT(c, i)); } fputc(']', f);
    if (C[c].src >= 0) { fputs(",\"input\":", f); put_str(f, SY[R[C[c].src].name].name); put_unfold(f); put_lemma_proof(f, C[c].src); }
    else if (C[c].kind == 1) { fprintf(f, ",\"rule\":\"sup\",\"from\":[%d,%d,%d],\"dir\":%d,\"path\":[", C[c].p1, C[c].p2, C[c].lit, C[c].dir);
        for (int i = 0; i < C[c].plen; i++) fprintf(f, "%s%d", i ? "," : "", PB[C[c].pp0 + i]);
        fputc(']', f); if (C[c].sim) fputs(",\"sim\":1", f); }
    else if (C[c].kind == 2) fprintf(f, ",\"rule\":\"eqres\",\"from\":[%d,%d]", C[c].p1, C[c].lit);
    else fprintf(f, ",\"from\":[%d,%d,%d]", C[c].p1, C[c].p2, C[c].lit);
    fputc('}', f);
}
static char *CNEED;
static void cneed(int c) { if (CNEED[c]) return; CNEED[c] = 1; if (C[c].src < 0) { cneed(C[c].p1); if (C[c].kind != 2) cneed(C[c].p2); } }
static long res_proof(FILE *f) {
    CNEED = xmalloc(NC + 1); memset(CNEED, 0, NC + 1); cneed(RREF);
    long n = 0; if (f) fputc('[', f);
    for (int c = 0; c < NC; c++) if (CNEED[c]) { if (f) { if (n) fputs(",\n", f); put_clause(f, c); } n++; }
    if (f) fputs("]\n", f);
    return n;
}
static int CYCLE[64] = { 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, CYCLE_N = 20;   /* goal, weight, goal, then weight: picking by weight alone is fair, since finitely many clauses up to renaming have a given weight, and age picks drag in heavy clauses */

/* ---------------- ground check (as E's periodic SAT check). Every live clause, active or kept,
   is grounded by sending all its variables to one constant c; the ground clauses are Horn, so
   unit propagation decides them in linear time. Equations are atoms read either way round, and
   t = t holds. A propositional refutation is turned into binary resolution steps (and equality
   resolution for t = t) between the original clauses: the grounding unifies each literal with the
   fact that satisfied it, so their most general unifier exists, and it sends variables only to
   variables or to c, so the remaining literals still ground to the same atoms. */
static int SATC = 0, GCONST = -1;   /* --satc 1 turns the ground check on */
static int *GMEMO, *GSTAMP; static long CGM; static int GST;
static void gm_grow(void) { if (NT > CGM) { long n = CGM ? CGM : 1 << 16; while (n < NT) n *= 2; GMEMO = xrealloc(GMEMO, n * sizeof(int)); GSTAMP = xrealloc(GSTAMP, n * sizeof(int)); memset(GSTAMP + CGM, 0, (n - CGM) * sizeof(int)); CGM = n; } }
static int gground(int t) {
    if (ISVAR(t)) return GCONST;
    if (T[t].gr) return t;
    if (t < CGM && GSTAMP[t] == GST) return GMEMO[t];
    int n = T[t].n, a[64]; for (int i = 0; i < n; i++) a[i] = gground(ARG(t, i));
    int r = mk(T[t].f, n, a);
    gm_grow(); GSTAMP[t] = GST; GMEMO[t] = r; return r;
}
static int gatom(int a) {   /* ground atom, equations with sides ordered; -2 for t = t */
    int g = gground(a);
    if (T[g].f == EQ) { int l = ARG(g, 0), r = ARG(g, 1); if (l == r) return -2; if (l > r) { int b[2] = { r, l }; g = mk(EQ, 2, b); } }
    return g;
}
static int *AT_ST, *AT_REASON, *AT_HEAD, *AT_PROOF; static long CAT; static int ATS;
static int *OC_X, *OC_NEXT; static long NOC, COC;
static int *GHD, *GCNT; static long CGX;
static int *AQ; static long NAQ, CAQ;
static void at_grow(void) { if (NT > CAT) { long n = CAT ? CAT : 1 << 16; while (n < NT) n *= 2;
    AT_ST = xrealloc(AT_ST, n * sizeof(int)); AT_REASON = xrealloc(AT_REASON, n * sizeof(int)); AT_HEAD = xrealloc(AT_HEAD, n * sizeof(int)); AT_PROOF = xrealloc(AT_PROOF, n * sizeof(int));
    for (long i = CAT; i < n; i++) AT_ST[i] = 0; CAT = n; } }
/* stamps: AT_ST[a] == ATS*4+1 true, ATS*4+2 has occurrence list, ATS*4+3 both; kept as separate bits below */
static int at_true(int a) { return a < CAT && AT_ST[a] >= ATS * 4 && (AT_ST[a] - ATS * 4) & 1; }
static void at_touch(int a) { at_grow(); if (AT_ST[a] < ATS * 4) { AT_ST[a] = ATS * 4; AT_HEAD[a] = -1; } }
static int sat_unsat;
static void at_set(int a, int x) { at_touch(a); if ((AT_ST[a] - ATS * 4) & 1) return; AT_ST[a] |= 1; AT_REASON[a] = x; AT_PROOF[a] = -1;
    if (NAQ == CAQ) { CAQ = CAQ ? CAQ * 2 : 4096; AQ = xrealloc(AQ, CAQ * sizeof(int)); } AQ[NAQ++] = a; }
static int sat_fail;
static int unit_proof(int a);
static int derive_ground(int x) {   /* resolve away every body literal of x with the facts; the unit or empty clause */
    int cur = x;
    for (int guard = 0; C[cur].nb > 0 && guard < 1000; guard++) {
        int L = LIT(cur, 0), b = gatom(L), m = NTR, c2;
        int lits[64], banks[64], n = 0;
        if (b == -2) {
            if (!unify(ARG(L, 0), 1, ARG(L, 1), 1)) { undo_to(m); sat_fail = 1; return -1; }
            for (int i = 1; i < C[cur].nb; i++) { lits[n] = LIT(cur, i); banks[n++] = 1; }
            c2 = new_clause(C[cur].head, 1, lits, banks, n, cur, -1, 0, -1); undo_to(m);
            if (c2 < 0) { sat_fail = 1; return -1; }
            C[c2].kind = 2; C[c2].st = 3; cur = c2; continue;
        }
        int u = unit_proof(b); if (u < 0) { sat_fail = 1; return -1; }
        int h = C[u].head, ok = 0;
        if (T[h].f == EQ && T[L].f == EQ) {   /* pick the orientation that grounds alike */
            int straight = gground(ARG(h, 0)) == gground(ARG(L, 0)) && gground(ARG(h, 1)) == gground(ARG(L, 1));
            ok = unify(straight ? h : swap_eq(h), 1, L, 2);
        } else ok = unify(h, 1, L, 2);
        if (!ok) { undo_to(m); sat_fail = 1; return -1; }
        for (int i = 1; i < C[cur].nb; i++) { lits[n] = LIT(cur, i); banks[n++] = 2; }
        c2 = new_clause(C[cur].head, 2, lits, banks, n, u, cur, 0, -1); undo_to(m);
        if (c2 < 0) { sat_fail = 1; return -1; }
        C[c2].kind = 0; C[c2].st = 3; cur = c2;
    }
    return C[cur].nb ? -1 : cur;
}
static int unit_proof(int a) {
    if (!at_true(a)) return -1;
    if (AT_PROOF[a] >= 0) return AT_PROOF[a];
    int r = derive_ground(AT_REASON[a]);
    AT_PROOF[a] = r; return r;
}
static int sat_check_with(int cst) {
    GCONST = cst; GST++; ATS++; NOC = 0; NAQ = 0; sat_unsat = -1;
    if (NC > CGX) { long n = CGX ? CGX : 1 << 16; while (n < NC) n *= 2; GHD = xrealloc(GHD, n * sizeof(int)); GCNT = xrealloc(GCNT, n * sizeof(int)); CGX = n; }
    for (int x = 0; x < NC && sat_unsat < 0; x++) {
        if (!(C[x].st == 1 || (C[x].st == 0 && x < CKEPTF && KEPTF[x]))) { GCNT[x] = -1; continue; }
        GHD[x] = C[x].head >= 0 ? gatom(C[x].head) : -1;
        if (GHD[x] == -2) { GCNT[x] = -1; continue; }   /* t = t: nothing to learn */
        int cnt = 0;
        for (int k = 0; k < C[x].nb; k++) { int b = gatom(LIT(x, k)); if (b == -2) continue; at_touch(b);
            if (NOC == COC) { COC = COC ? COC * 2 : 1 << 16; OC_X = xrealloc(OC_X, COC * sizeof(int)); OC_NEXT = xrealloc(OC_NEXT, COC * sizeof(int)); }
            OC_X[NOC] = x; OC_NEXT[NOC] = AT_HEAD[b]; AT_HEAD[b] = (int)NOC; NOC++; cnt++; }
        GCNT[x] = cnt;
        if (!cnt) { if (GHD[x] < 0) sat_unsat = x; else at_set(GHD[x], x); }
    }
    for (long q = 0; q < NAQ && sat_unsat < 0; q++) { int a = AQ[q];
        for (int o = AT_HEAD[a]; o >= 0 && sat_unsat < 0; o = OC_NEXT[o]) { int x = OC_X[o]; if (GCNT[x] <= 0) continue;
            if (--GCNT[x] == 0) { if (GHD[x] < 0) sat_unsat = x; else at_set(GHD[x], x); } } }
    if (sat_unsat < 0) return 0;
    /* build the proof: units in the order they were derived, so each reason's facts exist first */
    sat_fail = 0;
    for (long q = 0; q < NAQ && !sat_fail; q++) { (void)0; }
    int e = derive_ground(sat_unsat);
    if (e < 0 || sat_fail || C[e].head >= 0) return 0;
    RREF = e; return 1;
}
static long SATCHECKS;
static void sat_check(void) {
    /* constants of the goal clauses, rarest in the input first; a fresh one if there are none */
    static int cands[4]; static int ncand = -1;
    if (ncand < 0) {
        ncand = 0; int *fr = xmalloc((NSY + 1) * sizeof(int)); memset(fr, 0, (NSY + 1) * sizeof(int));
        NSFREQ = NSY; int *save = SFREQ; SFREQ = fr; for (int r = 0; r < NR; r++) { if (R[r].head >= 0) sfreq_rec(R[r].head); for (int i = 0; i < R[r].nb; i++) sfreq_rec(R[r].body[i]); } SFREQ = save;
        char *ing = xmalloc(NSY + 1); memset(ing, 0, NSY + 1);
        for (int r = 0; r < NR; r++) if (R[r].head < 0) for (int i = 0; i < R[r].nb; i++) { int st[4096], sp = 0; st[sp++] = R[r].body[i];
            while (sp) { int t = st[--sp]; if (ISVAR(t)) continue; if (T[t].n == 0 && T[t].f != EQ) ing[T[t].f] = 1; for (int j = 0; j < T[t].n && sp < 4090; j++) st[sp++] = ARG(t, j); } }
        for (int pass = 0; pass < 3 && ncand < 3; pass++) { int best = -1; for (int f = 0; f < NSY; f++) if (ing[f] && fr[f] && (best < 0 || fr[f] < fr[best])) { int dup = 0; for (int j = 0; j < ncand; j++) if (SY[cands[j]].arity == 0 && cands[j] == f) dup = 1; if (!dup) best = f; } if (best < 0) break; cands[ncand++] = best; ing[best] = 0; }
        if (!ncand) { cands[ncand++] = sym_of("$sat_c", 0); }
        for (int j = 0; j < ncand; j++) cands[j] = mk(cands[j], 0, NULL);
        free(fr); free(ing);
    }
    SATCHECKS++;
    for (int j = 0; j < ncand && RREF < 0; j++) sat_check_with(cands[j]);
}
static int res_run(double ratio) {
    (void)ratio;
    if (PREC || KWON) { NSFREQ = NSY; SFREQ = xmalloc((NSY + 1) * sizeof(int)); memset(SFREQ, 0, (NSY + 1) * sizeof(int));
        for (int r = 0; r < NR; r++) { if (R[r].head >= 0) sfreq_rec(R[r].head); for (int i = 0; i < R[r].nb; i++) sfreq_rec(R[r].body[i]); } }
    if (KWON) {   /* rank frequencies, most frequent first */
        SWT = xmalloc((NSY + 1) * sizeof(int)); int *fs = xmalloc((NSY + 1) * sizeof(int)), nf = 0;
        for (int f = 0; f < NSY; f++) if (SFREQ[f] > 0) fs[nf++] = SFREQ[f];
        for (int i = 1; i < nf; i++) { int v = fs[i], j = i - 1; while (j >= 0 && fs[j] < v) { fs[j + 1] = fs[j]; j--; } fs[j + 1] = v; }
        for (int f = 0; f < NSY; f++) { int rank = 1; for (int i = 0; i < nf; i++) { if (fs[i] == SFREQ[f]) break; if (i == 0 || fs[i] != fs[i - 1]) rank++; } SWT[f] = SFREQ[f] > 0 ? rank : 1; }
        free(fs);
    }
    if (GW || W2ON || EW1 || EW2 || NEHQ) { GSYM = xmalloc(NSY + 1); memset(GSYM, 0, NSY + 1); for (int r = 0; r < NR; r++) if (R[r].head < 0 || (SOSM && R[r].conj)) { for (int i = 0; i < R[r].nb; i++) gmark(R[r].body[i]); if (R[r].head >= 0) gmark(R[r].head); } }
    NGTV = 0; if (GTW) { for (int r = 0; r < NR; r++) if (R[r].head < 0 || (SOSM && R[r].conj)) { for (int i = 0; i < R[r].nb; i++) for (int k = 0; k < T[R[r].body[i]].n; k++) gt_add(ARG(R[r].body[i], k)); if (R[r].head >= 0) for (int k = 0; k < T[R[r].head].n; k++) gt_add(ARG(R[r].head, k)); }
        qsort(GTV, NGTV, sizeof(int), icmp); }
    for (int r = 0; r < NR && RREF < 0; r++) { if (SINEOFF && r < SINE_N && SINEOFF[r]) continue; int banks[MAXB]; for (int i = 0; i < R[r].nb; i++) banks[i] = 0; int c = new_clause(R[r].head, 0, R[r].body, banks, R[r].nb, -1, -1, -1, r); if (c >= 0) keep_clause(c); }
    long picks = 0;
    int ninput = NC;
    hints_on();
    for (int c = 0; c < ninput; c++) if (C[c].head < 0 && C[c].nb == 1 && NGOAL1 < 256) GOAL1[NGOAL1++] = c;
    for (int c = 0; c < ninput && RREF < 0; c++) if (C[c].st == 0) res_give(c);   /* the input clauses first, as E does */
    long next_sat = 100;
    while (RREF < 0) {
        if (now_s() > DEADLINE) return 0;
        if (SATC && GIVEN >= next_sat) { sat_check(); next_sat *= 4; if (RREF >= 0) break; }
        int g = -1;
        while (g < 0) {
            /* a cycle of picks: goal clauses (backward from the conjecture), lightest, oldest */
            if (NEHQ) { int q = ECYC[picks % NECYC], x = ehpop(q); for (int k = 1; x < 0 && k < NEHQ; k++) x = ehpop((q + k) % NEHQ); if (x < 0) break; if (C[x].st == 0) g = x; continue; }
            int slot = picks % CYCLE_N, q = CYCLE[slot];
            int x = q == 2 ? hpop(QS2, &NQS, clw) : q == 1 ? hpop(QA, &NQA, cla) : q == 3 && W2ON ? hpop(QW2, &NQW2, clw2) : hpop(QW, &NQW, clw);
            if (x < 0) x = hpop(QW, &NQW, clw);
            if (x < 0) { x = hpop(QA, &NQA, cla); if (x < 0) break; }
            if (C[x].st == 0) g = x; else if (q == 2 && x >= 0) { picks++; }
        }
        if (g < 0) return DROPPED ? 0 : -1;
        picks++; res_give(g);
    }
    return 1;
}

static void set_cycle(const char *c) { CYCLE_N = 0; for (; *c && CYCLE_N < 64; c++) CYCLE[CYCLE_N++] = *c == 'g' ? 2 : *c == 'a' ? 1 : *c == 'v' ? 3 : 0; }
static double T0;
/* one attempt with the configuration in the globals; prints only a refutation unless loud */
static int attempt_inner(double limit, int ratio, const char *base, const char *pj, int loud);
/* with equality, saturation proves nothing: hyperresolution reads = as an ordinary predicate, and
   the superposition here skips steps from variable sides, so neither is complete there */

/* ---------------- definition unfolding. A positive unit equation f(X1..Xn) = t, with distinct
   variables Xi (n >= 1), f absent from t and every variable of t among the Xi, defines f. Replacing every f
   term by the matching instance of t and dropping the equation keeps the clause set
   equisatisfiable: each new clause follows from an old clause and the equation, and a model of the
   new set becomes a model of the old one by reading f as t. Definitions are unfolded one at a time,
   each into every clause including the other definitions, so the result is the normal form under
   all of them. Proof steps that use an unfolded clause list the definitions ("unfold"), and the
   checker rewrites the problem clause with those problem equations itself. */
static int DEFNAME[256], DEFDIR[256], NDEF;
static int DF, DRHS, DN, DV[64];
static int occurs_sym(int t, int f) { if (ISVAR(t)) return 0; if (T[t].f == f) return 1; for (int i = 0; i < T[t].n; i++) if (occurs_sym(ARG(t, i), f)) return 1; return 0; }
static int vars_within(int t) { if (ISVAR(t)) { for (int i = 0; i < DN; i++) if (DV[i] == VNO(t)) return 1; return 0; } for (int i = 0; i < T[t].n; i++) if (!vars_within(ARG(t, i))) return 0; return 1; }
static int is_def(int l, int r) {
    if (ISVAR(l) || T[l].f == EQ || T[l].n > 64 || T[l].n == 0) return 0;   /* a constant naming a term is an abbreviation, better kept */
    DN = T[l].n; for (int i = 0; i < DN; i++) { int a = ARG(l, i); if (!ISVAR(a)) return 0; DV[i] = VNO(a); for (int j = 0; j < i; j++) if (DV[j] == DV[i]) return 0; }
    if (occurs_sym(r, T[l].f) || !vars_within(r)) return 0;
    DF = T[l].f; DRHS = r; return 1;
}
static int def_sub(int t, const int *a) {
    if (ISVAR(t)) { for (int i = 0; i < DN; i++) if (DV[i] == VNO(t)) return a[i]; return t; }
    int n = T[t].n, b[64]; for (int i = 0; i < n; i++) b[i] = def_sub(ARG(t, i), a); return mk(T[t].f, n, b);
}
static int UNF_BIG;
static int unf_term(int t) {
    if (ISVAR(t)) return t;
    int n = T[t].n, a[64]; for (int i = 0; i < n; i++) a[i] = unf_term(ARG(t, i));
    int r = T[t].f == DF ? def_sub(DRHS, a) : mk(T[t].f, n, a);
    if (T[r].w > 400) UNF_BIG = 1;
    return r;
}
static int unf_atom(int a) { if (a < 0) return a; int n = T[a].n, b[64]; for (int i = 0; i < n; i++) b[i] = unf_term(ARG(a, i)); return mk(T[a].f, n, b); }
static void unfold_defs(void) {
    if (!HAS_EQ || getenv("HYPER_NO_UNFOLD")) return;
    rule *save = xmalloc((NR + 1) * sizeof(rule)); int nr0 = NR;
    for (int r = 0; r < NR; r++) { save[r] = R[r]; save[r].body = xmalloc((R[r].nb + 1) * sizeof(int)); memcpy(save[r].body, R[r].body, R[r].nb * sizeof(int)); }
    UNF_BIG = 0;
    for (;;) {
        int d = -1;
        for (int r = 0; r < NR && d < 0 && NDEF < 256; r++) if (R[r].nb == 0 && R[r].head >= 0 && T[R[r].head].f == EQ)
            for (int dir = 0; dir < 2 && d < 0; dir++) if (is_def(ARG(R[r].head, dir), ARG(R[r].head, 1 - dir))) { d = r; DEFDIR[NDEF] = dir; DEFNAME[NDEF] = R[r].name; NDEF++; }
        if (d < 0) break;
        for (int k = d; k + 1 < NR; k++) R[k] = R[k + 1];
        NR--;
        for (int r = 0; r < NR; r++) { R[r].head = unf_atom(R[r].head); for (int i = 0; i < R[r].nb; i++) R[r].body[i] = unf_atom(R[r].body[i]); }
        if (UNF_BIG) break;
    }
    if (UNF_BIG) { NR = nr0; for (int r = 0; r < NR; r++) R[r] = save[r]; NDEF = 0; return; }
    HAS_EQ = 0;
    for (int r = 0; r < NR; r++) { R[r].orig = r; if (R[r].head >= 0 && T[R[r].head].f == EQ) HAS_EQ = 1; for (int i = 0; i < R[r].nb; i++) if (T[R[r].body[i]].f == EQ) HAS_EQ = 1; }
}
static void put_unfold(FILE *f) {
    if (!NDEF) return;
    fputs(",\"unfold\":[", f); for (int i = 0; i < NDEF; i++) { if (i) fputc(',', f); fputc('[', f); put_str(f, SY[DEFNAME[i]].name); fprintf(f, ",%d]", DEFDIR[i]); } fputc(']', f);
}
static void tgt_on(void); static void tgt_off(void); static int ep_on(void); static void ep_off(void); static int EPM; static int sine_on(void); static void sine_off(void); static double SINET; static int SINED; static void lem_on(void); static void lem_off(void);
static int attempt(double limit, int ratio, const char *base, const char *pj, int loud) {
    lem_on(); tgt_on(); int ep = ep_on(); int sn = sine_on(); int st = attempt_inner(limit, ratio, base, pj, loud); int eq = HAS_EQ || ep || sn; sine_off(); ep_off(); tgt_off(); lem_off();
    if (st < 0 && eq) { if (loud) printf("%% SZS status GaveUp for %s\n%% reason saturated without a refutation, which proves nothing with equality or with clauses left out\n", base); return 0; }
    return st;
}
/* ---------------- a lemma library learned from earlier proofs (--lib FILE, --lem K).
   Each line of FILE is a lemma proved in an earlier problem: {"lemma": clause, "inputs": [{"name",
   "head", "body"}...], "proof": [steps], "uses": n}. A lemma applies here only if every problem
   clause its proof cites is present under the same name with the same clause (up to renaming of
   variables); then the K most used applicable lemmas join the input as clauses named $lem_I, and a
   proof that uses one carries the lemma's own proof, which the checker replays from this problem's
   clauses. Nothing is trusted: a reused lemma is checked like any other step. */
typedef struct jv { char t; char *s; int n; struct jv **a; char **k; const char *b, *e; } jv;
static const char *JP; static void jfree(struct jv *v);
static void jws(void) { while (*JP == ' ' || *JP == '\t' || *JP == '\n' || *JP == '\r') JP++; }
static jv *jparse(void) {
    jws(); jv *v = xmalloc(sizeof(jv)); memset(v, 0, sizeof(jv)); v->b = JP;
    if (*JP == '"') { JP++; size_t len = 0; for (const char *q = JP; *q && *q != '"'; q++) { if (*q == '\\' && q[1]) q++; len++; }
        char *buf = xmalloc(len + 1); int n = 0;
        while (*JP && *JP != '"') { if (*JP == '\\' && JP[1]) JP++; buf[n++] = *JP++; } buf[n] = 0; if (*JP == '"') JP++; v->t = 's'; v->s = buf; }
    else if (*JP == '[' || *JP == '{') { char close = *JP == '[' ? ']' : '}'; v->t = *JP == '[' ? 'a' : 'o'; JP++; int cap = 4; v->a = xmalloc(cap * sizeof(jv *)); if (v->t == 'o') v->k = xmalloc(cap * sizeof(char *));
        jws(); while (*JP && *JP != close) {
            if (v->n == cap) { cap *= 2; v->a = xrealloc(v->a, cap * sizeof(jv *)); if (v->t == 'o') v->k = xrealloc(v->k, cap * sizeof(char *)); }
            if (v->t == 'o') { jv *key = jparse(); v->k[v->n] = key ? key->s : NULL; if (key) { key->s = NULL; jfree(key); } jws(); if (*JP == ':') JP++; }
            v->a[v->n++] = jparse(); jws(); if (*JP == ',') { JP++; jws(); } }
        if (*JP == close) JP++; }
    else { while (*JP && *JP != ',' && *JP != ']' && *JP != '}') JP++; v->t = 'l'; }
    v->e = JP; return v;
}
static void jfree(jv *v) {   /* object keys are the key nodes' strings, freed with them below */
    if (!v) return; free(v->s);
    for (int i = 0; i < v->n; i++) { jfree(v->a[i]); if (v->k) free(v->k[i]); }
    free(v->a); free(v->k); free(v);
}
static jv *jget(jv *o, const char *k) { if (!o || o->t != 'o') return NULL; for (int i = 0; i < o->n; i++) if (o->k[i] && !strcmp(o->k[i], k)) return o->a[i]; return NULL; }
static int JVN; static char *JVS[MAXV];
static int jterm(jv *v) {   /* -2 if malformed */
    if (!v) return -2;
    if (v->t == 's') { if (v->s[0] != '?') return -2; for (int i = 0; i < JVN; i++) if (!strcmp(JVS[i], v->s)) return mkvar(i); if (JVN >= MAXV) return -2; JVS[JVN] = v->s; return mkvar(JVN++); }
    if (v->t != 'a' || v->n < 1 || v->a[0]->t != 's' || v->n > 65) return -2;
    int a[64]; for (int i = 1; i < v->n; i++) { a[i - 1] = jterm(v->a[i]); if (a[i - 1] == -2) return -2; }
    const char *nm = v->a[0]->s; int f = !strcmp(nm, "=") ? (EQ >= 0 ? EQ : (EQ = sym_of("=", 2))) : sym_of(nm, v->n - 1);
    return mk(f, v->n - 1, a);
}
static int jclause(jv *o, int *head, int *body, int *nb) {   /* fresh variable numbering per clause */
    JVN = 0; jv *h = jget(o, "head"), *b = jget(o, "body"); if (!b || b->t != 'a' || b->n > MAXB - 2) return 0;
    *head = h && h->t != 'l' ? jterm(h) : -1; if (*head == -2) return 0;
    *nb = b->n; for (int i = 0; i < b->n; i++) { body[i] = jterm(b->a[i]); if (body[i] == -2) return 0; }
    return 1;
}
static void canon(char **p, char *end, int t, int *map, int *nm) {
    if (*p >= end - 16) return;
    if (ISVAR(t)) { int v = VNO(t), k = -1; for (int i = 0; i < *nm; i++) if (map[i] == v) k = i; if (k < 0) { k = *nm; map[(*nm)++] = v; } *p += sprintf(*p, "?%d", k); return; }
    *p += snprintf(*p, end - *p, "%d(", T[t].f); for (int i = 0; i < T[t].n; i++) { canon(p, end, ARG(t, i), map, nm); *(*p)++ = ','; } *(*p)++ = ')'; **p = 0;
}
static void canon_clause(char *buf, int len, int head, const int *body, int nb) {
    char *p = buf, *end = buf + len; int map[MAXV], nm = 0; *p = 0;
    if (head >= 0) canon(&p, end, head, map, &nm); if (p < end - 2) *p++ = '|';
    for (int i = 0; i < nb; i++) { canon(&p, end, body[i], map, &nm); if (p < end - 2) *p++ = ';'; } *p = 0;
}
typedef struct { int head, nb, body[MAXB], nv, uses, size; char *proof; } lemma;
static const char *LIBP, *HINTP; static int LIBLOADED, HINTLOADED;
static lemma *LIB; static int NLIB, CLIB, *LIBOK, NLIBOK, LEMK = 0, LEM_NR0 = -1;
static int lem_cmp(const void *a, const void *b) { const lemma *x = &LIB[*(const int *)a], *y = &LIB[*(const int *)b]; return x->uses != y->uses ? y->uses - x->uses : x->size - y->size; }
static void lib_load(const char *path) {
    FILE *f = fopen(path, "r"); if (!f) return;
    static char *line; static size_t cap; ssize_t n; static char c1[1 << 16], c2[1 << 16];
    jv *o = NULL;
    while ((n = getline(&line, &cap, f)) > 0) {
        JP = line; jfree(o); o = jparse(); jv *lm = jget(o, "lemma"), *ins = jget(o, "inputs"), *pf = jget(o, "proof"), *u = jget(o, "uses");
        if (!lm || !ins || ins->t != 'a' || !pf || pf->t != 'a') continue;
        /* the proof's input steps were unfolded with its problem's definitions: they must be ours too */
        jv *uf = jget(o, "unfold"); int ok = (uf && uf->t == 'a' ? uf->n : 0) == NDEF;
        for (int i = 0; ok && i < NDEF; i++) { jv *d = uf->a[i]; ok = d->t == 'a' && d->n == 2 && d->a[0]->t == 's' && !strcmp(d->a[0]->s, SY[DEFNAME[i]].name) && atoi(d->a[1]->b) == DEFDIR[i]; }
        for (int i = 0; i < ins->n && ok; i++) {   /* every cited clause must be here, unchanged */
            jv *nmv = jget(ins->a[i], "name"); int h, b[MAXB], nb; if (!nmv || nmv->t != 's' || !jclause(ins->a[i], &h, b, &nb)) { ok = 0; break; }
            canon_clause(c1, sizeof c1, h, b, nb); int found = 0;
            for (int r = 0; r < NR && !found; r++) if (!strcmp(SY[R[r].name].name, nmv->s)) { canon_clause(c2, sizeof c2, R[r].head, R[r].body, R[r].nb); found = !strcmp(c1, c2); }
            ok = found;
        }
        if (!ok) continue;
        if (NLIB == CLIB) { CLIB = CLIB ? 2 * CLIB : 256; LIB = xrealloc(LIB, CLIB * sizeof(lemma)); }
        lemma *L = &LIB[NLIB]; if (!jclause(lm, &L->head, L->body, &L->nb)) continue;
        L->nv = JVN; L->uses = u && u->t == 'l' ? atoi(u->b) : 1; L->size = (L->head >= 0 ? T[L->head].w : 0); for (int i = 0; i < L->nb; i++) L->size += T[L->body[i]].w;
        L->proof = strndup(pf->b, pf->e - pf->b); NLIB++;
    }
    jfree(o);
    fclose(f);
    LIBOK = xmalloc((NLIB + 1) * sizeof(int)); NLIBOK = NLIB; for (int i = 0; i < NLIB; i++) LIBOK[i] = i; qsort(LIBOK, NLIBOK, sizeof(int), lem_cmp);
}
static void lem_on(void) {
    if (LEMK && LIBP && !LIBLOADED) { LIBLOADED = 1; lib_load(LIBP); }
    if (!LEMK || !NLIBOK) return; LEM_NR0 = NR;
    for (int i = 0; i < NLIBOK && i < LEMK; i++) { lemma *L = &LIB[LIBOK[i]]; char nm[32]; snprintf(nm, sizeof nm, "$lem_%d", LIBOK[i]);
        add_rule(L->head, L->nb, L->body, L->nv, sym_of(nm, -1), NR, 0); }
}
static void lem_off(void) { if (LEM_NR0 < 0) return; NR = LEM_NR0; LEM_NR0 = -1; }
static void put_lemma_proof(FILE *f, int src) { const char *nm = SY[R[src].name].name; if (strncmp(nm, "$lem_", 5)) return; int i = atoi(nm + 5); if (i >= 0 && i < NLIB) { fputs(",\"lemma_proof\":", f); fputs(LIB[i].proof, f); } }
/* ---------------- hints from earlier proofs (--hints FILE, --hint W), after Veroff's hints
   strategy: every clause of an earlier checked proof in a problem with the same included axiom
   files is a hint, and a new clause that subsumes a hint or is subsumed by one has its weight
   divided by W, so the search revisits what worked before. Hints only steer the clause choice; they
   never enter a proof, so they need no justification. Lines: {"clause": {"head","body"}, "inc": [...]} */
typedef struct { int head, nb, body[MAXB]; } hintc;
static hintc *HNT; static int NHNT, CHNT, *HCL, NHCL; static dtree HINTD;
static void hints_load(const char *path) {
    FILE *f = fopen(path, "r"); if (!f) return; static char *line; static size_t cap; jv *o = NULL;
    while (getline(&line, &cap, f) > 0) {
        JP = line; jfree(o); o = jparse(); jv *cl = jget(o, "clause"), *inc = jget(o, "inc"); if (!cl || !inc || inc->t != 'a' || !inc->n) continue;
        int ok = 1; for (int i = 0; i < inc->n && ok; i++) { int f2 = 0; for (int j = 0; j < NINC; j++) if (inc->a[i]->t == 's' && !strcmp(inc->a[i]->s, INC[j])) f2 = 1; ok = f2; }
        if (!ok) continue;
        int nsy = NSY; if (NHNT == CHNT) { CHNT = CHNT ? 2 * CHNT : 1024; HNT = xrealloc(HNT, CHNT * sizeof(hintc)); }
        hintc *h = &HNT[NHNT]; if (!jclause(cl, &h->head, h->body, &h->nb) || NSY != nsy) continue;   /* a symbol this problem lacks: no use */
        NHNT++;
    }
    jfree(o);
    fclose(f);
}
static void hints_on(void) {   /* per attempt: hint clauses, never active, indexed by each literal */
    if (HINTW && HINTP && !HINTLOADED) { HINTLOADED = 1; hints_load(HINTP); }
    if (!HINTW || !NHNT) return; dt_init(&HINTD); HCL = xmalloc(NHNT * sizeof(int)); NHCL = 0;
    for (int i = 0; i < NHNT; i++) { int banks[MAXB] = { 0 }; int c = new_clause(HNT[i].head, 0, HNT[i].body, banks, HNT[i].nb, -1, -1, -1, -1); if (c < 0) continue; C[c].st = 4;
        if (C[c].head >= 0) dt_insert(&HINTD, C[c].head, c); for (int k = 0; k < C[c].nb; k++) dt_insert(&HINTD, LIT(c, k), c); HCL[NHCL++] = c; }
}
static int hint_match(int c) {
    if (!NHCL) return 0; int lits[MAXB], n = 0; if (C[c].head >= 0) lits[n++] = C[c].head; for (int k = 0; k < C[c].nb && n < MAXB; k++) lits[n++] = LIT(c, k);
    for (int i = 0; i < n; i++) {
        flatten(lits[i]); NCAND = 0; dt_gen(&HINTD, 0, 0); for (long j = 0; j < NCAND && j < 64; j++) if (subsumes(CAND[j], c)) return 1;
        flatten(lits[i]); NCAND = 0; dt_inst(&HINTD, 0, 0); for (long j = 0; j < NCAND && j < 64; j++) if (subsumes(c, CAND[j])) return 1;
    }
    return 0;
}
/* ---------------- goal naming (--tgt 1, after Twee's goal transformation, Vampire's tgt=ground).
   Every ground compound subterm s of a goal clause gets a fresh constant c and the unit equation
   s' = c, where s' is s with its proper ground subterms already named, so the equations are
   acyclic definitions of fresh constants: a conservative extension. Oriented s' > c, they rewrite
   every derived occurrence of a goal term to its name, which turns the search toward the goal.
   Proof steps cite them as inputs named $tgt_K; the checker accepts such a step only as the K-th
   definition of the fresh constant $tgtcK by a ground term over problem symbols and earlier names. */
static int TGTM = 0, NTG, TGH[256], TGN[256], TGS[256], TGC[256];
static int tg_name(int t) {   /* t ground compound: its name after naming its subterms, -1 if over the cap */
    for (int i = 0; i < NTG; i++) if (TGS[i] == t) return TGC[i];
    int n = T[t].n, a[64]; for (int i = 0; i < n; i++) { int x = ARG(t, i); a[i] = T[x].n ? tg_name(x) : x; if (a[i] < 0) return -1; }
    if (NTG == 256) return -1;
    char nm[32]; snprintf(nm, sizeof nm, "$tgtc%d", NTG); int nsy = NSY, f = sym_of(nm, 0); if (NSY == nsy) return -1;   /* the problem already has this name: not fresh, so no naming */
    int c = mk(f, 0, NULL);
    int e2[2] = { mk(T[t].f, n, a), c }; if (EQ < 0) EQ = sym_of("=", 2);
    snprintf(nm, sizeof nm, "$tgt_%d", NTG);
    TGS[NTG] = t; TGC[NTG] = c; TGH[NTG] = mk(EQ, 2, e2); TGN[NTG] = sym_of(nm, -1); NTG++;
    return c;
}
static void tg_walk(int t) { if (ISVAR(t) || !T[t].n) return; if (T[t].gr) { tg_name(t); return; } for (int i = 0; i < T[t].n; i++) tg_walk(ARG(t, i)); }
static void tgt_prepare(void) {
    NTG = 0;
    for (int r = 0; r < NR; r++) if (R[r].head < 0) for (int i = 0; i < R[r].nb; i++) { int a = R[r].body[i]; for (int k = 0; k < T[a].n; k++) tg_walk(ARG(a, k)); }
}
static int TG_NR0 = -1, TG_EQ0;
static void tgt_on(void) {
    if (!TGTM || !NTG) return;
    TG_NR0 = NR; TG_EQ0 = HAS_EQ; HAS_EQ = 1;
    for (int i = 0; i < NTG; i++) { add_rule(TGH[i], 0, NULL, 0, TGN[i], NR, 0); R[NR - 1].conj = 1; }
}
static void tgt_off(void) { if (TG_NR0 < 0) return; NR = TG_NR0; HAS_EQ = TG_EQ0; TG_NR0 = -1; }
/* ---------------- equality as an ordinary predicate (--ep N), after Vampire's equality proxy.
   Every equation becomes an atom of a second symbol that prints as "=" and has no equality
   reasoning attached; the attempt then adds reflexivity, symmetry and transitivity (N >= 1),
   congruence for each function symbol and argument (N >= 2) and for each predicate (N >= 3) as
   input clauses named $ep_K, and runs plain resolution. Each such clause is valid in first-order
   logic with equality, so a refutation is sound, and the checker verifies the shape of each one;
   without the congruences the search is incomplete, so a saturated search proves nothing. */
static int EQP = -1, EP_NR0 = -1, EP_EQ0, *EP_OLD, EP_NOLD, EP_K;
static int ep_conv(int t) {
    if (ISVAR(t) || T[t].f != EQ) return t;
    int a[2] = { ARG(t, 0), ARG(t, 1) }; return mk(EQP, 2, a);
}
static void ep_rule(int head, int nb, const int *body, int nv) {   /* a name no problem clause has */
    char nm[32]; int s, clash;
    do { snprintf(nm, sizeof nm, "$ep_%d", EP_K++); s = sym_of(nm, -1); clash = 0; for (int r = 0; r < EP_NR0 && !clash; r++) clash = R[r].name == s; } while (clash);
    add_rule(head, nb, body, nv, s, NR, 0);
}
static void ep_cong(int f, int n, int pred) {   /* f(X0..Xn-1) with Xi replaced by Y=Xn */
    int a[64], b[64];
    for (int i = 0; i < n && n <= 64; i++) {
        for (int j = 0; j < n; j++) a[j] = b[j] = mkvar(j); b[i] = mkvar(n);
        int l = mk(f, n, a), r = mk(f, n, b), e[2] = { mkvar(i), mkvar(n) }, eq = mk(EQP, 2, e);
        if (pred) { int body[2] = { l, eq }; ep_rule(r, 2, body, n + 1); }
        else { int h[2] = { l, r }; ep_rule(mk(EQP, 2, h), 1, &eq, n + 1); }
    }
}
static void ep_syms(int t, char *fn) { if (ISVAR(t)) return; if (T[t].n) fn[T[t].f] = 1; for (int i = 0; i < T[t].n; i++) ep_syms(ARG(t, i), fn); }
static int ep_on(void) {
    if (!EPM || !HAS_EQ || !RES) return 0;   /* its proofs are resolution proofs */
    if (EQP < 0) {   /* a symbol named "=" kept out of the name table, so lookups still give EQ */
        if (NSY == CSY) { CSY = CSY ? CSY * 2 : 256; SY = xrealloc(SY, CSY * sizeof(sym)); }
        SY[NSY].name = strdup("="); SY[NSY].arity = 2; EQP = NSY++;
    }
    EP_NR0 = NR; EP_EQ0 = HAS_EQ; EP_K = 0;
    int tot = 0; for (int r = 0; r < NR; r++) tot += 1 + R[r].nb;
    EP_OLD = xrealloc(EP_OLD, (tot + 1) * sizeof(int)); EP_NOLD = 0;
    char *fn = calloc(NSY + 1, 1), *pr = calloc(NSY + 1, 1);
    for (int r = 0; r < NR; r++) {
        EP_OLD[EP_NOLD++] = R[r].head; if (R[r].head >= 0) { R[r].head = ep_conv(R[r].head); }
        for (int i = 0; i < R[r].nb; i++) { EP_OLD[EP_NOLD++] = R[r].body[i]; R[r].body[i] = ep_conv(R[r].body[i]); }
        int at[65], na = 0; if (R[r].head >= 0) at[na++] = R[r].head; for (int i = 0; i < R[r].nb && na < 65; i++) at[na++] = R[r].body[i];
        for (int k = 0; k < na; k++) { int t = at[k]; if (T[t].f != EQP) pr[T[t].f] = 1; for (int i = 0; i < T[t].n; i++) ep_syms(ARG(t, i), fn); }
    }
    int nsy = NSY;
    { int x[2] = { mkvar(0), mkvar(0) }; ep_rule(mk(EQP, 2, x), 0, NULL, 1); }
    { int x[2] = { mkvar(0), mkvar(1) }, y[2] = { mkvar(1), mkvar(0) }; int b = mk(EQP, 2, x); ep_rule(mk(EQP, 2, y), 1, &b, 2); }
    { int x[2] = { mkvar(0), mkvar(1) }, y[2] = { mkvar(1), mkvar(2) }, z[2] = { mkvar(0), mkvar(2) }; int b[2] = { mk(EQP, 2, x), mk(EQP, 2, y) }; ep_rule(mk(EQP, 2, z), 2, b, 3); }
    for (int f = 0; f < nsy; f++) {
        if (EPM >= 2 && fn[f] && f != EQ && f != EQP) ep_cong(f, sym_arity(f), 0);
        if (EPM >= 3 && pr[f] && f != EQ && f != EQP && sym_arity(f) > 0) ep_cong(f, sym_arity(f), 1);
    }
    free(fn); free(pr);
    HAS_EQ = 0; return 1;
}
static void ep_off(void) {
    if (EP_NR0 < 0) return; NR = EP_NR0; int k = 0;
    for (int r = 0; r < NR; r++) { R[r].head = EP_OLD[k++]; for (int i = 0; i < R[r].nb; i++) R[r].body[i] = EP_OLD[k++]; }
    HAS_EQ = EP_EQ0; EP_NR0 = -1;
}
/* ---------------- axiom selection (--sine T [D]), after Hoder and Voronkov's SInE as Vampire uses it.
   A symbol's generality is the number of input clauses it occurs in. A clause is triggered by one of
   its symbols s when generality(s) <= T times the smallest generality among the clause's symbols.
   Starting from the symbols of the goal clauses (no head, or a negated conjecture), each round adds
   the clauses triggered by symbols reached so far, and their symbols, for D rounds (0: until no
   change). The attempt keeps only the selected clauses and the generated ones ($ep_, $tgt_, $lem_).
   A refutation from a subset is a refutation of the whole, so the checker needs nothing new; a
   saturated search proves nothing. */
static void sine_syms(int t, int *buf, int *n, int cap) {
    if (ISVAR(t)) return; int f = T[t].f;
    if (f != EQ && f != EQP) { int seen = 0; for (int i = 0; i < *n; i++) if (buf[i] == f) { seen = 1; break; } if (!seen && *n < cap) buf[(*n)++] = f; }
    for (int i = 0; i < T[t].n; i++) sine_syms(ARG(t, i), buf, n, cap);
}
static int sine_rsyms(int r, int *buf, int cap) {
    int n = 0; if (R[r].head >= 0) sine_syms(R[r].head, buf, &n, cap); for (int i = 0; i < R[r].nb; i++) sine_syms(R[r].body[i], buf, &n, cap); return n;
}
static int sine_on(void) {
    if (SINET <= 0 || !RES) return 0;
    int *occ = calloc(NSY + 1, sizeof(int)), sy[512]; char *reached = calloc(NSY + 1, 1), *fresh = calloc(NSY + 1, 1);
    SINEOFF = malloc(NR + 1); SINE_N = NR;
    for (int r = 0; r < NR; r++) { int n = sine_rsyms(r, sy, 512); for (int i = 0; i < n; i++) occ[sy[i]]++; }
    for (int r = 0; r < NR; r++) {
        const char *nm = SY[R[r].name].name; int gen = !strncmp(nm, "$ep_", 4) || !strncmp(nm, "$tgt_", 5) || !strncmp(nm, "$lem_", 5);
        int goal = R[r].head < 0 || R[r].conj; SINEOFF[r] = !(goal || gen);
        if (goal) { int n = sine_rsyms(r, sy, 512); for (int i = 0; i < n; i++) if (!reached[sy[i]]) { reached[sy[i]] = 1; fresh[sy[i]] = 1; } }
    }
    for (int round = 0; SINED <= 0 || round < SINED; round++) {
        char *next = calloc(NSY + 1, 1); int added = 0;
        for (int r = 0; r < NR; r++) {
            if (!SINEOFF[r]) continue; int n = sine_rsyms(r, sy, 512); if (!n) continue;
            int mn = occ[sy[0]]; for (int i = 1; i < n; i++) if (occ[sy[i]] < mn) mn = occ[sy[i]];
            int trig = 0; for (int i = 0; i < n && !trig; i++) trig = fresh[sy[i]] && occ[sy[i]] <= SINET * mn;
            if (!trig) continue; SINEOFF[r] = 0; added++;
            for (int i = 0; i < n; i++) if (!reached[sy[i]]) { reached[sy[i]] = 1; next[sy[i]] = 1; }
        }
        free(fresh); fresh = next; if (!added) break;
    }
    int nsel = 0; for (int r = 0; r < NR; r++) nsel += !SINEOFF[r];
    free(occ); free(reached); free(fresh);
    if (nsel == NR) { free(SINEOFF); SINEOFF = NULL; return 0; }   /* nothing left out: an ordinary attempt */
    return 1;
}
static void sine_off(void) { free(SINEOFF); SINEOFF = NULL; }
static int attempt_inner(double limit, int ratio, const char *base, const char *pj, int loud) {
    DEADLINE = now_s() + limit;
    if (MAGIC && !RES) {   /* magic sets serve the hyperresolution engine; resolution proofs cite the original rules */
        magic_transform();
        if (SINEOFF) {   /* the transform rebuilds the rules: carry each one's selection over from the rule it came from */
            char *m = malloc(NR + 1);
            for (int r = 0; r < NR; r++) m[r] = R[r].orig >= 0 && R[r].orig < SINE_N ? SINEOFF[R[r].orig] : 0;
            free(SINEOFF); SINEOFF = m; SINE_N = NR;
        }
    }
    if (RES) {
        dt_init(&RH); dt_init(&RB); dt_init(&SH); dt_init(&SU); dt_init(&SG); dt_init(&RSUB); dt_init(&RHE); dt_init(&RDEM); dt_init(&RALL);
        int st = res_run(ratio); double secs = now_s() - T0;
        if (st > 0) {
            printf("%% SZS status Unsatisfiable for %s\n", base);
            FILE *o = pj ? fopen(pj, "w") : NULL; if (pj && !o) die("cannot write proof");
            long ps = res_proof(o); if (o) fclose(o);
            dump_given(CNEED);
            printf("%% engine res\n%% secs %.4f given %ld kept %ld generated %ld proof_steps %ld\n", secs, GIVEN, KEPTN, GENERATED, ps);
            if (getenv("HYPER_STATS")) { long act = 0, actnu = 0; for (int i = 0; i < NC; i++) if (C[i].st == 1) { act++; actnu += C[i].nb > 0; } printf("%% stats sup %ld eqres %ld other %ld active %ld active_nonunit %ld fwdsub %ld bwdsub %ld subtests %ld subbacktracks %ld unify %ld\n", NSUPC, NEQRC, GENERATED - NSUPC - NEQRC, act, actnu, SUBS_FWD, SUBS_BWD, NSUBS, NSUBBT, NUNI); }
        } else if (loud && st < 0 && !HAS_EQ && EP_NR0 < 0 && !SINEOFF) printf("%% SZS status Satisfiable for %s\n%% secs %.4f given %ld kept %ld\n", base, secs, GIVEN, KEPTN);
        else if (loud && st == 0) printf("%% SZS status Timeout for %s\n%% secs %.4f given %ld kept %ld generated %ld\n", base, secs, GIVEN, KEPTN, GENERATED);
        if (st <= 0) dump_given(NULL);
        return st;
    }
    for (int r = 0; r < NR && REF_RULE < 0; r++) if (R[r].nb == 0 && R[r].head >= 0) { int a = inst(R[r].head, 0, NULL); if (!seen(a)) add_unit(a, r, 0, NULL); }
    long picks = 0; int sat = 0;
    while (REF_RULE < 0) {
        if (now_s() > DEADLINE) break;
        int u = -1;
        while (u < 0) {
            int byage = ratio > 0 && picks % ratio == ratio - 1;
            int x = byage ? hpop(HA, &NHA, lessa) : hpop(HW, &NHW, lessw);
            if (x < 0) { x = byage ? hpop(HW, &NHW, lessw) : hpop(HA, &NHA, lessa); if (x < 0) break; }
            if (U[x].st == 0) u = x;
        }
        if (u < 0) { sat = !DROPPED; if (DROPPED) DEADLINE = 0; break; }
        picks++; give(u);
    }
    double secs = now_s() - T0;
    if (REF_RULE >= 0) {
        printf("%% SZS status Unsatisfiable for %s\n", base);
        FILE *o = pj ? fopen(pj, "w") : NULL; if (pj && !o) die("cannot write proof");
        long ps = proof(o); if (o) fclose(o);
        printf("%% engine hyper\n%% secs %.4f given %ld kept %ld generated %ld proof_steps %ld\n", secs, GIVEN, KEPTN, GENERATED, ps);
        return 1;
    }
    if (loud && sat && !HAS_EQ && EP_NR0 < 0 && !SINEOFF) printf("%% SZS status Satisfiable for %s\n%% secs %.4f given %ld kept %ld\n", base, secs, GIVEN, KEPTN);
    else if (loud && !sat) printf("%% SZS status Timeout for %s\n%% secs %.4f given %ld kept %ld generated %ld\n", base, secs, GIVEN, KEPTN, GENERATED);
    return sat ? -1 : 0;
}
/* the strategy schedule: every configuration in turn, in a fresh child process, with a time slice
   that doubles each round; the first refutation wins. A configuration that saturates proves the
   input satisfiable (each is complete for Horn clauses), and the schedule stops. */
typedef struct { const char *args; double secs; } config;
/* (filled from the training-half sweep by bench/make_schedule.py) */
static const config SCHED[] = {   /* Horn without equality; fitted on the training half (bench/sched-v1) */
    { "--single", 0.05 },
    { "--res --wt 2,1,1,3 --sel 4", 0.05 },
    { "--single --ratio 0", 0.05 },
    { "--res --wt 2,1,1,3 --cycle gwwa", 0.05 },
    { "--res --wt 2,1,1,3 --sel 4 --cycle gwwa", 0.05 },
    { "--single", 0.2 },
    { "--magic", 0.1 },
    { "--res --wt 2,1,1,3", 0.1 },
    { "--res --wt 2,1,1,3 --cycle gwwa", 0.2 },
    { "--single", 0.5 },
    { "--magic", 0.2 },
    { "--res --wt 2,1,1,3 --sel 4", 1.0 },
    { "--res --wt 2,1,1,3 --sel 4", 2.0 },
    { "--magic", 0.5 },
    { "--res --wt 1,1,1,0 --cycle gwwa", 0.5 },
    { "--res --wt 1,1,1,0 --cycle gw", 0.5 },
    { "--res --wt 1,1,1,0 --sel 4", 1.0 },
    { "--single", 5.0 },
    { "--res --wt 2,1,1,3 --sel 4 --cycle gwwa", 5.0 },
};
static const config SCHED_EQ[] = {   /* Horn with equality after unfolding; fitted on the training half of the 288 (bench/sched-eq-v6) */
    { "--res --sel 8 --kw 1 --prec 1 --tgt 1 --eh 1s.5,100,100,1.5,1.5,1/4c.1,100,100,1.5,1.5,1.5/1f/1n.5,100,100,1.5,1.5,1/4r1,1,2,1.5,2", 0.05 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa --sos 1 --prec 1 --kw 1", 0.05 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa --sos 1 --sel 8", 0.1 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa --sos 1 --sel 8 --tgt 1", 0.05 },
    { "--res --sel 8 --kw 1 --prec 1 --tgt 1 --eh 1s.5,100,100,1.5,1.5,1/4c.1,100,100,1.5,1.5,1.5/1f/1n.5,100,100,1.5,1.5,1/4r1,1,2,1.5,2 --hint 4", 0.1 },
    { "--res --wt 1,1,1,0 --cycle ga --sel 5", 0.1 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa --sos 1 --sel 9", 0.2 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa --sel 8", 0.2 },
    { "--res --wt 1,3,1,0 --cycle gw --sel 5", 0.2 },
    { "--res --sel 8 --kw 1 --prec 1 --tgt 1 --eh 1s.5,100,100,1.5,1.5,1/4c.1,100,100,1.5,1.5,1.5/1f/1n.5,100,100,1.5,1.5,1/4r1,1,2,1.5,2", 0.5 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa --sos 1 --sel 8 --tgt 1", 1.0 },
    { "--single", 0.5 },
    { "--res --ep 1 --wt 2,1,1,0 --gw 1 --cycle gwa --sos 1", 0.5 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa --sos 1 --sel 8", 2.0 },
};
static const config SCHED_UF[] = {   /* Horn whose equality unfolding removed; fitted on the training half of those (bench/sched-uf-v4) */
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwaaa --tgt 1", 0.05 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa", 0.05 },
    { "--res --wt 3,2,1,0 --gw 1 --cycle gwa --sos 1", 0.1 },
    { "--res --wt 2,2,1,0 --gw 1 --wt2 10,10,1 --cycle gvvvvavvvvw --sos 1 --sel 7 --prec 1 --kw 1", 0.05 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa --sos 1 --tgt 1", 0.05 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwaaa --tgt 1", 0.5 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa --sos 1 --tgt 1 --hint 4", 1.0 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa --sos 1 --tgt 1 --hint 4", 2.0 },
    { "--res --sos 1 --wt 2,1,1,0 --gw 1 --ew2 3,2,2,1.5,2,1 --cycle gwavvvv", 1.0 },
    { "--res --sel 7 --sos 1 --eh 1s.5,100,100,1.5,1.5,1/4c.1,100,100,1.5,1.5,1.5/1f/1n.5,100,100,1.5,1.5,1/4r3,2,2,1.5,2", 1.0 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa --sos 1 --tgt 1 --hint 4 --lem 100", 1.0 },
    { "--res --sel 7 --sos 1 --eh 1s.5,100,100,1.5,1.5,1/4c.1,100,100,1.5,1.5,1.5/1f/1n.5,100,100,1.5,1.5,1/4r3,2,2,1.5,2", 2.0 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwa --sos 1 --tgt 1 --hint 4", 5.0 },
    { "--res --wt 2,2,1,0 --gw 1 --wt2 10,10,1 --cycle gvvvvavvvvw --sos 1 --sel 7 --prec 1 --kw 1", 5.0 },
    { "--res --wt 2,1,1,0 --gw 1 --cycle gwaaa --tgt 1 --hint 4", 5.0 },
};
static const config *SCH = SCHED; static int NSCH = sizeof SCHED / sizeof SCHED[0];
static void apply_args(const char *a) {   /* a setting is a string of the command-line options */
    char buf[512]; snprintf(buf, sizeof buf, "%s", a); char *tok[32]; int n = 0;
    for (char *t = strtok(buf, " "); t && n < 32; t = strtok(NULL, " ")) tok[n++] = t;
    MAGIC = RES = 0; MAXW = 0; FW = 2; VW = 1; HM = 1.0; LP = 0; SELMODE = 0; GW = 0; PREC = 0; KWON = 0; W2ON = 0; SOSM = 0; SATC = 0; SIMM = 0; EW1 = EW2 = 0; GTW = 0; TGTM = 0; NEHQ = 0; ORW = ORW0; LEMK = 0; HINTW = 0; EPM = 0; SINET = 0; SINED = 0;
    for (int i = 0; i < n; i++) {
        if (!strcmp(tok[i], "--magic")) MAGIC = 1;
        else if (!strcmp(tok[i], "--res")) RES = 1;
        else if (!strcmp(tok[i], "--maxw") && i + 1 < n) MAXW = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--ratio") && i + 1 < n) SCHED_RATIO = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--wt") && i + 1 < n) sscanf(tok[++i], "%d,%d,%lf,%d", &FW, &VW, &HM, &LP);
        else if (!strcmp(tok[i], "--cycle") && i + 1 < n) set_cycle(tok[++i]);
        else if (!strcmp(tok[i], "--sel") && i + 1 < n) SELMODE = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--gw") && i + 1 < n) GW = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--prec") && i + 1 < n) PREC = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--kw") && i + 1 < n) KWON = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--sos") && i + 1 < n) SOSM = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--satc") && i + 1 < n) SATC = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--sim") && i + 1 < n) SIMM = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--hint") && i + 1 < n) HINTW = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--lem") && i + 1 < n) LEMK = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--orw") && i + 1 < n) ORW = ORW0 && atoi(tok[++i]);
        else if (!strcmp(tok[i], "--eh") && i + 1 < n) eh_parse(tok[++i]);
        else if (!strcmp(tok[i], "--tgt") && i + 1 < n) TGTM = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--ep") && i + 1 < n) EPM = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--sine") && i + 1 < n) { SINET = atof(tok[++i]); if (i + 1 < n && tok[i + 1][0] != '-') SINED = atoi(tok[++i]); }
        else if (!strcmp(tok[i], "--gt") && i + 1 < n) GTW = atoi(tok[++i]);
        else if (!strcmp(tok[i], "--ew") && i + 1 < n) { EW1 = 1; sscanf(tok[++i], "%lf,%lf,%lf,%lf,%lf,%lf", EP1, EP1 + 1, EP1 + 2, EP1 + 3, EP1 + 4, EP1 + 5); }
        else if (!strcmp(tok[i], "--ew2") && i + 1 < n) { EW2 = 1; W2ON = 1; sscanf(tok[++i], "%lf,%lf,%lf,%lf,%lf,%lf", EP2, EP2 + 1, EP2 + 2, EP2 + 3, EP2 + 4, EP2 + 5); }
        else if (!strcmp(tok[i], "--wt2") && i + 1 < n) { W2ON = 1; sscanf(tok[++i], "%d,%d,%d", &FW2, &VW2, &GW2); }
    }
}
#include <sys/wait.h>
#include <unistd.h>
static int run_child(int k, double lim, const char *base, const char *pj) {
    pid_t pid = fork();
    if (pid < 0) die("fork");
    if (pid == 0) {
        SCHED_RATIO = 5; apply_args(SCH[k].args);
        int st = attempt(lim, SCHED_RATIO, base, pj, 0);
        fflush(stdout); _exit(st > 0 ? 10 : st < 0 ? 20 : 0);
    }
    int ws; waitpid(pid, &ws, 0);
    if (WIFEXITED(ws) && WEXITSTATUS(ws) == 10) return 1;
    if (WIFEXITED(ws) && WEXITSTATUS(ws) == 20) return -1;
    return 0;
}
static int schedule(double limit, const char *base, const char *pj) {
    if (HAS_EQ) { SCH = SCHED_EQ; NSCH = sizeof SCHED_EQ / sizeof SCHED_EQ[0]; }
    else if (NDEF) { SCH = SCHED_UF; NSCH = sizeof SCHED_UF / sizeof SCHED_UF[0]; }   /* equality removed by unfolding */
    int n = NSCH; double top = 0;
    fflush(stdout);
    for (int k = 0; k < n; k++) {   /* the fitted schedule */
        double left = T0 + limit - now_s(); if (left <= 0.005) return 0;
        double lim = SCH[k].secs < left ? SCH[k].secs : left; if (SCH[k].secs > top) top = SCH[k].secs;
        int st = run_child(k, lim, base, pj); if (st) return st;
    }
    for (double slice = 2 * top;; slice *= 2)   /* then every setting again, with doubling slices */
        for (int k = 0; k < n; k++) {
            double left = T0 + limit - now_s(); if (left <= 0.005) return 0;
            int st = run_child(k, slice < left ? slice : left, base, pj); if (st) return st;
        }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: hyper PROBLEM.p [--root DIR] [--limit S] [--proof-json FILE]\n"); return 2; }
    const char *path = argv[1], *pj = NULL; char root[4096]; double limit = 30; int ratio = 5;
    { const char *q = strstr(path, "Problems/"); if (q) snprintf(root, sizeof root, "%.*s", (int)(q - path), path); else strcpy(root, "."); if (!root[0]) strcpy(root, "."); }
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "--root") && i + 1 < argc) snprintf(root, sizeof root, "%s", argv[++i]);
        else if (!strcmp(argv[i], "--limit") && i + 1 < argc) limit = atof(argv[++i]);
        else if (!strcmp(argv[i], "--proof-json") && i + 1 < argc) pj = argv[++i];
        else if (!strcmp(argv[i], "--ratio") && i + 1 < argc) ratio = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--magic")) MAGIC = SINGLE = 1;
        else if (!strcmp(argv[i], "--res")) RES = SINGLE = 1;
        else if (!strcmp(argv[i], "--single")) SINGLE = 1;
        else if (!strcmp(argv[i], "--sel") && i + 1 < argc) SELMODE = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--gw") && i + 1 < argc) GW = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--prec") && i + 1 < argc) PREC = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--kw") && i + 1 < argc) KWON = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--sos") && i + 1 < argc) SOSM = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--satc") && i + 1 < argc) SATC = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--sim") && i + 1 < argc) SIMM = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--hint") && i + 1 < argc) HINTW = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--lem") && i + 1 < argc) LEMK = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--orw") && i + 1 < argc) ORW = ORW0 && atoi(argv[++i]);
        else if (!strcmp(argv[i], "--eh") && i + 1 < argc) eh_parse(argv[++i]);
        else if (!strcmp(argv[i], "--tgt") && i + 1 < argc) TGTM = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--ep") && i + 1 < argc) EPM = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--sine") && i + 1 < argc) { SINET = atof(argv[++i]); if (i + 1 < argc && argv[i + 1][0] != '-') SINED = atoi(argv[++i]); }
        else if (!strcmp(argv[i], "--gt") && i + 1 < argc) GTW = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--ew") && i + 1 < argc) { EW1 = 1; sscanf(argv[++i], "%lf,%lf,%lf,%lf,%lf,%lf", EP1, EP1 + 1, EP1 + 2, EP1 + 3, EP1 + 4, EP1 + 5); }
        else if (!strcmp(argv[i], "--ew2") && i + 1 < argc) { EW2 = 1; W2ON = 1; sscanf(argv[++i], "%lf,%lf,%lf,%lf,%lf,%lf", EP2, EP2 + 1, EP2 + 2, EP2 + 3, EP2 + 4, EP2 + 5); }
        else if (!strcmp(argv[i], "--wt2") && i + 1 < argc) { W2ON = 1; sscanf(argv[++i], "%d,%d,%d", &FW2, &VW2, &GW2); }
        else if (!strcmp(argv[i], "--maxw") && i + 1 < argc) MAXW = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--wt") && i + 1 < argc) { sscanf(argv[++i], "%d,%d,%lf,%d", &FW, &VW, &HM, &LP); }
        else if (!strcmp(argv[i], "--cycle") && i + 1 < argc) set_cycle(argv[++i]);
    }
    T0 = now_s(); if (getenv("HYPER_NO_USIMP")) USIMP = 0; if (getenv("HYPER_NO_ORW")) ORW = ORW0 = 0; if (getenv("HYPER_NO_ESUB")) ESUB = 0; 
    for (int b = 0; b < MAXB; b++) for (int v = 0; v < MAXV; v++) BT[b][v] = -1;
    dt_init(&KEPT); dt_init(&ACT);
    parse_file(path, root, NULL, -1);
    unfold_defs();
    const char *base = strrchr(path, '/'); base = base ? base + 1 : path;
    if (getenv("HYPER_DUMP")) for (int r = 0; r < NR; r++) { fprintf(stderr, "%s: head %d nb %d nv %d\n", SY[R[r].name].name, R[r].head, R[r].nb, R[r].nv); }
    tgt_prepare();
    { LIBP = getenv("HYPER_LIB"); for (int i = 2; i + 1 < argc; i++) if (!strcmp(argv[i], "--lib")) LIBP = argv[i + 1]; HINTP = getenv("HYPER_HINTS"); for (int i = 2; i + 1 < argc; i++) if (!strcmp(argv[i], "--hints")) HINTP = argv[i + 1]; }   /* loaded by the first attempt that uses them */
    EQSYM = EQ;
    if (getenv("HYPER_CLASS")) { printf("%s eq %d defs %d out %d\n", base, HAS_EQ, NDEF, OUT_OF_CLASS); return 0; }
    if (OUT_OF_CLASS) { printf("%% SZS status GaveUp for %s\n%% reason %s\n", base, WHY); return 0; }
    if (SINGLE) { attempt(limit, ratio, base, pj, 1); return 0; }
    int st = schedule(limit, base, pj);
    if (st < 0) printf("%% SZS status Satisfiable for %s\n%% secs %.4f\n", base, now_s() - T0);
    else if (st == 0) printf("%% SZS status Timeout for %s\n%% secs %.4f\n", base, now_s() - T0);
    return 0;
}
