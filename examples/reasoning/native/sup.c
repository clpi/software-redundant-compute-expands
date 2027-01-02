/* sup.c: a superposition prover for clauses of any form (not only Horn), with proofs that
 * check_gen.py checks step by step.
 *
 * Clauses are sets of signed literals; a literal's atom is a predicate term or an equation =(l, r).
 * Calculus: ordered resolution, superposition (into any literal, also inside negative ones),
 * equality resolution, factoring and equality factoring, with negative literal selection and a
 * Knuth-Bendix order (every symbol weight 1). Simplification: tautology deletion, t != t literals
 * removed by equality resolution, forward demodulation by unit equations, forward subsumption.
 * Given-clause loop (weight and age queues). The order and the selection only prune the search; every
 * inference written to the proof is one check_gen.py repeats, so a wrong pruning choice can cost
 * completeness, never soundness. This prover never answers Satisfiable.
 *
 * build: cc -O2 -o sup sup.c
 * usage: sup PROBLEM.p [--root DIR] [--limit S] [--proof-json OUT] [--nosel] [--ratio N]
 */
#define _GNU_SOURCE
#include <sys/resource.h>
#include <limits.h>
#include <unistd.h>
#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>

static void die(const char *m) { fprintf(stderr, "sup: %s\n", m); exit(2); }
static void *xmalloc(size_t n) { void *p = malloc(n ? n : 1); if (!p) die("out of memory"); return p; }
static void *xrealloc(void *p, size_t n) { p = realloc(p, n ? n : 1); if (!p) die("out of memory"); return p; }
static int VARSUP = 1, IRRON = 1, BREFL = 1, SIDEON = 1, NOSTAMP;
static int HALT; static double DEADLINE = 1e30; static long HALTCHK, PAIRSTEP;   /* the time limit, checked inside a long given-clause step too */
static double now_s(void);
static void halt_check(void);
static double now_s(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec / 1e9; }
#define GROW(p, n, c) do { if ((n) >= (c)) { (c) = (c) ? (c) * 2 : 1024; while ((n) >= (c)) (c) *= 2; (p) = xrealloc((p), (size_t)(c) * sizeof(*(p))); } } while (0)

/* ---------------- symbols and hash-consed terms */
typedef struct { char *name; int arity, freq, nm, conj, kw, tg, occ, prk; } sym;   /* tg: a --tgt 2 definition symbol (lowest in the precedence); occ: order of first occurrence */   /* nm: split name index, or -1 */
static sym *SY; static int NSY, CSY;
static int sym_of(const char *s, int a) {
    for (int i = 0; i < NSY; i++) if (SY[i].arity == a && !strcmp(SY[i].name, s)) return i;
    GROW(SY, NSY, CSY); SY[NSY].name = strdup(s); SY[NSY].arity = a; SY[NSY].freq = 0; SY[NSY].nm = -1; SY[NSY].conj = 0; SY[NSY].kw = 1; SY[NSY].tg = 0; SY[NSY].occ = NSY; return NSY++;
}
static int EQ = -1;
typedef struct { int f, n, a0, w, ew, dp; unsigned char gr; uint64_t mask; } term;   /* f < 0: variable -f-1; dp = depth (a variable or constant is 1); w = symbol count; ew = passive-queue weight; mask = symbols below (all three kept per shared term, so no walk of the term tree) */
#define WCAP (1 << 29)
static int satadd(int a, int b) { long s = (long)a + b; return s > WCAP ? WCAP : (int)s; }
static term *T; static int NT, CT;
static int *AR; static long NAR, CAR;
static int *TH; static long THC;
#define ISVAR(t) (T[t].f < 0)
#define VNO(t) (-T[t].f - 1)
#define ARG(t, i) (AR[T[t].a0 + (i)])
static uint64_t hterm(int f, int n, const int *a) { uint64_t h = (uint64_t)(f + 7) * 0x9E3779B97F4A7C15ULL; for (int i = 0; i < n; i++) h = (h ^ (uint64_t)(unsigned)a[i]) * 1099511628211ULL; return h ^ (h >> 29); }
static int mk(int f, int n, const int *a) {
    if (THC == 0 || NT * 2 >= THC) {
        long nc = THC ? THC * 2 : 1 << 16; int *nh = xmalloc(nc * sizeof(int)); for (long i = 0; i < nc; i++) nh[i] = -1;
        for (int t = 0; t < NT; t++) { long j = hterm(T[t].f, T[t].n, AR + T[t].a0) & (nc - 1); while (nh[j] >= 0) j = (j + 1) & (nc - 1); nh[j] = t; }
        free(TH); TH = nh; THC = nc;
    }
    long j = hterm(f, n, a) & (THC - 1);
    while (TH[j] >= 0) { int t = TH[j]; if (T[t].f == f && T[t].n == n && !memcmp(AR + T[t].a0, a, n * sizeof(int))) return t; j = (j + 1) & (THC - 1); }
    GROW(T, NT, CT); while (NAR + n >= CAR) { CAR = CAR ? CAR * 2 : 1 << 16; AR = xrealloc(AR, CAR * sizeof(int)); }
    int id = NT++; T[id].f = f; T[id].n = n; T[id].a0 = (int)NAR; memcpy(AR + NAR, a, n * sizeof(int)); NAR += n;
    int w = f >= 0 ? SY[f].kw : 1, gr = f >= 0, ew = f >= 0 ? (SY[f].conj ? 2 : 3) : 2; uint64_t m = f >= 0 ? 1ULL << (f & 63) : 0;
    int dp = 0;
    for (int i = 0; i < n; i++) { w = satadd(w, T[a[i]].w); ew = satadd(ew, T[a[i]].ew); gr &= T[a[i]].gr; m |= T[a[i]].mask; if (T[a[i]].dp > dp) dp = T[a[i]].dp; }
    T[id].w = w; T[id].ew = ew; T[id].mask = m; T[id].gr = gr; T[id].dp = dp < INT_MAX ? dp + 1 : dp; TH[j] = id; return id;
}
static int mkvar(int v) { return mk(-v - 1, 0, NULL); }

/* ---------------- unification over banks (two clauses renamed apart) and one-way matching */
#define MAXV 512
#define MAXARITY 256
/* term depth: an input term deeper than MAXDEPTH is refused, and an inference whose result would be deeper is not
   made (so no proof is lost that uses only terms this deep). Every recursion over terms is then bounded by a few
   times MAXDEPTH, which keeps the stack small however the input is built */
#define MAXDEPTH 1000
#define MAXREC (4 * MAXDEPTH)
#define NBANK 3
#define MB 2
static int BT[NBANK][MAXV], BB[NBANK][MAXV];
static int TRB[1 << 18], TRV[1 << 18]; static int NTR;
static unsigned long long IST = 1;   /* bumped whenever bindings or the renaming session change: inst's per-term cache is valid only within one */
static void bind(int b, int v, int t, int tb) { IST++; BT[b][v] = t; BB[b][v] = tb; TRB[NTR] = b; TRV[NTR] = v; if (++NTR >= (1 << 18)) die("trail overflow"); }
static void undo_to(int m) { if (NTR > m) IST++; while (NTR > m) { NTR--; BT[TRB[NTR]][TRV[NTR]] = -1; } }
static inline void deref(int *t, int *b) { while (ISVAR(*t)) { int u = BT[*b][VNO(*t)]; if (u < 0) return; *b = BB[*b][VNO(*t)]; *t = u; } }
static int REC;   /* depth of the recursion under way in occurs, unify and inst */
static int occurs(int v, int vb, int t, int b) {   /* past MAXREC levels: answers yes, so the unifier fails */
    deref(&t, &b); if (ISVAR(t)) return VNO(t) == v && b == vb; if (T[t].gr) return 0;
    if (++REC > MAXREC) { REC--; return 1; }
    for (int i = 0; i < T[t].n; i++)
        if (occurs(v, vb, ARG(t, i), b)) { REC--; return 1; }
    REC--; return 0;
}
static long NUNI;
static int unify(int s, int sb, int t, int tb) {
    deref(&s, &sb); deref(&t, &tb);
    if (ISVAR(s)) { if (ISVAR(t) && VNO(s) == VNO(t) && sb == tb) return 1; if (occurs(VNO(s), sb, t, tb)) return 0; bind(sb, VNO(s), t, tb); return 1; }
    if (ISVAR(t)) { if (occurs(VNO(t), tb, s, sb)) return 0; bind(tb, VNO(t), s, sb); return 1; }
    if (T[s].f != T[t].f) return 0;
    if (T[s].gr && T[t].gr) return s == t;
    if (s == t && sb == tb) return 1;
    if (++REC > MAXREC) { REC--; return 0; }   /* too deep: no unifier (an inference not made, never a wrong one) */
    for (int i = 0; i < T[s].n; i++) if (!unify(ARG(s, i), sb, ARG(t, i), tb)) { REC--; return 0; }
    REC--; return 1;
}
/* match pattern g (variables in bank MB) onto s, whose variables are constants here */
static int match(int g, int s) {
    if (ISVAR(g)) { int v = VNO(g); if (BT[MB][v] >= 0) return BT[MB][v] == s; bind(MB, v, s, -1); return 1; }
    if (T[g].f != T[s].f) return 0; if (T[g].gr) return g == s;
    for (int i = 0; i < T[g].n; i++) if (!match(ARG(g, i), ARG(s, i))) return 0; return 1;
}
static int all_bound(int g) { if (ISVAR(g)) return BT[MB][VNO(g)] >= 0; if (T[g].gr) return 1; for (int i = 0; i < T[g].n; i++) if (!all_bound(ARG(g, i))) return 0; return 1; }
static int minst(int g) {   /* the pattern under the current match */
    if (ISVAR(g)) { int u = BT[MB][VNO(g)]; return u >= 0 ? u : g; }
    if (T[g].gr) return g; int a[MAXARITY]; for (int i = 0; i < T[g].n; i++) a[i] = minst(ARG(g, i)); return mk(T[g].f, T[g].n, a);
}
/* instantiate under the bindings, renaming the variables met to 0, 1, ... (one session per clause) */
static int RMAP[NBANK][MAXV], RMB[MAXV * NBANK], RMV[MAXV * NBANK], RMN, RMOVER;
static void inst_reset(void) { for (int i = 0; i < RMN; i++) RMAP[RMB[i]][RMV[i]] = -1; RMN = 0; RMOVER = 0; IST++; }
/* inst's cache: a shared subterm (in one bank) met twice is instantiated once, so the work is the size of
   the term as a graph, not as a tree (a superposition of a long axiom into itself makes trees exponential) */
static int *IMR; static unsigned long long *IMS; static long IMC;   /* 64-bit stamps: no wrap */
static int inst_memo_get(int t, int b) { long k = (long)t * NBANK + b; return k < IMC && IMS[k] == IST ? IMR[k] : -1; }
static void inst_memo_put(int t, int b, int r) {
    long k = (long)t * NBANK + b;
    if (k >= IMC) { long nc = IMC ? IMC : 1 << 16; while (nc <= k) nc *= 2; IMR = xrealloc(IMR, nc * sizeof(int)); IMS = xrealloc(IMS, nc * sizeof(*IMS)); memset(IMS + IMC, 0, (nc - IMC) * sizeof(*IMS)); IMC = nc; }
    IMS[k] = IST; IMR[k] = r;
}
static int inst(int t, int b) {
    deref(&t, &b);
    if (ISVAR(t)) { int v = VNO(t); if (RMAP[b][v] < 0) { if (RMN >= MAXV) { RMOVER = 1; return mkvar(0); } RMAP[b][v] = RMN; RMB[RMN] = b; RMV[RMN] = v; RMN++; } return mkvar(RMAP[b][v]); }
    if (T[t].gr) return t; int r = inst_memo_get(t, b); if (r >= 0) return r;
    if (REC >= MAXREC) { RMOVER = 1; return mkvar(0); }   /* the result would be far too deep: finish drops it */
    REC++; int a[MAXARITY]; for (int i = 0; i < T[t].n; i++) a[i] = inst(ARG(t, i), b); REC--;
    r = mk(T[t].f, T[t].n, a); inst_memo_put(t, b, r); return r;
}
static int inst_rep(int t, int b, const int *path, int len, int r, int rb) {   /* t with the subterm at path replaced by r */
    if (len == 0) return inst(r, rb);
    int a[MAXARITY]; for (int i = 0; i < T[t].n; i++) a[i] = i == path[0] ? inst_rep(ARG(t, i), b, path + 1, len - 1, r, rb) : inst(ARG(t, i), b);
    return mk(T[t].f, T[t].n, a);
}

/* ---------------- Knuth-Bendix order on terms (variables compared as themselves) */
#define KINC 0
#define KGT 1
#define KLT 2
#define KEQ 3
static int VC[MAXV]; static int VT[4096], NVT;
/* each shared term's variables with their counts, worked out once from its arguments' (a sorted list of
   (variable, count) pairs), so the KBO variable condition costs the number of distinct variables, not
   the size of the term as a tree */
static long *VOFF; static int *VLEN; static long CVOFF;
static int *VP; static long NVP, CVP;
static void vvec(int t, int **out, int *len) {
    if (t >= CVOFF) { long nc = CVOFF ? CVOFF : 1 << 16; while (nc <= t) nc *= 2; VOFF = xrealloc(VOFF, nc * sizeof(long)); VLEN = xrealloc(VLEN, nc * sizeof(int)); for (long i = CVOFF; i < nc; i++) VOFF[i] = -1; CVOFF = nc; }
    if (VOFF[t] < 0) {
        int tmpv[2 * MAXV], n = 0;
        for (int i = 0; i < T[t].n; i++) {
            int a = ARG(t, i); if (T[a].gr) continue;
            int one[2], *av, al;
            if (ISVAR(a)) { one[0] = VNO(a); one[1] = 1; av = one; al = 1; } else { vvec(a, &av, &al); }
            for (int k = 0; k < al; k++) {   /* merge into tmpv (sorted by variable) */
                int v = av[2 * k], c = av[2 * k + 1], p = 0;
                while (p < n && tmpv[2 * p] < v) p++;
                if (p < n && tmpv[2 * p] == v) { tmpv[2 * p + 1] = satadd(tmpv[2 * p + 1], c); continue; }
                if (n >= MAXV) continue;
                memmove(tmpv + 2 * p + 2, tmpv + 2 * p, (size_t)(n - p) * 2 * sizeof(int)); tmpv[2 * p] = v; tmpv[2 * p + 1] = c; n++;
            }
            if (!ISVAR(a)) av = NULL;   /* VP may have moved */
        }
        while (NVP + 2 * n >= CVP) { CVP = CVP ? CVP * 2 : 1 << 16; VP = xrealloc(VP, CVP * sizeof(int)); }
        VOFF[t] = NVP; VLEN[t] = n; memcpy(VP + NVP, tmpv, (size_t)n * 2 * sizeof(int)); NVP += 2 * n;
    }
    *out = VP + VOFF[t]; *len = VLEN[t];
}
static void vbal(int t, int d) {
    if (ISVAR(t)) { int v = VNO(t); if (v < MAXV) { if (VC[v] == 0 && NVT < 4096) VT[NVT++] = v; VC[v] += d; } return; }
    if (T[t].gr) return;
    int *vv, n; vvec(t, &vv, &n);
    for (int k = 0; k < n; k++) { int v = vv[2 * k]; if (v < MAXV) { if (VC[v] == 0 && NVT < 4096) VT[NVT++] = v; VC[v] += d * vv[2 * k + 1]; } }
}
static int EEXACT; static int PRESAT;
static int SOSM = 'g';   /* --sos g|n|0: the set of support that SimulateSOS and DeferSOS read. g (default): the negated conjecture
                            and what is derived from it; n: input clauses with no positive literal and their descendants (E
                            without use_tptp_sos); 0: none (E with use_tptp_sos on a CNF problem, whose negated_conjecture
                            clauses are not of E's type conjecture) */
static int PRECF;   /* --prec f: by fewer occurrences only (E's invfreq), arity not first */
static int KCONST = -1;   /* --kconst 1: constants weigh 1 in the term order; g: as the weight scheme gives (E's to_const_weight) */
static const char *SYMW; static int PRECM = 'a'; static int HACKMAXU = -1;   /* --prec a (default), f, o (first occurrence, later greater), r (reverse arity), F (more occurrences greater) */
static int prec_gt(int f, int g) {   /* equality least; then by arity, then by fewer occurrences, then by index */
    if (f == EQ) return 0; if (g == EQ) return 1;
    if (SY[f].tg != SY[g].tg) return SY[g].tg;   /* goal definition symbols lowest (--tgt 2), so t -> sF(X..) orients */
    if (PRECM == 'x') return SY[f].prk > SY[g].prk;   /* --symw: a precedence read from a file */
    if (PRECM == 'o') return f > g;
    if (PRECM == 'r') { if (SY[f].arity != SY[g].arity) return SY[f].arity < SY[g].arity; if (SY[f].freq != SY[g].freq) return SY[f].freq < SY[g].freq; return f > g; }
    if (PRECM == 'F') { if (SY[f].freq != SY[g].freq) return SY[f].freq > SY[g].freq; return f > g; }
    if (PRECM == 'c' || PRECM == 'm') {   /* E's invfreqconjmax: conjecture symbols above the rest, then by fewer occurrences, then
                                         arity; invfreqconstmin: constants least (the more frequent above), the rest by
                                         fewer occurrences, then arity; then first occurrence */
        long k1f, k2f, k3f, k1g, k2g, k3g;
        if (PRECM == 'c') { k1f = SY[f].conj != 0; k2f = -SY[f].freq; k3f = SY[f].arity; k1g = SY[g].conj != 0; k2g = -SY[g].freq; k3g = SY[g].arity; }
        else { k1f = SY[f].arity == 0 ? -(1L << 40) : -SY[f].freq; k2f = SY[f].arity == 0 ? SY[f].freq : SY[f].arity; k3f = 0;
               k1g = SY[g].arity == 0 ? -(1L << 40) : -SY[g].freq; k2g = SY[g].arity == 0 ? SY[g].freq : SY[g].arity; k3g = 0; }
        if (k1f != k1g) return k1f > k1g; if (k2f != k2g) return k2f > k2g; if (k3f != k3g) return k3f > k3g; return SY[f].occ > SY[g].occ;
    }
    if (PRECM == 'h') {   /* E's invfreqhack: constants least (more frequent smaller), the most frequent unary symbols
                             greatest, the rest by fewer occurrences then arity, then first occurrence */
        long k1f, k2f, k1g, k2g;
        k1f = SY[f].arity == 0 ? -(1L << 40) : SY[f].arity == 1 && SY[f].freq == HACKMAXU ? (1L << 40) : -SY[f].freq;
        k2f = SY[f].arity == 0 ? -SY[f].freq : SY[f].arity == 1 && SY[f].freq == HACKMAXU ? 0 : SY[f].arity;
        k1g = SY[g].arity == 0 ? -(1L << 40) : SY[g].arity == 1 && SY[g].freq == HACKMAXU ? (1L << 40) : -SY[g].freq;
        k2g = SY[g].arity == 0 ? -SY[g].freq : SY[g].arity == 1 && SY[g].freq == HACKMAXU ? 0 : SY[g].arity;
        if (k1f != k1g) return k1f > k1g; if (k2f != k2g) return k2f > k2g; return SY[f].occ > SY[g].occ;
    }
    if (!PRECF && SY[f].arity != SY[g].arity) return SY[f].arity > SY[g].arity;
    if (SY[f].freq != SY[g].freq) return SY[f].freq < SY[g].freq;
    if (PRECF && EEXACT && SY[f].arity != SY[g].arity) return SY[f].arity > SY[g].arity;   /* E's invfreq breaks a tie by arity */
    return f > g;
}
/* --lpo: the lexicographic path order instead of KBO (same precedence). Terms are shared and variables
   compare as themselves, so s > t depends on the two ids alone and is memoized for the whole run. */
static int LPO;
static uint64_t *LPK; static unsigned char *LPV; static long LPCAP, LPN;   /* key s<<32|t (never 0: s == t is not stored) */
static int var_in(int v, int t);
static int lpo_gt(int s, int t);
static long lpo_slot(uint64_t k) { return (long)(((k * 0x9E3779B97F4A7C15ULL) >> 17) & (uint64_t)(LPCAP - 1)); }
static int lpo_memo(int s, int t, int *r) {
    if (!LPCAP) return 0; uint64_t k = ((uint64_t)(unsigned)s << 32) | (unsigned)t;
    for (long j = lpo_slot(k);; j = (j + 1) & (LPCAP - 1)) { if (!LPK[j]) return 0; if (LPK[j] == k) { *r = LPV[j]; return 1; } }
}
static void lpo_put(int s, int t, int r) {
    if ((LPN + 1) * 2 >= LPCAP) {
        long oc = LPCAP; uint64_t *ok = LPK; unsigned char *ov = LPV;
        long nc = LPCAP ? LPCAP * 2 : 1 << 16;
        if (nc > (1L << 25)) { memset(LPK, 0, LPCAP * sizeof(uint64_t)); LPN = 0; }   /* full: start the memo over */
        else {
            uint64_t *nk = calloc(nc, sizeof(uint64_t)); unsigned char *nvl = malloc(nc);
            if (!nk || !nvl) { free(nk); free(nvl); free(ok); free(ov); die("out of memory"); }
            LPK = nk; LPV = nvl; LPCAP = nc;
            for (long i = 0; i < oc; i++) if (ok[i]) { long j = lpo_slot(ok[i]); while (LPK[j]) j = (j + 1) & (LPCAP - 1); LPK[j] = ok[i]; LPV[j] = ov[i]; }
            free(ok); free(ov);
        }
    }
    uint64_t k = ((uint64_t)(unsigned)s << 32) | (unsigned)t;
    long j = lpo_slot(k); while (LPK[j]) j = (j + 1) & (LPCAP - 1); LPK[j] = k; LPV[j] = (unsigned char)r; LPN++;
}
static int lpo_ge(int s, int t) { return s == t || lpo_gt(s, t); }
static int lpo_gt(int s, int t) {
    if (s == t || ISVAR(s)) return 0;
    if (ISVAR(t)) return var_in(t, s);
    int r; if (lpo_memo(s, t, &r)) return r;
    r = 0;
    for (int i = 0; i < T[s].n && !r; i++) if (lpo_ge(ARG(s, i), t)) r = 1;
    if (!r) {
        int f = T[s].f, g = T[t].f;
        if (f == g) {
            int i = 0; while (i < T[s].n && ARG(s, i) == ARG(t, i)) i++;
            if (i < T[s].n && lpo_gt(ARG(s, i), ARG(t, i))) { r = 1; for (int j = i + 1; j < T[t].n && r; j++) if (!lpo_gt(s, ARG(t, j))) r = 0; }
        } else if (prec_gt(f, g)) { r = 1; for (int j = 0; j < T[t].n && r; j++) if (!lpo_gt(s, ARG(t, j))) r = 0; }
    }
    lpo_put(s, t, r); return r;
}
static int kbo_lex(int s, int t);
static int kbo(int s, int t) {
    if (s == t) return KEQ;
    if (LPO) return lpo_gt(s, t) ? KGT : lpo_gt(t, s) ? KLT : KINC;
    NVT = 0; vbal(s, 1); vbal(t, -1); int sge = 1, tge = 1;
    for (int i = 0; i < NVT; i++) { if (VC[VT[i]] < 0) sge = 0; if (VC[VT[i]] > 0) tge = 0; VC[VT[i]] = 0; }
    if (T[s].w > T[t].w) return sge ? KGT : KINC;
    if (T[t].w > T[s].w) return tge ? KLT : KINC;
    if (ISVAR(s) || ISVAR(t)) return KINC;
    if (T[s].f != T[t].f) return prec_gt(T[s].f, T[t].f) ? (sge ? KGT : KINC) : (tge ? KLT : KINC);
    int r = kbo_lex(s, t);
    if (r == KGT) return sge ? KGT : KINC; if (r == KLT) return tge ? KLT : KINC; return r;
}
static int kbo_lex(int s, int t) { for (int i = 0; i < T[s].n; i++) { int r = kbo(ARG(s, i), ARG(t, i)); if (r != KEQ) return r; } return KEQ; }

/* ---------------- clauses */
enum { R_INPUT, R_RES, R_SUP, R_EQRES, R_FACT, R_EQFACT, R_LEMMA, R_DEFINE, R_COMP, R_SPLITDEF, R_FUNDEF, R_ACRES };
typedef struct { int n, l0, nv, w, sel, p1, p2, a, b, d, e, pa0, plen, name, ew; long age; char st, rule, goal, psel, sim, init, sos, gv; uint64_t mask, gm; } clause;   /* psel: E's P-selection, every positive literal selected too */   /* st: 0 record only, 1 passive, 2 active, 3 gone */
static clause *C; static int NC, CC;
static char *LS; static int *LA; static char *LE; static long NL, CL;   /* sign, atom, eligible */
static int *PATHS; static long NPATH, CPATH;
static int SELON = 1, RATIO = 4, GOALPICKS = 1, AGEPICKS = 1, KBOW = 0, FEATURES = 0;
static char **LEMPROOF; static int NLEM, CLEM;   /* lemma proofs, as text */
static long MAXGIVEN = 1L << 62;
static long AGE, GIVEN, GENERATED, KEPT, SUBSUMED, REWRITES;
static uint64_t tmask(int t, uint64_t m) { return m | T[t].mask; }
/* the weight that orders the passive queue (not the term order): a symbol of the conjecture counts 2,
   any other 3, a variable 2; a positive literal half again as heavy (E's conjecture-relative weights) */
static int term_ew(int t) { return T[t].ew; }
static int clause_ew(int c);
static int new_clause(int n, const char *sg, const int *at, int nv, char rule, int p1, int p2, int a, int b, int d, int e, const int *path, int plen) {
    GROW(C, NC, CC);
    while (NL + n >= CL) { CL = CL ? CL * 2 : 1 << 16; LS = xrealloc(LS, CL); LA = xrealloc(LA, CL * sizeof(int)); LE = xrealloc(LE, CL); }
    int id = NC++; clause *c = &C[id]; memset(c, 0, sizeof *c);
    c->n = n; c->l0 = (int)NL; c->nv = nv; c->rule = rule; c->p1 = p1; c->p2 = p2; c->a = a; c->b = b; c->d = d; c->e = e; c->sel = -1; c->name = -1; c->age = AGE++;
    int w = 0; uint64_t m = 0; for (int i = 0; i < n; i++) { LS[NL + i] = sg[i]; LA[NL + i] = at[i]; LE[NL + i] = 1; w = satadd(w, T[at[i]].w); m = tmask(at[i], m); }
    NL += n; c->w = w; c->mask = m;
    /* what the clause can give in an inference, as symbol bits: the predicate of each positive non-equality literal
       (resolution needs it in the other clause) and the top symbol of each side of each positive equation
       (superposition needs it at a non-variable position of the other clause); gv: a side is a variable, which
       may superpose anywhere. Taken over every positive literal, so it holds whatever is selected later */
    for (int i = 0; i < n; i++) if (sg[i]) {
        int t = at[i];
        if (T[t].f == EQ) { for (int d = 0; d < 2; d++) { int l = AR[T[t].a0 + d]; if (T[l].f < 0) c->gv = 1; else c->gm |= 1ULL << (T[l].f & 63); } }
        else c->gm |= 1ULL << (T[t].f & 63);
    }
    c->goal = (p1 >= 0 && C[p1].goal) || (p2 >= 0 && C[p2].goal);
    c->sos = (p1 >= 0 && C[p1].sos) || (p2 >= 0 && C[p2].sos);
    c->ew = clause_ew(id);
    while (NPATH + plen >= CPATH) { CPATH = CPATH ? CPATH * 2 : 1 << 14; PATHS = xrealloc(PATHS, CPATH * sizeof(int)); }
    c->pa0 = (int)NPATH; c->plen = plen; if (plen) memcpy(PATHS + NPATH, path, plen * sizeof(int)); NPATH += plen;
    return id;
}
#define SG(c, i) LS[C[c].l0 + (i)]
#define AT(c, i) LA[C[c].l0 + (i)]
#define EL(c, i) LE[C[c].l0 + (i)]
#define ISEQ(t) (T[t].f == EQ)
static double NWC = 1;   /* --nwc X: a clause not derived from the negated conjecture weighs X times as much (Vampire's nongoal_weight_coefficient) */
static int clause_ew(int c) { int w = 0; for (int i = 0; i < C[c].n; i++) { int x = term_ew(AT(c, i)); w = satadd(w, SG(c, i) ? (3 * x) / 2 : x); }
    if (NWC != 1 && !C[c].goal) { double y = w * NWC; w = y > WCAP ? WCAP : (int)y; } return w; }
#define ISLAB(c, i) (SY[T[AT(c, i)].f].nm >= 0)   /* a split name: a label, never part of an inference */
static int NNM, CNM; static int *NMSYM, *NMDEF, *NMCOMPP, *NMCOMPN; static char *MODEL, *PHASE; static signed char *ASG;
static int lab_var(int c, int i) { return SY[T[AT(c, i)].f].nm; }


/* literal order: the multiset extension of KBO over {s, t} (positive) or {s, s, t, t} (negative);
   a predicate atom P stands as P = TOP, TOP below everything */
#define TOP (-2)
static int ecmp(int x, int y) { if (x == y) return KEQ; if (x == TOP) return KLT; if (y == TOP) return KGT; return kbo(x, y); }
static int lit_elems(int sg, int at, int *e) {
    int l = ISEQ(at) ? ARG(at, 0) : at, r = ISEQ(at) ? ARG(at, 1) : TOP;
    if (sg) { e[0] = l; e[1] = r; return 2; } e[0] = e[1] = l; e[2] = e[3] = r; return 4;
}
static int ms_gt(const int *m, int nm, const int *n, int nn) {   /* multiset m > n */
    int um[4] = {1, 1, 1, 1}, un[4] = {1, 1, 1, 1};
    for (int i = 0; i < nm; i++) for (int j = 0; j < nn; j++) if (um[i] && un[j] && ecmp(m[i], n[j]) == KEQ) { um[i] = un[j] = 0; break; }
    int any = 0; for (int i = 0; i < nm; i++) any |= um[i]; if (!any) return 0;
    for (int j = 0; j < nn; j++) { if (!un[j]) continue; int dom = 0; for (int i = 0; i < nm && !dom; i++) if (um[i] && ecmp(m[i], n[j]) == KGT) dom = 1; if (!dom) return 0; }
    return 1;
}
static int lit_gt(int s1, int a1, int s2, int a2) { int m[4], n[4]; int nm = lit_elems(s1, a1, m), nn = lit_elems(s2, a2, n); return ms_gt(m, nm, n, nn); }
static int nvars_of(int t) { if (ISVAR(t)) return 1; if (T[t].gr) return 0; int n = 0; for (int i = 0; i < T[t].n; i++) n += nvars_of(ARG(t, i)); return n; }
static int lit_diff(int at) { if (!ISEQ(at)) return T[at].w; int d = T[ARG(at, 0)].w - T[ARG(at, 1)].w; return d < 0 ? -d : d; }
static int var_in(int v, int t) { if (ISVAR(t)) return t == v; if (T[t].gr) return 0; for (int i = 0; i < T[t].n; i++) if (var_in(v, ARG(t, i))) return 1; return 0; }
static int vars_covered(int t, int c) {   /* every variable of t occurs in a negative literal of c */
    if (ISVAR(t)) { for (int j = 0; j < C[c].n; j++) if (!SG(c, j) && var_in(t, AT(c, j))) return 1; return 0; }
    if (T[t].gr) return 1; for (int i = 0; i < T[t].n; i++) if (!vars_covered(ARG(t, i), c)) return 0; return 1;
}
static int PSEL, SCDIFF;   /* --psel: E's PSelectComplex family; SCDIFF: select_complex took its last branch */
static int select_complex(int c) {   /* E's SelectComplex: a negative x != y; else the lightest ground negative; else the largest size difference */
    int best = -1, bw = 1 << 30; SCDIFF = 0;
    for (int i = 0; i < C[c].n; i++) { if (SG(c, i) || ISLAB(c, i)) continue; int a = AT(c, i); if (ISEQ(a) && ISVAR(ARG(a, 0)) && ISVAR(ARG(a, 1))) return i; }
    for (int i = 0; i < C[c].n; i++) { if (SG(c, i) || ISLAB(c, i) || !T[AT(c, i)].gr) continue; if (T[AT(c, i)].w < bw) { bw = T[AT(c, i)].w; best = i; } }
    if (best >= 0) return best; bw = -1; SCDIFF = 1;
    for (int i = 0; i < C[c].n; i++) { if (SG(c, i) || ISLAB(c, i)) continue; int d = lit_diff(AT(c, i)); if (d > bw) { bw = d; best = i; } }
    return best;
}
static int *PCNT, CPCNT;   /* per predicate: eligible positive literals of processed clauses (for lookahead selection) */
static int *NCNT, CNCNT;   /* per predicate: eligible negative literals of processed clauses */
static void ncnt_add(int f) { if (f >= CNCNT) { int n = CNCNT ? CNCNT : 64; while (n <= f) n *= 2; NCNT = xrealloc(NCNT, n * sizeof(int)); memset(NCNT + CNCNT, 0, (n - CNCNT) * sizeof(int)); CNCNT = n; } NCNT[f]++; }
static void pcnt_add(int f) { if (f >= CPCNT) { int n = CPCNT ? CPCNT : 64; while (n <= f) n *= 2; PCNT = xrealloc(PCNT, n * sizeof(int)); memset(PCNT + CPCNT, 0, (n - CPCNT) * sizeof(int)); CPCNT = n; } PCNT[f]++; }
static void set_elig(int c) {   /* maximal literals, then selection, before any substitution */
    clause *x = &C[c]; x->sel = -1; x->psel = 0;
    int nmax = 0, pos = 0, neg = 0;
    for (int i = 0; i < x->n; i++) {
        if (ISLAB(c, i)) { EL(c, i) = 0; continue; }
        if (SG(c, i)) pos++; else neg++;
        int el = 1; for (int j = 0; j < x->n && el; j++) if (j != i && !ISLAB(c, j) && lit_gt(SG(c, j), AT(c, j), SG(c, i), AT(c, i))) el = 0; EL(c, i) = el; nmax += el;
    }
    if (!SELON || !neg) return;
    if (SELON <= 3) {   /* 1: heaviest negative literal; 2: the same, only in clauses with a positive literal; 3: a negative
                           literal with fewest variables (ground first), heaviest among those */
        if (SELON != 2 || pos) {
            int best = -1, bw = -1, bv = 1 << 30;
            for (int i = 0; i < x->n; i++) {
                if (SG(c, i) || ISLAB(c, i)) continue;
                int w = T[AT(c, i)].w, v = SELON == 3 ? nvars_of(AT(c, i)) : 0;
                if (v < bv || (v == bv && w > bw)) { bv = v; bw = w; best = i; }
            }
            x->sel = best;
        }
        return;
    }
    if (SELON == 11 || SELON == 12) {   /* lookahead over the negative literals and the maximal positive ones: the literal with the fewest
                            eligible partners among the processed clauses; if that is a maximal positive literal, nothing is
                            selected (ordered inferences on the maximal literals), else that negative literal is. 11 counts the
                            input clauses' literals, 12 those and the processed clauses' eligible ones */
        int best = -1, bpos = 0; long bk = 0;
        for (int i = 0; i < x->n; i++) {
            if (ISLAB(c, i) || (SG(c, i) && !EL(c, i))) continue; int a = AT(c, i), f = T[a].f;
            int *cnt = SG(c, i) ? NCNT : PCNT; int cc = SG(c, i) ? CNCNT : CPCNT;
            long k = ((long)(f < cc ? cnt[f] : 0) << 24) - T[a].w;
            if (best < 0 || k < bk) { bk = k; best = i; bpos = SG(c, i); }
        }
        x->sel = bpos ? -1 : best; return;
    }
    if (SELON == 9 || SELON == 10) {   /* lookahead: the negative literal whose predicate heads the fewest eligible positive
                                          literals among the processed clauses (fewest inference partners), heaviest on
                                          a tie; 10 only when the clause is not Horn with one maximal literal */
        if (SELON == 10 && pos <= 1 && nmax == 1) return;
        int best = -1; long bk = 0;
        for (int i = 0; i < x->n; i++) {
            if (SG(c, i) || ISLAB(c, i)) continue; int a = AT(c, i), f = T[a].f;
            long k = ((long)(f < CPCNT ? PCNT[f] : 0) << 24) - T[a].w;
            if (best < 0 || k < bk) { bk = k; best = i; }
        }
        x->sel = best; return;
    }
    int horn = pos <= 1;
    if (SELON == 4) { x->sel = select_complex(c); x->psel = PSEL && SCDIFF && x->sel >= 0; return; }                         /* E's SelectComplex */
    if (SELON == 5) { if (!(horn && nmax == 1)) { x->sel = select_complex(c); x->psel = PSEL && SCDIFF && x->sel >= 0; } return; } /* ... except a Horn clause with one maximal literal */
    if (SELON == 6) {                                                                   /* ... except a range-restricted Horn clause */
        int rr = horn; for (int i = 0; i < x->n && rr; i++) if (SG(c, i) && !ISLAB(c, i) && !vars_covered(AT(c, i), c)) rr = 0;
        if (!rr) { x->sel = select_complex(c); x->psel = PSEL && SCDIFF && x->sel >= 0; } return;
    }
    /* 7: E's SelectMaxLComplexAvoidPosPred (only with two or more maximal literals); 8: SelectNewComplexAHP.
       Both avoid a negative literal whose predicate also heads a positive literal. */
    if (SELON == 7 && nmax <= 1) return;
    long best = -1; long bk = 0;
    for (int i = 0; i < x->n; i++) {
        if (SG(c, i) || ISLAB(c, i)) continue; int a = AT(c, i), f = T[a].f, share = 0;
        if (!ISEQ(a)) for (int j = 0; j < x->n && !share; j++) if (SG(c, j) && !ISLAB(c, j) && T[AT(c, j)].f == f) share = 1;
        long key;
        if (SELON == 7) {
            int cls = ISEQ(a) && ISVAR(ARG(a, 0)) && ISVAR(ARG(a, 1)) ? 0 : T[a].gr ? 1 : 2;
            key = ((long)(!EL(c, i)) << 40) | ((long)share << 36) | ((long)cls << 32) | (long)(1000000 - lit_diff(a));
        } else {
            int cls = T[a].gr ? 0 : 1; long w2 = T[a].gr ? T[a].w : (ISEQ(a) ? (T[ARG(a, 0)].w > T[ARG(a, 1)].w ? T[ARG(a, 0)].w : T[ARG(a, 1)].w) : T[a].w);
            key = ((long)cls << 40) | (w2 << 4) | share;
        }
        if (best < 0 || key < bk) { bk = key; best = i; }
    }
    x->sel = (int)best;
}
static int elig_into(int c, int i) { return C[c].sel >= 0 ? (i == C[c].sel || (C[c].psel && SG(c, i) && !ISLAB(c, i))) : EL(c, i); }
static int elig_from(int c, int i) { return C[c].sel < 0 ? SG(c, i) && EL(c, i) : !EEXACT && C[c].psel && SG(c, i) && !ISLAB(c, i); }   /* E never paramodulates from a selected positive literal (ClauseCollectFromTerms) */

/* ---------------- building inference results */
static char NSG[4096]; static int NAT[4096]; static int NN;
static int RESULT;   /* id of the last raw result, or -1 */
static void push_lit(int sg, int at) { if (NN < 4096) { NSG[NN] = (char)sg; NAT[NN] = at; NN++; } }
static int EORD;   /* under --eexact, set just before finish: 1 a resolvent, 2 a paramodulant (E's literal order, below) */
static void e_order(int rule, int p1) {
    /* E builds a resolvent as the literals of the clause with the negative literal, then those of the clause with
       the positive one (P = $true paramodulated into ~P), and a paramodulant as the rewritten literal, the other
       literals of the clause rewritten into, then those of the equation's clause; ClauseAlloc then puts the positive
       literals first, each sign in that order */
    char sg[4096]; int at[4096], n = 0;
    if (EORD == 1 && rule == R_RES) { int k = C[p1].n - 1; for (int i = k; i < NN; i++) { sg[n] = NSG[i]; at[n++] = NAT[i]; } for (int i = 0; i < k && i < NN; i++) { sg[n] = NSG[i]; at[n++] = NAT[i]; } }
    else for (int i = 0; i < NN; i++) { sg[n] = NSG[i]; at[n++] = NAT[i]; }
    NN = 0;
    for (int pass = 1; pass >= 0; pass--) for (int i = 0; i < n; i++) if ((sg[i] != 0) == pass) push_lit(sg[i], at[i]);
}
static int too_deep(void) { for (int i = 0; i < NN; i++) if (T[NAT[i]].dp > MAXDEPTH) return 1; return 0; }
static int EPM;   /* EORD 2: index of the rewritten literal among those pushed */
static int finish(char rule, int p1, int p2, int a, int b, int d, int e, const int *path, int plen) {
    if (RMOVER || NN >= 4096 || too_deep()) { inst_reset(); EORD = 0; NN = 0; return -1; }
    if (EEXACT) {
        if (EORD == 2 && EPM > 0 && EPM < NN) { char s0 = NSG[EPM]; int a0 = NAT[EPM]; for (int i = EPM; i > 0; i--) { NSG[i] = NSG[i - 1]; NAT[i] = NAT[i - 1]; } NSG[0] = s0; NAT[0] = a0; }
        e_order(rule, p1);
    }
    EORD = 0;
    /* the clause is a set: a literal written twice is one literal */
    char sg[4096]; int at[4096], n = 0;
    for (int i = 0; i < NN; i++) { int dup = 0; for (int j = 0; j < n && !dup; j++) if (sg[j] == NSG[i] && at[j] == NAT[i]) dup = 1; if (!dup) { sg[n] = NSG[i]; at[n] = NAT[i]; n++; } }
    int nv = RMN; inst_reset();
    GENERATED++;
    return new_clause(n, sg, at, nv, rule, p1, p2, a, b, d, e, path, plen);
}

/* the same, for literals already in the parent's variables (a rewrite step): no renaming, nv as given */
static int finish_keep(char rule, int p1, int p2, int a, int b, int d, int e, const int *path, int plen, int nv) {
    if (NN >= 4096 || too_deep()) { NN = 0; return -1; }
    char sg[4096]; int at[4096], n = 0;
    for (int i = 0; i < NN; i++) { int dup = 0; for (int j = 0; j < n && !dup; j++) if (sg[j] == NSG[i] && at[j] == NAT[i]) dup = 1; if (!dup) { sg[n] = NSG[i]; at[n] = NAT[i]; n++; } }
    GENERATED++;
    return new_clause(n, sg, at, nv, rule, p1, p2, a, b, d, e, path, plen);
}
static int replace_path(int t, const int *path, int len, int r) {   /* t with the subterm at path replaced by r */
    if (len == 0) return r;
    int a[MAXARITY]; for (int i = 0; i < T[t].n; i++) a[i] = ARG(t, i);
    a[path[0]] = replace_path(ARG(t, path[0]), path + 1, len - 1, r); return mk(T[t].f, T[t].n, a);
}

/* ---------------- simplification */
static int demod_lookup(int t, int *code, int *rr);
static void dm_add(int code);
static int **DEMOD; static int *NDEMOD, *CDEMOD; static int DEMODCAP;   /* unit equations, by the top symbol of the side that rewrites */
static int *ACT; static long NACT, CACT;
static int *IRR; static long CIRR; static int EPOCH = 1;
static void add_demod(int c, int d) {
    int l = ARG(AT(c, 0), d); if (ISVAR(l)) return; int f = T[l].f;
    if (f >= DEMODCAP) { int nc = DEMODCAP ? DEMODCAP : 64; while (nc <= f) nc *= 2; DEMOD = xrealloc(DEMOD, nc * sizeof(int *)); NDEMOD = xrealloc(NDEMOD, nc * sizeof(int)); CDEMOD = xrealloc(CDEMOD, nc * sizeof(int));
        for (int i = DEMODCAP; i < nc; i++) { DEMOD[i] = NULL; NDEMOD[i] = CDEMOD[i] = 0; } DEMODCAP = nc; }
    GROW(DEMOD[f], NDEMOD[f], CDEMOD[f]); DEMOD[f][NDEMOD[f]++] = c * 2 + d; dm_add(c * 2 + d); EPOCH++;
}
static int RWPATH[256], RWLEN;
/* find a rewritable subterm of t: returns the encoded demodulator, the result in *out, the path in RWPATH */
/* terms known to be in normal form under the current rules: stamped with the rule epoch, which moves on
   whenever a rule is added, so normalizing a big term costs about its size, not its size squared */
static int rewrite_at(int t, int depth, int *out) {
    if (ISVAR(t) || depth >= 255) return -1;
    if (IRRON && t < CIRR && IRR[t] == EPOCH) return -1;
    for (int i = 0; i < T[t].n; i++) { RWPATH[depth] = i; int r = rewrite_at(ARG(t, i), depth + 1, out); if (r >= 0) return r; }
    int f = T[t].f;
    if (f >= DEMODCAP) goto irreducible;
    if (NDEMOD[f] > 16) { int code, rr, ans = demod_lookup(t, &code, &rr);   /* many rules: those whose left side generalizes t, from the tree */
      if (ans == 1) { RWLEN = depth; *out = rr; return code; }
      if (ans == 0) goto irreducible; }
    for (int k = 0; k < NDEMOD[f]; k++) {
        int code = DEMOD[f][k], c = code / 2, d = code % 2; if (C[c].st != 2) continue;
        int e = AT(c, 0), l = ARG(e, d), r = ARG(e, 1 - d);
        int m = NTR; if (!match(l, t)) { undo_to(m); continue; }
        if (!all_bound(r)) { undo_to(m); continue; }   /* a variable only on the right: not a rewrite rule here */
        int rr = minst(r); undo_to(m);
        if (kbo(t, rr) != KGT) continue;   /* only rewrite to something smaller */
        RWLEN = depth; *out = rr; return code;
    }
irreducible:
    if (NOSTAMP || !IRRON) return -1;
    if (t >= CIRR) { long nc = CIRR ? CIRR : 1 << 16; while (nc <= t) nc *= 2; IRR = xrealloc(IRR, nc * sizeof(int)); memset(IRR + CIRR, 0, (nc - CIRR) * sizeof(int)); CIRR = nc; }
    IRR[t] = EPOCH;
    return -1;
}
/* unit clauses, for simplify-reflect: a literal that an active unit contradicts (an instance of the
   unit's complement) goes, by a resolution step with the unit */
typedef struct { int *v; int n, c; } ivec;
static ivec *UPR, *UEQ; static int UCAP; static ivec UEV;
static void iv_push(ivec *x, int k) { GROW(x->v, x->n, x->c); x->v[x->n++] = k; }
static void ucap(int f) { if (f < UCAP) return; int nc = UCAP ? UCAP : 64; while (nc <= f) nc *= 2; UPR = xrealloc(UPR, nc * sizeof(ivec)); UEQ = xrealloc(UEQ, nc * sizeof(ivec)); memset(UPR + UCAP, 0, (nc - UCAP) * sizeof(ivec)); memset(UEQ + UCAP, 0, (nc - UCAP) * sizeof(ivec)); UCAP = nc; }
static void udt_add(int u);
static void add_unit(int u) {
    int a = AT(u, 0); udt_add(u);
    if (!ISEQ(a)) { ucap(T[a].f); iv_push(&UPR[T[a].f], u * 2); return; }
    for (int d = 0; d < 2; d++) { int sd = ARG(a, d); if (ISVAR(sd)) { iv_push(&UEV, u * 2 + d); continue; } ucap(T[sd].f); iv_push(&UEQ[T[sd].f], u * 2 + d); }
}
static long REFLECTS;
static int reflect_try(int code, int sg, int at) {
    int u = code / 2, d = code % 2; if (C[u].st != 2 || SG(u, 0) == sg) return 0;
    int e = AT(u, 0), m = NTR, ok;
    if (!ISEQ(e)) { ok = match(e, at); undo_to(m); return ok; }
    ok = match(ARG(e, d), ARG(at, 0)) && match(ARG(e, 1 - d), ARG(at, 1)); undo_to(m);
    if (ok && d == 1) { int m2 = NTR; if (unify(e, 0, at, 1)) ok = 0; undo_to(m2); }   /* the checker tries the unflipped unifier first */
    return ok;
}
static int find_reflect_dt(int sg, int at, int *found);
static int find_reflect(int sg, int at) {
    int fu; if (find_reflect_dt(sg, at, &fu)) return fu;
    if (!ISEQ(at)) { int f = T[at].f; if (f >= UCAP) return -1; for (int k = 0; k < UPR[f].n; k++) if (reflect_try(UPR[f].v[k], sg, at)) return UPR[f].v[k] / 2; return -1; }
    int s0 = ARG(at, 0);
    if (!ISVAR(s0) && T[s0].f < UCAP) { ivec *x = &UEQ[T[s0].f]; for (int k = 0; k < x->n; k++) if (reflect_try(x->v[k], sg, at)) return x->v[k] / 2; }
    for (int k = 0; k < UEV.n; k++) if (reflect_try(UEV.v[k], sg, at)) return UEV.v[k] / 2;
    return -1;
}
/* ---------------- --ac: E's AC redundancy elimination. A symbol with both f(X,Y) = f(Y,X) and
   f(f(X,Y),Z) = f(X,f(Y,Z)) among the input units is AC; a derived clause with a positive literal s = t
   where s and t are equal modulo AC is dropped (it follows from the two axioms, which stay; dropping a
   clause never enters a proof, so the checker is unaffected). */
static long ACDEL, ACRES; static int ACON, *ACF, CACF, NACSYM; static int *ACM; static long CACM; static int ACAX[512], NACAX;   /* ACAX: the input clauses that make each AC symbol commutative and associative */
static int acn(int t);
static int ACBIG;   /* an AC chain too long to sort (shared terms can double its length at every level): left as it is */
static void acn_flat(int f, int t, int **v, int *n, int *c) {
    if (ACBIG) return;
    if (*n >= 4096) { ACBIG = 1; return; }
    if (!ISVAR(t) && T[t].f == f) { for (int i = 0; i < 2; i++) acn_flat(f, ARG(t, i), v, n, c); return; }
    if (*n >= *c) { *c = *c ? *c * 2 : 16; *v = xrealloc(*v, *c * sizeof(int)); } (*v)[(*n)++] = t;
}
static int icmp(const void *a, const void *b) { int x = *(const int *)a, y = *(const int *)b; return (x > y) - (x < y); }
static int acn(int t) {   /* AC normal form: AC chains flattened, sorted by term id, nested to the right */
    if (ISVAR(t) || T[t].n == 0) return t;
    if (t >= CACM) { long nc = CACM ? CACM : 1 << 16; while (nc <= t) nc *= 2; ACM = xrealloc(ACM, nc * sizeof(int)); for (long i = CACM; i < nc; i++) ACM[i] = -1; CACM = nc; }
    if (ACM[t] >= 0) return ACM[t];
    int f = T[t].f, n = T[t].n, a[64], r;
    if (n > 64) return t;
    for (int i = 0; i < n; i++) a[i] = acn(ARG(t, i));
    if (f < CACF && ACF[f] && n == 2) {
        int *v = NULL, nv = 0, cv = 0; ACBIG = 0; acn_flat(f, a[0], &v, &nv, &cv); acn_flat(f, a[1], &v, &nv, &cv);
        if (ACBIG) r = mk(f, n, a);   /* not normalized: AC deletion and AC resolution then just miss this term (they never wrongly fire) */
        else { qsort(v, nv, sizeof(int), icmp);
            r = v[nv - 1]; for (int i = nv - 2; i >= 0; i--) { int b[2] = { v[i], r }; r = mk(f, 2, b); } }
        free(v);
    } else r = mk(f, n, a);
    if (t < CACM) ACM[t] = r;
    if (r >= CACM) { long nc = CACM; while (nc <= r) nc *= 2; ACM = xrealloc(ACM, nc * sizeof(int)); for (long i = CACM; i < nc; i++) ACM[i] = -1; CACM = nc; }
    ACM[r] = r; return r;
}
static int is_comm(int l, int r, int *f) {
    if (ISVAR(l) || ISVAR(r) || T[l].n != 2 || T[l].f != T[r].f) return 0;
    int x = ARG(l, 0), y = ARG(l, 1);
    if (!ISVAR(x) || !ISVAR(y) || x == y || ARG(r, 0) != y || ARG(r, 1) != x) return 0;
    *f = T[l].f; return 1;
}
static int is_assoc(int l, int r, int *f) {   /* f(f(X,Y),Z) = f(X,f(Y,Z)) */
    if (ISVAR(l) || ISVAR(r) || T[l].n != 2 || T[l].f != T[r].f) return 0;
    int g = T[l].f, a = ARG(l, 0), z = ARG(l, 1), x = ARG(r, 0), b = ARG(r, 1);
    if (ISVAR(a) || T[a].f != g || ISVAR(b) || T[b].f != g || !ISVAR(z) || !ISVAR(x)) return 0;
    if (ARG(a, 0) != x || ARG(a, 1) != ARG(b, 0) || ARG(b, 1) != z || !ISVAR(ARG(b, 0)) || x == z || x == ARG(b, 0) || z == ARG(b, 0)) return 0;
    *f = g; return 1;
}
static void ac_detect(long nprob);
static int subsumes(int s, int d);
static int fsub_lookup(int d);
static int simplify_(int c); static int NOFSUB; static int CSR; static int csr(int c); static void e_ssort(int c);   /* set while a new clause is simplified under --eexact: E checks subsumption only when it picks a clause */
static int simplify(int c) {   /* the clause after simplification, or -1 when it goes; a simplified input clause is still one */
    char ini = C[c].init; int s = simplify_(c); if (s >= 0) C[s].init = ini; return s;
}
static int simplify_(int c) {
    for (int round = 0; round < 1000; round++) {
        int xn = C[c].n;
        for (int i = 0; i < xn; i++) {
            int at = AT(c, i);
            if (SG(c, i) && ISEQ(at) && ARG(at, 0) == ARG(at, 1)) return -1;   /* t = t */
            if (NACSYM && SG(c, i) && ISEQ(at) && C[c].rule != R_INPUT && acn(ARG(at, 0)) == acn(ARG(at, 1))) { ACDEL++; return -1; }   /* s = t modulo AC */
            for (int j = i + 1; j < xn; j++) if (AT(c, j) == at && SG(c, j) != SG(c, i)) return -1;   /* L and not L */
        }
        int k = -1; for (int i = 0; i < xn && k < 0; i++) if (!SG(c, i) && ISEQ(AT(c, i)) && ARG(AT(c, i), 0) == ARG(AT(c, i), 1)) k = i;
        if (k >= 0) {   /* t != t goes by equality resolution */
            NN = 0; for (int i = 0; i < xn; i++) if (i != k) push_lit(SG(c, i), inst(AT(c, i), 0));
            int nc = finish(R_EQRES, c, -1, k, 0, 0, 0, NULL, 0); if (nc < 0) return -1; GENERATED--; c = nc; continue;
        }
        k = -1; for (int i = 0; i < xn && k < 0 && NACSYM; i++) if (!SG(c, i) && ISEQ(AT(c, i)) && acn(ARG(AT(c, i), 0)) == acn(ARG(AT(c, i), 1))) k = i;
        if (k >= 0) {   /* s != t with s = t modulo AC goes (E's AC resolution), citing the AC axioms */
            NN = 0; for (int i = 0; i < xn; i++) if (i != k) push_lit(SG(c, i), inst(AT(c, i), 0));
            int nc = finish(R_ACRES, c, -1, k, 0, 0, 0, ACAX, NACAX); if (nc < 0) return -1; GENERATED--; ACRES++; c = nc; continue;
        }
        int done = 1;
        for (int i = 0; i < xn && done; i++) {
            int rr, code = rewrite_at(AT(c, i), 0, &rr);
            if (code < 0) continue;
            int u = code / 2, d = code % 2; if ((++REWRITES & 255) == 0) halt_check(); if (HALT) break;
            /* the rewritten clause in place: the rule's right side is already in the clause's own variables (it
               binds no new one), so only the path down to the rewritten subterm is built anew, and the other
               literals stay the shared terms they were */
            NN = 0;
            for (int j = 0; j < xn; j++) push_lit(SG(c, j), j == i ? replace_path(AT(c, j), RWPATH, RWLEN, rr) : AT(c, j));
            int nc = finish_keep(R_SUP, u, c, 0, i, d, 0, RWPATH, RWLEN, C[c].nv); if (nc < 0) return -1; GENERATED--; c = nc; done = 0;
        }
        if (!done) continue;
        for (int i = 0; i < xn && done; i++) {
            if (ISLAB(c, i)) continue;
            int u = find_reflect(SG(c, i), AT(c, i)); if (u < 0) continue;
            REFLECTS++; NN = 0;
            for (int j = 0; j < xn; j++) if (j != i) push_lit(SG(c, j), inst(AT(c, j), 0));
            int nc = finish(R_RES, u, c, 0, i, 0, 0, NULL, 0); if (nc < 0) return -1; GENERATED--; c = nc; done = 0;
        }
        if (!done) continue;
        break;
    }
    if (C[c].n == 0) return c;
    if (NOFSUB) {   /* E's rewriting still makes a literal P true by an active unit P' that matches it (P' -> $true) */
        for (int i = 0; i < C[c].n; i++) if (SG(c, i) && !ISEQ(AT(c, i)) && !ISLAB(c, i) && find_reflect(0, AT(c, i)) >= 0) { SUBSUMED++; return -1; }
    } else if (fsub_lookup(c)) { SUBSUMED++; return -1; }
    else if (CSR && C[c].n > 1) { c = csr(c); if (EEXACT) e_ssort(c); }
    return c;
}
/* s subsumes d: one matching sends every literal of s to a literal of d of the same sign. The literals of
   s are tried in SORD order (fewest partners in d first), and the search gives up when time runs out
   (a missed subsumption only keeps a clause; it never makes a proof wrong). */
static int SORD[64], SORDN; static long SUBSTEP;
static int lit_fits(int a, int b) {
    int m = NTR, ok = match(a, b); undo_to(m); if (ok) return 1;
    if (ISEQ(a)) { m = NTR; ok = match(ARG(a, 0), ARG(b, 1)) && match(ARG(a, 1), ARG(b, 0)); undo_to(m); }
    return ok;
}
static int sub_rec(int s, int k, int d) {
    if (k == C[s].n) return 1;
    if ((++SUBSTEP & 4095) == 0) halt_check(); if (HALT) return 0;
    int kk = SORDN ? SORD[k] : k;
    int sg = SG(s, kk), a = AT(s, kk);
    for (int j = 0; j < C[d].n; j++) {
        if (SG(d, j) != sg) continue; int b = AT(d, j); if (T[b].f != T[a].f || T[b].w < T[a].w) continue;
        int m = NTR; if (match(a, b) && sub_rec(s, k + 1, d)) { undo_to(m); return 1; } undo_to(m);
        if (ISEQ(a)) { m = NTR; if (match(ARG(a, 0), ARG(b, 1)) && match(ARG(a, 1), ARG(b, 0)) && sub_rec(s, k + 1, d)) { undo_to(m); return 1; } undo_to(m); }
    }
    return 0;
}
/* s and d are variants: a one-to-one literal map and a one-to-one variable renaming (the checker's
   test for a part and its name's definition; mutual subsumption is weaker) */
static int var_rec(int s, int k, int d, uint64_t used) {
    if (k == C[s].n) {
        int vals[MAXV], nv = 0;
        for (int v = 0; v < MAXV && v < 512; v++) { int u = BT[MB][v]; if (u < 0) continue; if (!ISVAR(u)) return 0; for (int q = 0; q < nv; q++) if (vals[q] == u) return 0; vals[nv++] = u; }
        return 1;
    }
    int sg = SG(s, k), a = AT(s, k);
    for (int j = 0; j < C[d].n; j++) {
        if ((used >> j) & 1 || SG(d, j) != sg) continue; int b = AT(d, j); if (T[b].f != T[a].f || T[b].w != T[a].w) continue;
        int m = NTR; if (match(a, b) && var_rec(s, k + 1, d, used | (1ULL << j))) { undo_to(m); return 1; } undo_to(m);
        if (ISEQ(a)) { m = NTR; if (match(ARG(a, 0), ARG(b, 1)) && match(ARG(a, 1), ARG(b, 0)) && var_rec(s, k + 1, d, used | (1ULL << j))) { undo_to(m); return 1; } undo_to(m); }
    }
    return 0;
}
static int variant(int s, int d) { return C[s].n == C[d].n && C[s].n <= 64 && C[s].w == C[d].w && var_rec(s, 0, d, 0); }
static int subsumes(int s, int d) {
    if (C[s].n > C[d].n || C[s].w > C[d].w || (C[s].mask & ~C[d].mask)) return 0;
    SORDN = 0;
    if (C[s].n >= 3 && C[s].n <= 64) {   /* every literal of s needs a partner on its own; then the scarcest go first */
        int cnt[64];
        for (int k = 0; k < C[s].n; k++) {
            int sg = SG(s, k), a = AT(s, k); cnt[k] = 0;
            for (int j = 0; j < C[d].n; j++) { int b = AT(d, j); if (SG(d, j) == sg && T[b].f == T[a].f && T[b].w >= T[a].w && lit_fits(a, b)) cnt[k]++; }
            if (!cnt[k]) return 0;
            int q = k; while (q > 0 && cnt[SORD[q - 1]] > cnt[k]) { SORD[q] = SORD[q - 1]; q--; } SORD[q] = k;
        }
        SORDN = C[s].n;
    }
    int r = sub_rec(s, 0, d); SORDN = 0; return r;
}
/* forward subsumption index: a discrimination tree. Each active clause is filed under one literal (its most
   specific one), as the sign, the predicate and the arguments in preorder, every variable written as one
   wildcard. A new clause d asks, for each of its literals, for the filed literals that generalize it
   (a wildcard skips a whole subterm of d's literal); only those clauses are tried by matching, and every
   clause that could subsume d is among them. An equation of d is asked both ways round. */
#define DT_STAR (-1000000)
typedef struct { int *sym, *kid; int n, c; int *cl, ncl, ccl; } dtnode;
static dtnode *DT; static int NDT, CDT;
static int dt_new(void) { GROW(DT, NDT, CDT); memset(&DT[NDT], 0, sizeof(dtnode)); return NDT++; }
static int dt_child(int nd, int sy, int make) {
    for (int i = 0; i < DT[nd].n; i++) if (DT[nd].sym[i] == sy) return DT[nd].kid[i];
    if (!make) return -1;
    int k = dt_new();
    if (DT[nd].n == DT[nd].c) { DT[nd].c = DT[nd].c ? DT[nd].c * 2 : 2; DT[nd].sym = xrealloc(DT[nd].sym, DT[nd].c * sizeof(int)); DT[nd].kid = xrealloc(DT[nd].kid, DT[nd].c * sizeof(int)); }
    DT[nd].sym[DT[nd].n] = sy; DT[nd].kid[DT[nd].n] = k; DT[nd].n++; return k;
}
#define QMAX 8192
static int QS[QMAX], QE[QMAX], QN, QOVER;   /* the query literal in preorder: symbol, and the index after its subterm */
/* the tree is a perfect one: the k-th distinct variable of a filed term is written DT_STAR - k, and on retrieval
   each such variable stands for one subterm of the query (terms are shared, so equal subterms are one id) */
static int QT[QMAX];   /* the query subterm at each position */
static int DSL[MAXV]; static int DVMAP[MAXV], DVSTAMP[MAXV], DVST, DVN;
static void dv_reset(void) { DVST++; DVN = 0; }
static void q_flat(int t) {
    if (QN >= QMAX) { QOVER = 1; return; }
    int me = QN++; QT[me] = t; QS[me] = ISVAR(t) ? DT_STAR - 1 - VNO(t) : T[t].f;   /* a variable of d is a constant here */
    if (!ISVAR(t)) for (int i = 0; i < T[t].n && !QOVER; i++) q_flat(ARG(t, i));
    QE[me] = QN;
}
static int dt_insert_path(int nd, int t) {
    if (ISVAR(t)) { int v = VNO(t) % MAXV; if (DVSTAMP[v] != DVST) { DVSTAMP[v] = DVST; DVMAP[v] = DVN++; } return dt_child(nd, DT_STAR - DVMAP[v], 1); }
    nd = dt_child(nd, T[t].f, 1);
    for (int i = 0; i < T[t].n; i++) nd = dt_insert_path(nd, ARG(t, i));
    return nd;
}
static int DTROOT = -1;
static int *DTBIG; static long NDTBIG, CDTBIG;   /* clauses whose filed literal is too long for the tree: always tried */
static int lit_spec(int t) { return T[t].w; }   /* the heaviest literal is filed: fewest clauses share its path */
static void fsub_add(int c) {
    if (C[c].n == 0) return;
    if (DTROOT < 0) DTROOT = dt_new();
    int bi = 0; for (int i = 1; i < C[c].n; i++) if (lit_spec(AT(c, i)) > lit_spec(AT(c, bi))) bi = i;
    int at = AT(c, bi);
    if (T[at].w > QMAX / 2) { GROW(DTBIG, NDTBIG, CDTBIG); DTBIG[NDTBIG++] = c; return; }
    int nd = dt_child(DTROOT, SG(c, bi) ? -2 : -3, 1);
    dv_reset(); nd = dt_insert_path(nd, at);
    dtnode *x = &DT[nd]; if (x->ncl == x->ccl) { x->ccl = x->ccl ? x->ccl * 2 : 4; x->cl = xrealloc(x->cl, x->ccl * sizeof(int)); }
    x->cl[x->ncl++] = c;
}
static long FSUB_PROBES;
static int FS_D, FS_HIT, FS_WHO;   /* FS_WHO: the clause that subsumed, on a hit */
static void dt_try_leaf(int nd) {
    dtnode *x = &DT[nd]; int w = 0;
    for (int q = 0; q < x->ncl && !FS_HIT; q++) {
        int a = x->cl[q]; if (C[a].st != 2) continue; x->cl[w++] = a;   /* drop clauses no longer active */
        FSUB_PROBES++; if (subsumes(a, FS_D)) { FS_HIT = 1; FS_WHO = a; for (int r = q + 1; r < x->ncl; r++) x->cl[w++] = x->cl[r]; }
    }
    x->ncl = w;
}
static void (*DT_LEAF)(int) = dt_try_leaf;
static void dt_gen(int nd, int qi) {   /* filed literals that generalize the query from position qi on */
    if (FS_HIT) return;
    if (qi == QN) { if (DT[nd].ncl) DT_LEAF(nd); return; }
    for (int i = 0; i < DT[nd].n && !FS_HIT; i++) {
        int sy = DT[nd].sym[i], kid = DT[nd].kid[i];
        if (sy <= DT_STAR) {   /* a variable of the filed term: the same subterm wherever it occurs */
            int k = DT_STAR - sy;
            if (DSL[k] < 0) { DSL[k] = QT[qi]; dt_gen(kid, QE[qi]); DSL[k] = -1; }
            else if (DSL[k] == QT[qi]) dt_gen(kid, QE[qi]);
        } else if (sy == QS[qi] && QS[qi] >= 0) dt_gen(kid, qi + 1);
    }
}
/* the same retrieval walking the query term itself (no flattening): GS holds the subterms still to match */
static int GS[QMAX], GSN, GOVER;
static int (*GLEAF)(int);
static int dt_gen_t(int nd) {
    if (GSN == 0) return DT[nd].ncl ? GLEAF(nd) : 0;
    int t = GS[--GSN], r = 0;
    for (int i = 0; i < DT[nd].n && !r; i++) {
        int sy = DT[nd].sym[i]; if (sy > DT_STAR) continue; int k = DT_STAR - sy, kid = DT[nd].kid[i];
        if (DSL[k] < 0) { DSL[k] = t; r = dt_gen_t(kid); DSL[k] = -1; } else if (DSL[k] == t) r = dt_gen_t(kid);
    }
    if (!r && !ISVAR(t)) {
        int k = dt_child(nd, T[t].f, 0);
        if (k >= 0) {
            int base = GSN;
            if (base + T[t].n > QMAX) GOVER = 1;
            else { for (int i = T[t].n - 1; i >= 0; i--) GS[GSN++] = ARG(t, i); r = dt_gen_t(k); GSN = base; }
        }
    }
    GS[GSN++] = t; return r;
}
/* unit equations as rewrite rules, filed by the side that rewrites (code = clause * 2 + side) */
static int DMROOT = -1;
static int *DMBIG; static long NDMBIG, CDMBIG;   /* rules whose left side is too long for the tree: always tried */
static void dm_add(int code) {
    if (DMROOT < 0) DMROOT = dt_new();
    if (T[ARG(AT(code / 2, 0), code % 2)].w > QMAX / 2) { GROW(DMBIG, NDMBIG, CDMBIG); DMBIG[NDMBIG++] = code; return; }
    dv_reset(); int nd = dt_insert_path(DMROOT, ARG(AT(code / 2, 0), code % 2));
    dtnode *x = &DT[nd]; if (x->ncl == x->ccl) { x->ccl = x->ccl ? x->ccl * 2 : 4; x->cl = xrealloc(x->cl, x->ccl * sizeof(int)); }
    x->cl[x->ncl++] = code;
}
static int RW_T, RW_CODE, RW_RR;
static int rw_leaf(int nd) {
    dtnode *x = &DT[nd]; int w = 0, hit = 0;
    for (int q = 0; q < x->ncl; q++) {
        int code = x->cl[q], c = code / 2, d = code % 2; if (C[c].st != 2 && C[c].st != 4) continue;
        x->cl[w++] = code;   /* kept while it may come back (st 4 is a clause briefly retired) */
        if (hit || C[c].st != 2) continue;
        int e = AT(c, 0), l = ARG(e, d), r = ARG(e, 1 - d);
        int m = NTR; if (!match(l, RW_T)) { undo_to(m); continue; }
        if (!all_bound(r)) { undo_to(m); continue; }
        int rr = minst(r); undo_to(m);
        if (kbo(RW_T, rr) != KGT) continue;
        hit = 1; RW_CODE = code; RW_RR = rr;
    }
    x->ncl = w; return hit;
}
static int demod_lookup(int t, int *code, int *rr) {   /* 1: found; 0: none; -1: too deep to walk, use the lists */
    if (DMROOT < 0) return 0;
    GSN = 0; GOVER = 0; GS[GSN++] = t; RW_T = t; GLEAF = rw_leaf;
    int r = dt_gen_t(DMROOT); GSN = 0;
    if (r) { *code = RW_CODE; *rr = RW_RR; return 1; }
    if (GOVER) return -1;
    for (long q = 0; q < NDMBIG; q++) {   /* the long rules, by matching */
        int cd = DMBIG[q], c = cd / 2, d = cd % 2; if (C[c].st != 2) continue;
        int e = AT(c, 0), l = ARG(e, d), r2 = ARG(e, 1 - d);
        int m = NTR; if (!match(l, t)) { undo_to(m); continue; }
        if (!all_bound(r2)) { undo_to(m); continue; }
        int x = minst(r2); undo_to(m);
        if (kbo(t, x) != KGT) continue;
        *code = cd; *rr = x; return 1;
    }
    return 0;
}
/* unit clauses for simplify-reflect, in a tree of their own: a literal asks for the units of the other
   sign that generalize it; an equation unit is filed both ways round (its code says which) */
static int UDTROOT = -1;
static int *UDTBIG; static long NUDTBIG, CUDTBIG;   /* units too long for the tree (codes): always tried */
static void udt_add(int u) {
    if (UDTROOT < 0) UDTROOT = dt_new();
    int a = AT(u, 0), root = dt_child(UDTROOT, SG(u, 0) ? -2 : -3, 1);
    if (T[a].w > QMAX / 2) { for (int d = 0; d < (ISEQ(a) ? 2 : 1); d++) { GROW(UDTBIG, NUDTBIG, CUDTBIG); UDTBIG[NUDTBIG++] = u * 2 + d; } return; }
    for (int d = 0; d < (ISEQ(a) ? 2 : 1); d++) {
        int nd; dv_reset();
        if (!ISEQ(a)) nd = dt_insert_path(root, a);
        else { nd = dt_child(root, EQ, 1); nd = dt_insert_path(nd, ARG(a, d)); nd = dt_insert_path(nd, ARG(a, 1 - d)); }
        dtnode *x = &DT[nd]; if (x->ncl == x->ccl) { x->ccl = x->ccl ? x->ccl * 2 : 4; x->cl = xrealloc(x->cl, x->ccl * sizeof(int)); }
        x->cl[x->ncl++] = u * 2 + d;
    }
}
static int UR_SG, UR_AT, UR_FOUND;
static int reflect_try(int code, int sg, int at);
static void ur_leaf(int nd) {
    dtnode *x = &DT[nd]; int w = 0;
    for (int q = 0; q < x->ncl && !FS_HIT; q++) {
        int code = x->cl[q]; if (C[code / 2].st != 2) continue; x->cl[w++] = code;
        if (reflect_try(code, UR_SG, UR_AT)) { FS_HIT = 1; UR_FOUND = code / 2; for (int r = q + 1; r < x->ncl; r++) x->cl[w++] = x->cl[r]; }
    }
    x->ncl = w;
}
static int find_reflect_dt(int sg, int at, int *found) {   /* 1: answered (unit in *found, or -1); 0: too long, use the lists */
    *found = -1; if (UDTROOT < 0) return 1;
    if (T[at].w >= QMAX) return 0;
    int root = dt_child(UDTROOT, sg ? -3 : -2, 0); if (root < 0) return 1;
    QN = 0; QOVER = 0; q_flat(at); if (QOVER) return 0;
    UR_SG = sg; UR_AT = at; UR_FOUND = -1; FS_HIT = 0; DT_LEAF = ur_leaf;
    dt_gen(root, 0);
    DT_LEAF = dt_try_leaf; FS_HIT = 0; *found = UR_FOUND;
    for (long q = 0; q < NUDTBIG && *found < 0; q++) { int cd = UDTBIG[q]; if (C[cd / 2].st == 2 && SG(cd / 2, 0) != sg && reflect_try(cd, sg, at)) *found = cd / 2; }
    return 1;
}
static int fsub_lookup(int d) {
    for (long i = 0; i < NDTBIG; i++) { int a = DTBIG[i]; if (C[a].st == 2 && subsumes(a, d)) { FS_WHO = a; return 1; } }
    if (DTROOT < 0) return 0;
    FS_D = d; FS_HIT = 0;
    for (int i = 0; i < C[d].n && !FS_HIT; i++) {
        int at = AT(d, i), root = dt_child(DTROOT, SG(d, i) ? -2 : -3, 0); if (root < 0) continue;
        for (int o = 0; o < (ISEQ(at) ? 2 : 1) && !FS_HIT; o++) {
            QN = 0; QOVER = T[at].w >= QMAX;   /* the tree size is known: no flattening of a literal too long to walk */
            if (QOVER) {}
            else if (o == 0) q_flat(at);
            else { QS[QN] = T[at].f; QT[QN] = at; int me = QN++; q_flat(ARG(at, 1)); q_flat(ARG(at, 0)); QE[me] = QN; }
            if (QOVER) {   /* too long to walk: try every active clause */
                for (long k = 0; k < NACT && !FS_HIT; k++) { int a = ACT[k]; if (C[a].st == 2 && subsumes(a, d)) { FS_HIT = 1; FS_WHO = a; } }
                break;
            }
            dt_gen(root, 0);
        }
    }
    return FS_HIT;
}

/* --csr: E's contextual simplify-reflect (ClauseContextualSimplifyReflect, on the clause it picks): literal L of c
   goes when an active clause D subsumes c with L negated. The step is a resolution of c's L with the literal k of D
   that matches its negation; it is taken only when the resolvent is c without L (D's other literals all fall onto
   literals of c and the unifier only renames c's variables), so the checker's own resolution gives that clause.
   The literals are tried from the last to the first, as E pops them. */
static long CSRN;
static int VMARK[MAXV], VMSTAMP, *TVIS; static long NTVIS;
static int nvars_in(int t, int n) {   /* distinct variables, each shared subterm visited once per stamp */
    if (ISVAR(t)) { int v = VNO(t); if (v < MAXV && VMARK[v] != VMSTAMP) { VMARK[v] = VMSTAMP; n++; } return n; }
    if (T[t].gr) return n;
    if (t >= NTVIS) { long m = NT + 1024; TVIS = xrealloc(TVIS, m * sizeof(int)); for (long k = NTVIS; k < m; k++) TVIS[k] = 0; NTVIS = m; }
    if (TVIS[t] == VMSTAMP) return n; TVIS[t] = VMSTAMP;
    for (int i = 0; i < T[t].n; i++) n = nvars_in(ARG(t, i), n); return n;
}
static int csr_one(int c, int i) {
    if (ISLAB(c, i)) return -1;
    int sg0 = SG(c, i); LS[C[c].l0 + i] = (char)!sg0;
    int hit = fsub_lookup(c) ? FS_WHO : -1;
    LS[C[c].l0 + i] = (char)sg0;
    if (hit < 0 || hit == c || C[hit].st != 2) return -1;
    int D = hit, n = C[c].n, a = AT(c, i);
    VMSTAMP++; int vc = 0; for (int j = 0; j < n; j++) if (j != i) vc = nvars_in(AT(c, j), vc);
    for (int k = 0; k < C[D].n; k++) {
        if (SG(D, k) == sg0 || ISLAB(D, k)) continue;
        int b = AT(D, k); if (T[b].f != T[a].f) continue;
        int m = NTR, ok = unify(a, 0, b, 1);   /* the checker's order: the literal of D as it stands, then flipped */
        if (!ok && ISEQ(a)) { undo_to(m); ok = unify(ARG(a, 0), 0, ARG(b, 1), 1) && unify(ARG(a, 1), 0, ARG(b, 0), 1); }
        if (ok) {
            NN = 0; int good = 1, wsame = 1;
            for (int j = 0; j < n; j++) if (j != i) { int t = inst(AT(c, j), 0); if (T[t].w != T[AT(c, j)].w) wsame = 0; push_lit(SG(c, j), t); }
            if (!wsame || RMN != vc) good = 0;   /* a variable of c bound to a term, or two of them made one */
            int base = NN;
            for (int j = 0; j < C[D].n && good; j++) if (j != k) {
                int t = inst(AT(D, j), 1), f = 0;
                for (int q = 0; q < base && !f; q++) if (NSG[q] == SG(D, j) && NAT[q] == t) f = 1;
                if (!f) good = 0; else push_lit(SG(D, j), t);
            }
            if (good) { int nc = finish(R_RES, c, D, i, k, 0, 0, NULL, 0); undo_to(m); if (nc < 0) return -1; GENERATED--; return nc; }
            inst_reset();
        }
        undo_to(m);
    }
    return -1;
}
/* E's ClauseSubsumeOrderSortLits, which it applies to a picked clause after contextual simplify-reflect and before
   it selects: positive literals first, then equations before predicates, predicates by descending symbol number,
   then descending standard weight (a symbol 2, a variable 1, $true for a predicate's right side), ties in the order
   the clause had. Done in place, before the clause is ever a parent; sorting a sorted clause changes nothing. */
static long stdw(int t);   /* E's standard weight, memoized per shared term (below) */
static void e_ssort(int c) {
    int n = C[c].n; if (n < 2 || n > 4096) return;
    static long key[4096][4]; static int ix[4096];
    for (int i = 0; i < n; i++) {
        int at = AT(c, i), eq = ISEQ(at);
        key[i][0] = SG(c, i) ? 0 : 1; key[i][1] = eq ? 0 : 1; key[i][2] = eq ? 0 : -(long)T[at].f;
        key[i][3] = -(eq ? stdw(ARG(at, 0)) + stdw(ARG(at, 1)) : stdw(at) + 2); ix[i] = i;
    }
    for (int i = 1; i < n; i++) { int x = ix[i], j = i; while (j > 0) { int y = ix[j - 1], k = 0; while (k < 4 && key[y][k] == key[x][k]) k++; if (k == 4 || key[y][k] < key[x][k]) break; ix[j] = y; j--; } ix[j] = x; }
    char sg[4096], le[4096]; int at[4096];
    for (int i = 0; i < n; i++) { sg[i] = SG(c, ix[i]); at[i] = AT(c, ix[i]); le[i] = EL(c, ix[i]); }
    for (int i = 0; i < n; i++) { LS[C[c].l0 + i] = sg[i]; LA[C[c].l0 + i] = at[i]; LE[C[c].l0 + i] = le[i]; }
}
static int csr(int c) {
    for (int i = C[c].n - 1; i >= 0 && C[c].n > 1 && !HALT; i--) { int nc = csr_one(c, i); if (nc >= 0) { CSRN++; c = nc; } }
    return c;
}

/* ---------------- passive queues */
static int *HW, *HA; static long NHW, NHA, CHW, CHA;
static int lessw(int a, int b) { return C[a].ew < C[b].ew || (C[a].ew == C[b].ew && C[a].age < C[b].age); }
static int lessg(int a, int b) { if (C[a].goal != C[b].goal) return C[a].goal > C[b].goal; return lessw(a, b); }
static int *HG; static long NHG, CHG;
static int lessa(int a, int b) { return C[a].age < C[b].age; }
static void hpush(int **h, long *n, long *c, int x, int (*lt)(int, int)) {
    GROW(*h, *n, *c); long i = (*n)++; (*h)[i] = x;
    while (i > 0) { long p = (i - 1) / 2; if (!lt((*h)[i], (*h)[p])) break; int t = (*h)[i]; (*h)[i] = (*h)[p]; (*h)[p] = t; i = p; }
}
static int hpop(int *h, long *n, int (*lt)(int, int));
/* Clause choice in the style of E's heuristic definitions, "(N.Name(prio,args...),...)": each part is a queue
   ordered by a priority (higher first), then a weight (lower first), then age, and the parts are picked in turn,
   N times each. Weights: a symbol counts fw (a constant cw, a predicate pw, symbols of the conjecture times cm,
   or cfw / cpw when given), a variable vw; the larger side of an equation (both sides when unordered; the atom
   of a predicate literal) times mt, a maximal literal times ml, an unordered equation times um, a positive
   literal times pm, and a negative literal uses nfw / nvw when given. Names other than those known below
   weigh like Refinedweight with E's usual values. FIFOWeight is the age queue. */
#define EQMAX 16
typedef struct { int fifo, prio, ratio; double fw, cw, pw, vw, nfw, nvw, cm, cfw, cpw, mt, ml, um, pm;
    int kind, swk; double fd1, fd2, vd1, vd2, stag, tw, eqw, av[16]; int ptroot; double *sw; int nsw; } equeue;   /* --eexact: kind 1 Diversityweight, 2 StaggeredWeight; swk 1 conjecture symbols, 2 relevance levels (per-symbol weights in sw); tw: E's weight of $true in a predicate literal */
static long NPROB0; static int *INPUTS;
static equeue EQS[EQMAX]; static int NEQ;
static float *EKEY; static int *EPRI; static long CEKEY;
static int *EH[EQMAX]; static long NEH[EQMAX], CEH[EQMAX];
static int prio_code(const char *s) {
    static const char *nm[] = {"ConstPrio", "SimulateSOS", "DeferSOS", "PreferGoals", "PreferNonGoals", "PreferHorn", "PreferNonHorn",
        "PreferUnits", "PreferNonUnits", "PreferPositive", "PreferNegative", "ByNegLitDist", "ByLiteralNumber", "PreferGround", "PreferNonGround", 0};
    for (int i = 0; nm[i]; i++) if (!strcmp(s, nm[i])) return i; return 0;
}
static int clause_prio(int c, int code) {
    int n = C[c].n, pos = 0, neg = 0; for (int i = 0; i < n; i++) { if (ISLAB(c, i)) continue; if (SG(c, i)) pos++; else neg++; }
    int gr = 1; for (int i = 0; i < n && gr; i++) gr = T[AT(c, i)].gr;
    int sos = C[c].sos || (EEXACT && C[c].init);   /* E's SimulateSOS and DeferSOS: the set of support, and with --eexact
                                                      also every input clause (E's CPInitial), as E's own priority functions read it */
    switch (code) {
    case 1: return sos; case 2: return !sos; case 3: return pos == 0; case 4: return pos > 0;
    case 5: return pos <= 1; case 6: return pos > 1; case 7: return pos + neg == 1; case 8: return pos + neg != 1;
    case 9: return neg == 0; case 10: return pos == 0; case 11: return -neg; case 12: return -(pos + neg);
    case 13: return gr; case 14: return !gr; default: return 0;
    }
}
static double *EMEMO[EQMAX][2]; static long CEMEMO[EQMAX][2];   /* weight of each shared subterm per queue and polarity: a term's weight never changes */
static double eq_term(const equeue *q, int t, int top, int neg) {
    if (ISVAR(t)) return neg && q->nvw >= 0 ? q->nvw : q->vw;
    int k = (int)(q - EQS);
    if (!top && t < CEMEMO[k][neg] && EMEMO[k][neg][t] >= 0) return EMEMO[k][neg][t];
    int f = T[t].f; double w;
    if (q->sw) w = f < q->nsw ? q->sw[f] : q->fw;
    else if (top) w = SY[f].conj && q->cpw >= 0 ? q->cpw : q->pw;
    else { double b = neg && q->nfw >= 0 ? q->nfw : (SY[f].arity == 0 ? q->cw : q->fw); w = SY[f].conj && q->cfw >= 0 ? q->cfw : b; }
    if (!q->sw && SY[f].conj && q->cfw < 0) w *= q->cm;
    for (int i = 0; i < T[t].n; i++) w += eq_term(q, ARG(t, i), 0, neg);
    if (!top && w >= 0) {
        if (t >= CEMEMO[k][neg]) { long nc = CEMEMO[k][neg] ? CEMEMO[k][neg] : 1 << 16; while (nc <= t) nc *= 2; EMEMO[k][neg] = xrealloc(EMEMO[k][neg], nc * sizeof(double)); for (long i = CEMEMO[k][neg]; i < nc; i++) EMEMO[k][neg][i] = -1; CEMEMO[k][neg] = nc; }
        EMEMO[k][neg][t] = w;
    }
    return w;
}
static double eq_weight(const equeue *q, int c, const char *mx) {
    double tot = 0;
    for (int i = 0; i < C[c].n && i < 4096; i++) {
        int a = AT(c, i), sg = SG(c, i); double w;
        if (ISEQ(a)) {
            double l = eq_term(q, ARG(a, 0), 0, !sg), r = eq_term(q, ARG(a, 1), 0, !sg); int k = kbo(ARG(a, 0), ARG(a, 1));
            w = (k == KGT ? q->mt * l + r : k == KLT ? l + q->mt * r : q->mt * (l + r) * q->um) + q->eqw;
        } else w = q->mt * eq_term(q, a, 1, !sg) + q->tw;
        if (mx[i]) w *= q->ml; if (sg) w *= q->pm; tot += w;
    }
    return tot;
}
/* E's exact weights (--eexact), from E 3.5's che_diversityweight.c, che_varweights.c, che_funweights.c and
   ccl_relevance.c. */
static char *ISPRED; static int NISPRED;
static void ispred_init(void) {
    if (ISPRED) return; NISPRED = NSY; ISPRED = xmalloc(NSY + 1); memset(ISPRED, 0, NSY + 1);
    for (long i = 0; i < NPROB0; i++) { int c = INPUTS[i]; for (int k = 0; k < C[c].n; k++) { int a = AT(c, k); if (!ISEQ(a) && T[a].f >= 0 && T[a].f < NSY) ISPRED[T[a].f] = 1; } }
}
static int is_pred(int f) { return f < NISPRED && ISPRED[f]; }
static unsigned *DSTAMP; static long CDSTAMP; static unsigned DST;
static void dmark(int t, char *fs, int *nf, char *vs, int *nv) {   /* distinct symbols and variables below t, each shared term once */
    if (t >= CDSTAMP) { long nc = CDSTAMP ? CDSTAMP : 1 << 16; while (nc <= t) nc *= 2; DSTAMP = xrealloc(DSTAMP, nc * sizeof(unsigned)); memset(DSTAMP + CDSTAMP, 0, (nc - CDSTAMP) * sizeof(unsigned)); CDSTAMP = nc; }
    if (DSTAMP[t] == DST) return; DSTAMP[t] = DST;
    if (ISVAR(t)) { int v = VNO(t); if (v < MAXV && !vs[v]) { vs[v] = 1; (*nv)++; } return; }
    int f = T[t].f; if (f >= 0 && f < NSY && f != EQ && !fs[f]) { fs[f] = 1; (*nf)++; }
    for (int i = 0; i < T[t].n; i++) dmark(ARG(t, i), fs, nf, vs, nv);
}
static long *SWM; static long CSWM;
static long stdw(int t) {   /* E's standard weight: 2 per symbol, 1 per variable (memoized per shared term) */
    if (ISVAR(t)) return 1;
    if (t >= CSWM) { long nc = CSWM ? CSWM : 1 << 16; while (nc <= t) nc *= 2; SWM = xrealloc(SWM, nc * sizeof(long)); for (long i = CSWM; i < nc; i++) SWM[i] = -1; CSWM = nc; }
    if (SWM[t] >= 0) return SWM[t];
    long w = 2; for (int i = 0; i < T[t].n; i++) { w += stdw(ARG(t, i)); if (w > (1L << 40)) w = 1L << 40; }
    if (t < CSWM) SWM[t] = w; return w;
}
static long clause_stdw(int c) { long w = 0; for (int i = 0; i < C[c].n; i++) { int a = AT(c, i); if (ISEQ(a)) w += stdw(ARG(a, 0)) + stdw(ARG(a, 1)); else w += stdw(a) + 2; } return w; }
static void sw_init(equeue *q) {   /* per-symbol weights: E's init_conj_vector (swk 1) or init_relevance_vector2 (swk 2) */
    ispred_init(); q->nsw = NSY; q->sw = xmalloc((NSY + 1) * sizeof(double));
    double *a = q->av;
    if (q->swk == 1) {   /* fw, cw, pw, conj fw, conj cw, conj pw */
        int truec = 0; for (long i = 0; i < NPROB0; i++) { int c = INPUTS[i]; if (!C[c].goal) continue; for (int k = 0; k < C[c].n; k++) if (!ISEQ(AT(c, k))) truec = 1; }
        for (int f = 0; f < NSY; f++) { int cj = SY[f].conj; q->sw[f] = is_pred(f) ? (cj ? a[5] : a[2]) : SY[f].arity ? (cj ? a[3] : a[0]) : (cj ? a[4] : a[1]); }
        q->tw = truec ? a[5] : a[2];
    } else {   /* relevance levels: c0, lin, sq, penalty, fw, cw, pw */
        int *lev = xmalloc((NSY + 1) * sizeof(int)); memset(lev, 0, (NSY + 1) * sizeof(int));
        char *in = xmalloc(NPROB0 + 1); memset(in, 0, NPROB0 + 1);
        int level = 1; char *fresh = xmalloc(NSY + 1); memset(fresh, 0, NSY + 1);
        for (long i = 0; i < NPROB0; i++) if (C[INPUTS[i]].goal) in[i] = 1;   /* the first core: the negated conjecture */
        for (;;) {
            int any = 0; memset(fresh, 0, NSY + 1);
            for (long i = 0; i < NPROB0; i++) {
                if (in[i] != 1) continue; in[i] = 2; any = 1;
                int c = INPUTS[i];
                for (int k = 0; k < C[c].n; k++) {
                    int st[512], ns = 0; st[ns++] = AT(c, k);
                    while (ns) { int t = st[--ns]; if (ISVAR(t)) continue; int f = T[t].f; if (f >= 0 && f < NSY && f != EQ && !lev[f]) { lev[f] = level; fresh[f] = 1; } for (int j = 0; j < T[t].n && ns < 512; j++) st[ns++] = ARG(t, j); }
                }
            }
            if (!any) break;
            for (long i = 0; i < NPROB0; i++) {   /* the next core: clauses with a symbol just reached */
                if (in[i]) continue; int c = INPUTS[i], hit = 0;
                for (int k = 0; k < C[c].n && !hit; k++) { int st[512], ns = 0; st[ns++] = AT(c, k); while (ns && !hit) { int t = st[--ns]; if (ISVAR(t)) continue; int f = T[t].f; if (f >= 0 && f < NSY && fresh[f]) hit = 1; for (int j = 0; j < T[t].n && ns < 512; j++) st[ns++] = ARG(t, j); } }
                if (hit) in[i] = 1;
            }
            level++;
        }
        int maxl = level;
        for (int f = 0; f < NSY; f++) {
            double e = lev[f] ? lev[f] : a[3] + maxl, base = is_pred(f) ? a[6] : SY[f].arity ? a[4] : a[5];
            q->sw[f] = base * (a[0] + a[1] * e + a[2] * e * e);
        }
        q->tw = a[6] * (a[0] + a[1] + a[2]);   /* $true is special: level 1 */
        free(lev); free(in); free(fresh);
    }
}
/* E's ConjectureTermPrefixWeight (che_prefixweight.c, after Jakubuv and Urban, CICM 2016): the terms of the negated
   conjecture, or their subterms and generalizations, go into a trie of preorder symbol strings with variables
   numbered by first occurrence; a clause term weighs match * (its longest prefix found in the trie) + miss * (the rest). */
typedef struct { int tok, child; } ptedge;
typedef struct { ptedge *e; int n, cap; } ptnode;
static ptnode *PTN; static int NPTN, CPTN;
static int pt_new(void) { if (NPTN == CPTN) { CPTN = CPTN ? 2 * CPTN : 256; PTN = xrealloc(PTN, CPTN * sizeof(ptnode)); } PTN[NPTN] = (ptnode){0, 0, 0}; return NPTN++; }
static int pt_child(int nd, int tok, int make) {
    for (int i = 0; i < PTN[nd].n; i++) if (PTN[nd].e[i].tok == tok) return PTN[nd].e[i].child;
    if (!make) return -1;
    int ch = pt_new();
    if (PTN[nd].n == PTN[nd].cap) { PTN[nd].cap = PTN[nd].cap ? 2 * PTN[nd].cap : 4; PTN[nd].e = xrealloc(PTN[nd].e, PTN[nd].cap * sizeof(ptedge)); }
    PTN[nd].e[PTN[nd].n++] = (ptedge){tok, ch}; return ch;
}
/* token strings: symbol f is f + 2, $true is 1, the k-th variable (after renaming) is -(k + 1) */
typedef struct { int *v; int n, cap; } ivec2;
static void pv_push(ivec2 *a, int x) { if (a->n == a->cap) { a->cap = a->cap ? 2 * a->cap : 16; a->v = xrealloc(a->v, a->cap * sizeof(int)); } a->v[a->n++] = x; }
static void pt_norm(int *v, int n) {   /* alpha-normalize variable tokens by first occurrence */
    int map[512], from[512], nm = 0;
    for (int i = 0; i < n; i++) if (v[i] < 0) { int j = 0; while (j < nm && from[j] != v[i]) j++; if (j == nm && nm < 512) { from[nm] = v[i]; map[nm] = -(nm + 1); nm++; } if (j < nm) v[i] = map[j]; }
}
static void pt_insert(int root, int *v, int n) { pt_norm(v, n); int nd = root; for (int i = 0; i < n; i++) nd = pt_child(nd, v[i], 1); }
static void pt_flat(int t, ivec2 *out) {   /* preorder tokens of a clause term (variables by their number, renamed later) */
    if (ISVAR(t)) { pv_push(out, -(VNO(t) + 1)); return; }
    pv_push(out, T[t].f + 2); for (int i = 0; i < T[t].n; i++) pt_flat(ARG(t, i), out);
}
/* generalizations (E's compute_subterms_generalizations): each occurrence of a subterm may become a fresh variable,
   and a repeated (shared) subterm also any variable an earlier occurrence became; constants stay; compound terms take
   every combination of their arguments' generalizations, at most 1001 per term */
typedef struct { ivec2 *g; int n, cap; } gvec;
static void gv_push(gvec *a, ivec2 x) { if (a->n == a->cap) { a->cap = a->cap ? 2 * a->cap : 8; a->g = xrealloc(a->g, a->cap * sizeof(ivec2)); } a->g[a->n++] = x; }
#define PTCAP 200000   /* generalizations kept for one goal side at most */
static int GFRESH; static int *GTVN, GTVCAP;   /* per term id: fresh variables its occurrences became so far */
static int **GTVL;
static gvec pt_gens(int t, int truet, gvec *all) {
    gvec res = {0, 0, 0};
    int key = truet ? 0 : t + 1;   /* $true is its own entry */
    if (key >= GTVCAP) { int nc = GTVCAP ? GTVCAP : 1024; while (nc <= key) nc *= 2; GTVN = xrealloc(GTVN, nc * sizeof(int)); GTVL = xrealloc(GTVL, nc * sizeof(int *)); for (int i = GTVCAP; i < nc; i++) { GTVN[i] = 0; GTVL[i] = NULL; } GTVCAP = nc; }
    GTVL[key] = xrealloc(GTVL[key], (GTVN[key] + 1) * sizeof(int)); GTVL[key][GTVN[key]++] = -(++GFRESH) - 100000;
    for (int i = GTVN[key] > 64 ? GTVN[key] - 64 : 0; i < GTVN[key]; i++) { ivec2 x = {0, 0, 0}; pv_push(&x, GTVL[key][i]); gv_push(&res, x); }   /* the 64 latest: a term shared thousands of times would be quadratic */
    if (!truet && ISVAR(t)) return res;
    if ((++SUBSTEP & 4095) == 0) halt_check();
    if (all->n > PTCAP || HALT) return res;   /* a goal with huge terms: stop adding generalizations (E caps per term only) */
    if (truet || T[t].n == 0) { ivec2 x = {0, 0, 0}, y = {0, 0, 0}; pv_push(&x, truet ? 1 : T[t].f + 2); pv_push(&y, x.v[0]); gv_push(&res, x); gv_push(all, y); return res; }
    int n = T[t].n; gvec *sg = xmalloc(n * sizeof(gvec)); int *cur = xmalloc(n * sizeof(int));
    for (int i = 0; i < n; i++) { sg[i] = pt_gens(ARG(t, i), 0, all); cur[i] = 0; }
    for (int it = 0; it <= 1000 && all->n <= PTCAP; it++) {
        ivec2 x = {0, 0, 0}, y = {0, 0, 0}; pv_push(&x, T[t].f + 2);
        for (int i = 0; i < n; i++) { ivec2 *a = &sg[i].g[cur[i]]; for (int k = 0; k < a->n; k++) pv_push(&x, a->v[k]); }
        for (int k = 0; k < x.n; k++) pv_push(&y, x.v[k]);
        gv_push(&res, x); gv_push(all, y);
        int i = n - 1; while (i >= 0 && cur[i] == sg[i].n - 1) i--;
        if (i < 0) break; cur[i]++; for (i = i + 1; i < n; i++) cur[i] = 0;
    }
    for (int i = 0; i < n; i++) { for (int k = 0; k < sg[i].n; k++) free(sg[i].g[k].v); free(sg[i].g); }
    free(sg); free(cur); return res;
}
static void pt_add_side(int root, int t, int truet, int rel) {
    if (rel == 3) {
        gvec all = {0, 0, 0}; gvec top = pt_gens(t, truet, &all);
        for (int k = 0; k < top.n; k++) free(top.g[k].v); free(top.g);
        for (int k = 0; k < all.n; k++) { pt_insert(root, all.g[k].v, all.g[k].n); free(all.g[k].v); } free(all.g);
        return;
    }
    if (truet) { int v = 1; pt_insert(root, &v, 1); return; }
    if (rel == 0) { ivec2 x = {0, 0, 0}; pt_flat(t, &x); pt_insert(root, x.v, x.n); free(x.v); return; }
    if (ISVAR(t)) return;   /* rel 1 (and 2, without E's top generalizations): every non-variable subterm */
    ivec2 x = {0, 0, 0}; pt_flat(t, &x); pt_insert(root, x.v, x.n); free(x.v);
    for (int i = 0; i < T[t].n; i++) pt_add_side(root, ARG(t, i), 0, rel);
}
static void pt_init(equeue *q) {
    q->ptroot = pt_new(); int rel = (int)q->av[1];
    for (long i = 0; i < NPROB0; i++) {
        int c = INPUTS[i]; if (!C[c].goal) continue;
        for (int k = 0; k < C[c].n; k++) {
            int a = AT(c, k);
            if (ISEQ(a)) { pt_add_side(q->ptroot, ARG(a, 0), 0, rel); pt_add_side(q->ptroot, ARG(a, 1), 0, rel); }
            else { pt_add_side(q->ptroot, a, 0, rel); pt_add_side(q->ptroot, -1, 1, rel); }
        }
    }
}
static double pt_term(equeue *q, int t, int truet) {
    ivec2 x = {0, 0, 0}; if (truet) pv_push(&x, 1); else pt_flat(t, &x);
    pt_norm(x.v, x.n); long m = 0, miss = 0; int nd = q->ptroot;
    for (int i = 0; i < x.n; i++) { if (nd >= 0) nd = pt_child(nd, x.v[i], 0); if (nd >= 0) m++; else miss++; }
    free(x.v); return m * q->av[2] + miss * q->av[3];
}
static double *PTMEMO[EQMAX]; static long CPTMEMO[EQMAX];
static double pt_termm(equeue *q, int t) {
    int k = (int)(q - EQS);
    if (t >= CPTMEMO[k]) { long nc = CPTMEMO[k] ? CPTMEMO[k] : 1 << 12; while (nc <= t) nc *= 2; PTMEMO[k] = xrealloc(PTMEMO[k], nc * sizeof(double)); for (long i = CPTMEMO[k]; i < nc; i++) PTMEMO[k][i] = -1; CPTMEMO[k] = nc; }
    if (PTMEMO[k][t] < 0) PTMEMO[k][t] = pt_term(q, t, 0);
    return PTMEMO[k][t];
}
static double pt_weight(equeue *q, int c, const char *mx) {
    if (q->ptroot < 0) pt_init(q);
    double tot = 0, tw = pt_term(q, -1, 1);
    for (int i = 0; i < C[c].n; i++) {
        int a = AT(c, i), sg = SG(c, i); double w;
        if (ISEQ(a)) {
            double l = pt_termm(q, ARG(a, 0)), r = pt_termm(q, ARG(a, 1)); int k = kbo(ARG(a, 0), ARG(a, 1));
            w = k == KGT ? q->mt * l + r : k == KLT ? l + q->mt * r : q->mt * (l + r);
        } else w = q->mt * pt_termm(q, a) + tw;
        if (mx[i]) w *= q->ml; if (sg) w *= q->pm; tot += w;
    }
    return tot;
}
static double eq_weight_x(equeue *q, int c, const char *mx) {
    if (q->kind == 3) return pt_weight(q, c, mx);
    if (q->kind == 2) {   /* StaggeredWeight: standard weight over a stagger limit from the input clauses */
        if (q->stag <= 0) { long m = 0; for (long i = 0; i < NPROB0; i++) { long w = clause_stdw(INPUTS[i]); if (w > m) m = w; } q->stag = q->av[0] * m; if (q->stag < 1) q->stag = 1; }
        return (double)(long)(clause_stdw(c) / q->stag);
    }
    if (q->swk && !q->sw) sw_init(q);
    double w = eq_weight(q, c, mx);
    if (q->kind == 1) {   /* Diversityweight: distinct symbols (with $true) and distinct variables */
        static char fs[1 << 16], vs[MAXV]; int nf = 0, nv = 0, pred = 0;
        if (NSY >= (1 << 16)) return w;
        memset(fs, 0, NSY + 1); memset(vs, 0, MAXV); DST++;
        for (int i = 0; i < C[c].n; i++) { dmark(AT(c, i), fs, &nf, vs, &nv); if (!ISEQ(AT(c, i))) pred = 1; }
        nf += pred;
        w += nf * (q->fd2 * nf + q->fd1) + nv * (q->vd2 * nv + q->vd1);
    }
    return w;
}
static void eq_add(const char *name, int prio, int ratio, const double *v, int nv) {
    if (NEQ >= EQMAX) return; equeue *q = &EQS[NEQ++];
    *q = (equeue){0, prio, ratio > 0 ? ratio : 1, 3, 3, 3, 2, -1, -1, 1, -1, -1, 2, 1.5, 1, 2};   /* Refinedweight(.,3,2,2,1.5,2) */
#define A(i) (i < nv ? v[i] : 0)
    if (!strcmp(name, "FIFOWeight")) q->fifo = 1;
    else if (!strcmp(name, "Clauseweight")) { q->fw = q->cw = q->pw = A(0); q->vw = A(1); q->pm = A(2); q->mt = q->ml = 1; }
    else if (!strcmp(name, "Refinedweight")) { q->fw = q->cw = q->pw = A(0); q->vw = A(1); q->mt = A(2); q->ml = A(3); q->pm = A(4); }
    else if (!strcmp(name, "PNRefinedweight")) { q->fw = q->cw = q->pw = A(0); q->vw = A(1); q->nfw = A(2); q->nvw = A(3); q->mt = A(4); q->ml = A(5); q->pm = A(6); }
    else if (!strcmp(name, "ConjectureRelativeSymbolWeight")) { q->cm = A(0); q->vw = A(1); q->fw = A(2); q->cw = A(3); q->pw = A(4); q->mt = A(5); q->ml = A(6); q->pm = A(7); }
    else if (!strcmp(name, "ConjectureSymbolWeight")) { q->fw = q->cw = A(0); q->pw = A(1); q->cfw = A(2); q->cpw = A(3); q->vw = A(4); q->mt = A(5); q->ml = A(6); q->pm = A(7); }
    else if (!strcmp(name, "OrientLMaxWeight")) { q->fw = q->cw = q->pw = A(0); q->vw = A(1); q->um = A(2); q->ml = A(3); q->pm = A(4); q->mt = 1; }
    if (EEXACT) {   /* E 3.5's own definitions; $true weighs as E counts it in a predicate literal */
        for (int i = 0; i < 16; i++) q->av[i] = A(i);
        if (!strcmp(name, "Clauseweight") || !strcmp(name, "Refinedweight")) { q->tw = 0; q->eqw = q->fw; }   /* E's EqnCorrectedWeight: $true not counted, an equation's = counted as one symbol */
        else if (!strcmp(name, "Diversityweight")) { q->kind = 1; q->fw = q->cw = q->pw = q->tw = A(0); q->vw = A(1); q->mt = A(2); q->ml = A(3); q->pm = A(4); q->fd1 = A(5); q->fd2 = A(6); q->vd1 = A(7); q->vd2 = A(8); }
        else if (!strcmp(name, "StaggeredWeight")) { q->kind = 2; q->stag = 0; }
        else if (!strcmp(name, "ConjectureTermPrefixWeight")) { q->kind = 3; q->ptroot = -1; q->mt = A(5); q->ml = A(6); q->pm = A(7); }
        else if (!strcmp(name, "SymbolTypeweight")) { q->fw = A(0); q->vw = A(1); q->cw = A(2); q->pw = A(3); q->tw = A(2); q->mt = A(4); q->ml = A(5); q->pm = A(6); }
        else if (!strcmp(name, "ConjectureRelativeSymbolWeight")) {   /* E's argument order: conj_mult, fweight, cweight, pweight, vweight, ... */
            q->swk = 1; double b[6] = { A(1), A(2), A(3), A(0) * A(1), A(0) * A(2), A(0) * A(3) }; for (int i = 0; i < 6; i++) q->av[i] = b[i];
            q->fw = A(1); q->vw = A(4); q->mt = A(5); q->ml = A(6); q->pm = A(7); }
        else if (!strcmp(name, "ConjectureGeneralSymbolWeight")) { q->swk = 1; for (int i = 0; i < 6; i++) q->av[i] = A(i); q->fw = A(0); q->vw = A(6); q->mt = A(7); q->ml = A(8); q->pm = A(9); }
        else if (!strcmp(name, "ConjectureSymbolWeight")) { q->swk = 1; double b[6] = { A(0), A(0), A(1), A(2), A(2), A(3) }; for (int i = 0; i < 6; i++) q->av[i] = b[i]; q->fw = A(0); q->vw = A(4); q->mt = A(5); q->ml = A(6); q->pm = A(7); q->cfw = q->cpw = -1; }
        else if (!strcmp(name, "RelevanceLevelWeight2")) { q->swk = 2; q->fw = A(4); q->vw = A(7); q->mt = A(8); q->ml = A(9); q->pm = A(10); }
    }
#undef A
}
static int eq_parse(const char *d) {   /* returns the number of queues read */
    NEQ = 0; const char *p = d; if (*p != '(') return 0; p++;   /* E's form, (r.Name(prio,args),...): a stray quote in front is no silent other heuristic */
    while (*p && *p != ')') {
        int ratio = (int)strtol(p, (char **)&p, 10); if (*p == '.') p++;
        char name[64]; int k = 0; while (*p && *p != '(' && k < 63) name[k++] = *p++; name[k] = 0; if (*p != '(') break; p++;
        char pr[64]; k = 0; while (*p && *p != ',' && *p != ')' && k < 63) pr[k++] = *p++; pr[k] = 0;
        double v[16]; int nv = 0;
        while (*p == ',') { p++; if (nv < 16) v[nv++] = strtod(p, (char **)&p); else strtod(p, (char **)&p); }
        if (*p == ')') p++; eq_add(name, prio_code(pr), ratio, v, nv);
        if (*p == ',') p++;
    }
    return NEQ;
}
static int EQK;   /* the queue a comparison is for */
static int lesse(int a, int b) {
    int k = EQK; int pa = EPRI[(long)a * NEQ + k], pb = EPRI[(long)b * NEQ + k]; if (pa != pb) return pa > pb;
    float wa = EKEY[(long)a * NEQ + k], wb = EKEY[(long)b * NEQ + k]; return wa < wb || (wa == wb && C[a].age < C[b].age);
}
/* --lrs: Vampire's limited resource strategy. From a tenth of the time on, the given-clause rate so far says how
   many more clauses each queue can still pick; a clause that no queue would reach before the limit is dropped
   when it arrives (it costs no simplification, memory or heap work). Dropping only loses completeness. */
static int LRS, LRSON; static int LRSW, LRSG; static int LRSKP[EQMAX]; static float LRSKK[EQMAX]; static char LRSKX[EQMAX]; static long LRSDROP;
static int lrs_drop(int c) {
    if (!LRSON || C[c].n == 0) return 0;
    if (NEQ) {
        for (int k = 0; k < NEQ; k++) {
            if (!LRSKX[k]) return 0;   /* this queue still reaches everything */
            if (EQS[k].fifo) continue;   /* the age queue never reaches a clause this new */
            int pr = EPRI[(long)c * NEQ + k]; float w = EKEY[(long)c * NEQ + k];
            if (pr > LRSKP[k] || (pr == LRSKP[k] && w <= LRSKK[k])) return 0;
        }
        return 1;
    }
    if (C[c].ew <= LRSW) return 0;
    if (C[c].goal && C[c].ew <= LRSG) return 0;
    return 1;
}
static double nth_small(double *v, long n, long k) {   /* the k-th smallest (0-based) of v, which it reorders */
    long lo = 0, hi = n - 1;
    while (lo < hi) {
        double pv = v[(lo + hi) / 2]; long i = lo, j = hi;
        while (i <= j) { while (v[i] < pv) i++; while (v[j] > pv) j--; if (i <= j) { double t = v[i]; v[i] = v[j]; v[j] = t; i++; j--; } }
        if (k <= j) hi = j; else if (k >= i) lo = i; else return v[k];
    }
    return v[k];
}
static void lrs_update(double picks) {   /* picks: how many more clauses the loop can still take */
    long live = 0; for (long i = 0; i < NHA; i++) if (C[HA[i]].st == 1) live++;
    LRSON = 0; if (live < 64) return;
    double *v = xmalloc((live + 1) * sizeof(double));
    if (NEQ) {
        int tot = 0; for (int k = 0; k < NEQ; k++) tot += EQS[k].ratio;
        for (int k = 0; k < NEQ; k++) {
            double rk = picks * EQS[k].ratio / tot; LRSKX[k] = 0;
            if (EQS[k].fifo) { LRSKX[k] = live > rk; continue; }
            if (live <= rk) continue;
            long n = 0; for (long i = 0; i < NHA; i++) { int a = HA[i]; if (C[a].st != 1) continue; v[n++] = -(double)EPRI[(long)a * NEQ + k] * 1e12 + EKEY[(long)a * NEQ + k]; }
            double lim = nth_small(v, n, (long)rk);
            double pp = -floor(lim / 1e12 + 0.5); LRSKP[k] = (int)pp; LRSKK[k] = (float)(lim + pp * 1e12); LRSKX[k] = 1;
        }
        int any = 1; for (int k = 0; k < NEQ; k++) if (!LRSKX[k]) any = 0;
        LRSON = any;
    } else {
        int tot = RATIO + GOALPICKS + AGEPICKS; double rw = picks * RATIO / tot, rg = picks * GOALPICKS / tot, ra = picks * AGEPICKS / tot;
        long ng = 0; for (long i = 0; i < NHA; i++) if (C[HA[i]].st == 1 && C[HA[i]].goal) ng++;
        if (live > ra && live > rw && ng > rg) {
            long n = 0; for (long i = 0; i < NHA; i++) if (C[HA[i]].st == 1) v[n++] = C[HA[i]].ew;
            LRSW = (int)nth_small(v, n, (long)rw);
            n = 0; for (long i = 0; i < NHA; i++) if (C[HA[i]].st == 1 && C[HA[i]].goal) v[n++] = C[HA[i]].ew;
            LRSG = (int)nth_small(v, n, (long)rg);
            LRSON = 1;
        }
    }
    free(v);
}
static void tr_term(int t); static int TRACE;
static void push_passive(int c) {
    if (LRSON && !NEQ && lrs_drop(c)) { C[c].st = 3; LRSDROP++; return; }
    if (NEQ) {
        long need = ((long)c + 1) * NEQ;
        if (need > CEKEY) { long nc = CEKEY ? CEKEY : 1 << 16; while (nc < need) nc *= 2; EKEY = xrealloc(EKEY, nc * sizeof(float)); EPRI = xrealloc(EPRI, nc * sizeof(int)); CEKEY = nc; }
        char mx[4096]; int n = C[c].n < 4096 ? C[c].n : 4096; memset(mx, 0, sizeof mx);   /* literals past 4096 count as not maximal */
        if (EEXACT && !C[c].init) {   /* E selects literals in a new clause before it weighs it (an input clause, also one put
                                                          back after the interreduction, is weighed unselected), and a selected
                                                          literal outranks an unselected one, two selected ones of different
                                                          sign being incomparable (E's LiteralCompare) */
            set_elig(c); int sel = C[c].sel, ps = C[c].psel;
            for (int i = 0; i < n; i++) {
                int si = sel >= 0 && (i == sel || (ps && SG(c, i))), m = 1;
                for (int j = 0; j < n && m; j++) {
                    if (j == i) continue; int sj = sel >= 0 && (j == sel || (ps && SG(c, j)));
                    if (sj && !si) m = 0; else if (sj == si && (!si || SG(c, i) == SG(c, j)) && lit_gt(SG(c, j), AT(c, j), SG(c, i), AT(c, i))) m = 0;
                }
                mx[i] = (char)m;
            }
        } else
        for (int i = 0; i < n; i++) { int m = 1; for (int j = 0; j < n && m; j++) if (j != i && lit_gt(SG(c, j), AT(c, j), SG(c, i), AT(c, i))) m = 0; mx[i] = (char)m; }
        for (int k = 0; k < NEQ; k++) {
            EPRI[(long)c * NEQ + k] = clause_prio(c, EQS[k].prio);
            EKEY[(long)c * NEQ + k] = EQS[k].fifo ? (float)C[c].age : (float)(eq_weight_x(&EQS[k], c, mx) * (C[c].goal ? 1 : NWC));
        }
        if (TRACE >= 3) { fprintf(stderr, "push c%d g%ld", c, GIVEN); for (int k = 0; k < NEQ; k++) fprintf(stderr, " %d/%g", EPRI[(long)c * NEQ + k], (double)EKEY[(long)c * NEQ + k]); fputc(' ', stderr); for (int i = 0; i < C[c].n; i++) { fputs(SG(c, i) ? "+" : "-", stderr); tr_term(AT(c, i)); fputc(' ', stderr); } fputc('\n', stderr); }
        if (LRSON && lrs_drop(c)) { C[c].st = 3; LRSDROP++; return; }
        for (int k = 0; k < NEQ; k++) { EQK = k; hpush(&EH[k], &NEH[k], &CEH[k], c, lesse); }
        hpush(&HA, &NHA, &CHA, c, lessa); return;
    }
    hpush(&HW, &NHW, &CHW, c, lessw); hpush(&HA, &NHA, &CHA, c, lessa); hpush(&HG, &NHG, &CHG, c, lessg);
}
static int hpop(int *h, long *n, int (*lt)(int, int)) {
    if (*n == 0) return -1; int top = h[0]; h[0] = h[--(*n)]; long i = 0;
    for (;;) { long l = 2 * i + 1, r = l + 1, m = i; if (l < *n && lt(h[l], h[m])) m = l; if (r < *n && lt(h[r], h[m])) m = r; if (m == i) break; int t = h[i]; h[i] = h[m]; h[m] = t; i = m; }
    return top;
}

/* ---------------- inferences */
static int REFUTED = -1;
static int MAXKEPT = 3000000;
static int *PEND; static long NPEND, CPEND;
static void keep(int c) { if (c >= 0) { GROW(PEND, NPEND, CPEND); PEND[NPEND++] = c; } if ((++HALTCHK & 1023) == 0) halt_check(); }
static void halt_check(void) { if (now_s() > DEADLINE) HALT = 1; }   /* simplified later, with no bindings live */
static int all_labels(int c); static void add_pcl(int c);
static int LAZY;   /* --lazy: a new clause waits in the passive set unsimplified (only tautologies go); it is
                     rewritten, reduced and checked for subsumption when picked, as E's DISCOUNT loop does */
static int is_taut(int c) {
    for (int i = 0; i < C[c].n; i++) {
        int at = AT(c, i); if (SG(c, i) && ISEQ(at) && ARG(at, 0) == ARG(at, 1)) return 1;
        for (int j = i + 1; j < C[c].n; j++) if (AT(c, j) == at && SG(c, j) != SG(c, i)) return 1;
    }
    return 0;
}
static void keep_now(int c) {
    if (c < 0 || REFUTED >= 0) return;
    if (LAZY && C[c].n > 0 && !all_labels(c)) { if (is_taut(c)) return; C[c].st = 1; KEPT++; push_passive(c); return; }
    NOFSUB = EEXACT; int s = simplify(c); NOFSUB = 0; if (s < 0) return;
    if (C[s].n == 0) { REFUTED = s; return; }
    if (all_labels(s)) { C[s].st = 6; add_pcl(s); return; }
    C[s].st = 1; KEPT++; push_passive(s);
}
static void flush(void) { for (long i = 0; i < NPEND; i++) keep_now(PEND[i]); NPEND = 0; }
static int occurs_in(int v, int t) { if (t == v) return 1; if (ISVAR(t) || T[t].gr) return 0; for (int i = 0; i < T[t].n; i++) if (occurs_in(v, ARG(t, i))) return 1; return 0; }
static int PSTK[256];
static int SIMPM;   /* --simul */
static int SMAX;    /* --smax: superposition's ordering condition after unification: the literal used stays maximal in its clause instantiated */
static int smax_ok(int c, int bank, int i) {   /* literal i of c (bank) is not smaller than another literal of c, both under the current unifier */
    if (C[c].n < 2) return 1;
    int li = inst(AT(c, i), bank), ok = 1;
    for (int k = 0; k < C[c].n && ok; k++) if (k != i && !ISLAB(c, k) && lit_gt(SG(c, k), inst(AT(c, k), bank), SG(c, i), li)) ok = 0;
    inst_reset();   /* the instances above are only for comparing; the result is built afresh */
    return ok;
}
static int *RPV; static unsigned *RPS; static long CRP; static unsigned RPSTAMP;   /* rep_all's memo: one entry per term, valid for the call with stamp RPSTAMP */
static int rep_rec(int t, int u, int v) {
    if (t == u) return v;
    if (ISVAR(t) || T[t].n == 0) return t;
    if (t >= CRP) { long nc = CRP ? CRP : 1 << 16; while (nc <= t) nc *= 2; RPV = xrealloc(RPV, nc * sizeof(int)); RPS = xrealloc(RPS, nc * sizeof(unsigned)); memset(RPS + CRP, 0, (nc - CRP) * sizeof(unsigned)); CRP = nc; }
    if (RPS[t] == RPSTAMP) return RPV[t];   /* a shared subterm is visited once per call, so a term built by doubling costs its size, not 2^depth */
    int a[MAXARITY], ch = 0; for (int i = 0; i < T[t].n; i++) { a[i] = rep_rec(ARG(t, i), u, v); ch |= a[i] != ARG(t, i); }
    int r = ch ? mk(T[t].f, T[t].n, a) : t;
    if (t < CRP) { RPS[t] = RPSTAMP; RPV[t] = r; }
    return r;
}
static int rep_all(int t, int u, int v) {   /* t with every occurrence of u replaced by v */
    if (++RPSTAMP == 0) { if (RPS) memset(RPS, 0, CRP * sizeof(unsigned)); RPSTAMP = 1; }
    return rep_rec(t, u, v);
}
/* superposition: positive equation i of x (bank 0), side d, into every eligible literal of y (bank 1) */
static long SUPSTEP;
static void sup_pos(int x, int i, int d, int y, int j, int t, int depth) {
    if (ISVAR(t) || (REFUTED >= 0 || HALT) || depth >= 255) return;
    if ((++SUPSTEP & 4095) == 0) { halt_check(); if (HALT) return; }   /* positions are walked as a tree: a shared term doubled n times has 2^n of them */
    if (depth > 0) {
        int e = AT(x, i), l = ARG(e, d), r = ARG(e, 1 - d);
        int m = NTR;
        if ((ISVAR(l) || T[l].f == T[t].f) && unify(l, 0, t, 1)) {
            inst_reset(); int li = inst(l, 0), ri = inst(r, 0); inst_reset();
            int ok = kbo(ri, li) != KGT && li != ri;
            int ya = AT(y, j);
            if (SIDEON && ok && ISEQ(ya)) {   /* the side rewritten into must not be the smaller side once instantiated (superposition's ordering condition) */
                int si = inst(ARG(ya, PSTK[0]), 1), oi = inst(ARG(ya, 1 - PSTK[0]), 1); inst_reset();
                if (kbo(oi, si) == KGT) ok = 0;
            }
            if (ok && SMAX && !(smax_ok(x, 0, i) && (C[y].sel >= 0 || smax_ok(y, 1, j)))) ok = 0;
            if (ok) {
                NN = 0;
                for (int k = 0; k < C[y].n; k++) push_lit(SG(y, k), k == j ? inst_rep(AT(y, k), 1, PSTK, depth, r, 0) : inst(AT(y, k), 1));
                if (SIMPM) { int u = inst(t, 1), v = inst(r, 0); for (int k = 0; k < NN; k++) NAT[k] = rep_all(NAT[k], u, v); }   /* --simul: every occurrence of the rewritten instance goes at once (E's simultaneous paramodulation) */
                for (int k = 0; k < C[x].n; k++) if (k != i) push_lit(SG(x, k), inst(AT(x, k), 0));
                EORD = 2; EPM = j; int nc = finish(R_SUP, x, y, i, j, d, 0, PSTK, depth); if (nc >= 0 && SIMPM) C[nc].sim = 1;
                keep(nc);
            }
        }
        undo_to(m);
    }
    for (int k = 0; k < T[t].n; k++) {
        if (SIDEON && depth == 0 && ISEQ(t) && kbo(ARG(t, 1 - k), ARG(t, k)) == KGT) continue;   /* never into the smaller side of an oriented equation */
        PSTK[depth] = k; sup_pos(x, i, d, y, j, ARG(t, k), depth + 1);
    }
}
static int IPI = -1, IPJ = -1;   /* --eexact: infer_pair only from literal IPI of x, only into literal IPJ of y */
static int SLD;   /* --sld: goal-directed, incomplete: every inference has a premise that comes from the negated conjecture,
                     and a clause that does not may resolve any of its positive literals into one that does (backward
                     chaining from the goal, as in SLD resolution); a slice of a schedule, never the only strategy */
/* can x give an inference to y at all? a false answer is exact: no literal of x has a partner in y */
static int can_give(int x, int y) { return C[x].gv || (C[x].gm & C[y].mask) != 0; }
static long PAIRSKIP;
static void infer_pair(int x, int y) {   /* x in bank 0 as the side that gives, y in bank 1 */
    if (!can_give(x, y)) { PAIRSKIP++; return; }
    int chain = SLD && !C[x].sos && C[y].sos;
    for (int i = 0; i < C[x].n && (REFUTED < 0 && !HALT); i++) {
        if (!(elig_from(x, i) || (chain && SG(x, i) && !ISLAB(x, i) && !ISEQ(AT(x, i)))) || (IPI >= 0 && i != IPI)) continue;
        int a = AT(x, i);
        if (ISEQ(a)) {
            for (int dd = 0; dd < 2; dd++) {
                int d = EEXACT ? 1 - dd : dd;   /* E pops the right side's position first */
                int l = ARG(a, d), r = ARG(a, 1 - d); if (kbo(r, l) == KGT || (ISVAR(l) && (!VARSUP || occurs_in(l, r)))) continue;   /* a variable side too (X = Y, X = c) */
                for (int j = 0; j < C[y].n; j++) if (elig_into(y, j) && (IPJ < 0 || j == IPJ)) sup_pos(x, i, d, y, j, AT(y, j), 0);
            }
        } else {
            for (int j = 0; j < C[y].n && (REFUTED < 0 && !HALT); j++) {
                if (SG(y, j) || !elig_into(y, j) || T[AT(y, j)].f != T[a].f || (IPJ >= 0 && j != IPJ)) continue;
                int m = NTR;
                if (unify(a, 0, AT(y, j), 1) && (!SMAX || (smax_ok(x, 0, i) && (C[y].sel >= 0 || smax_ok(y, 1, j))))) {
                    NN = 0;
                    for (int k = 0; k < C[x].n; k++) if (k != i) push_lit(SG(x, k), inst(AT(x, k), 0));
                    for (int k = 0; k < C[y].n; k++) if (k != j) push_lit(SG(y, k), inst(AT(y, k), 1));
                    EORD = 1; keep(finish(R_RES, x, y, i, j, 0, 0, NULL, 0));
                }
                undo_to(m);
            }
        }
    }
}
static void infer_self(int g) {
    for (int pass = EEXACT ? 0 : 2; pass < 3; pass++)   /* E: all factors (pass 0), then equality resolvents (pass 1) */
    for (int j = 0; j < C[g].n && (REFUTED < 0 && !HALT); j++) {
        int a = AT(g, j);
        if (pass != 0 && !SG(g, j) && ISEQ(a) && elig_into(g, j)) {   /* equality resolution */
            int m = NTR;
            if (unify(ARG(a, 0), 0, ARG(a, 1), 0)) { NN = 0; for (int k = 0; k < C[g].n; k++) if (k != j) push_lit(SG(g, k), inst(AT(g, k), 0)); keep(finish(R_EQRES, g, -1, j, 0, 0, 0, NULL, 0)); }
            undo_to(m);
        }
        if (pass == 1 || !elig_from(g, j)) continue;
        for (int k = 0; k < C[g].n && (REFUTED < 0 && !HALT); k++) {
            if (k == j || !SG(g, k)) continue; int b = AT(g, k);
            if (T[b].f == T[a].f) {   /* factoring */
                int m = NTR;
                if (unify(a, 0, b, 0)) { NN = 0; for (int q = 0; q < C[g].n; q++) if (q != k) push_lit(SG(g, q), inst(AT(g, q), 0)); keep(finish(R_FACT, g, -1, j, k, 0, 0, NULL, 0)); }
                undo_to(m);
            }
            if (ISEQ(a) && ISEQ(b)) for (int d = 0; d < 2; d++) for (int e = 0; e < 2; e++) {   /* equality factoring */
                int m = NTR;
                if (unify(ARG(a, d), 0, ARG(b, e), 0)) {
                    NN = 0; int na[2] = { inst(ARG(a, 1 - d), 0), inst(ARG(b, 1 - e), 0) }; push_lit(0, mk(EQ, 2, na));
                    for (int q = 0; q < C[g].n; q++) if (q != j) push_lit(SG(g, q), inst(AT(g, q), 0));
                    keep(finish(R_EQFACT, g, -1, j, k, d, e, NULL, 0));
                }
                undo_to(m);
            }
        }
    }
}

/* ---------------- TPTP CNF reader */
typedef struct { char *s; int kind; } tok;
static tok *TK; static int NTK, CTK, TI, BAD; static const char *WHY = "";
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
        GROW(TK, NTK, CTK); TK[NTK].s = strndup(st, p - st); TK[NTK].kind = kind; NTK++;
    }
}
static int at_(const char *s) { return TI < NTK && !strcmp(TK[TI].s, s); }
static void expect(const char *s) { if (!at_(s)) { if (!BAD) WHY = "syntax"; BAD = 1; } else TI++; }
static char *CVN[MAXV]; static int CNV, PDEP;
static int term_p(void) {
    if (TI >= NTK) { if (!BAD) WHY = "syntax"; BAD = 1; return mkvar(0); }
    if (PDEP >= MAXDEPTH) { BAD = 1; WHY = "a term nested more than 1000 deep"; TI = NTK; return mkvar(0); }
    tok *k = &TK[TI++];
    if (k->kind == 'V') {
        for (int i = 0; i < CNV; i++) if (!strcmp(CVN[i], k->s)) return mkvar(i);
        if (CNV == MAXV) die("clause has too many variables"); CVN[CNV] = k->s; return mkvar(CNV++);
    }
    int a[MAXARITY], n = 0;
    if (at_("(")) { TI++; PDEP++; do { if (n == MAXARITY) die("arity above 256"); a[n++] = term_p(); } while (at_(",") && ++TI); PDEP--; expect(")"); }
    return mk(sym_of(k->s, n), n, a);
}
static char *readall(const char *path) {
    FILE *f = fopen(path, "rb"); if (!f) return NULL;
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    if (n < 0) { fclose(f); return NULL; }
    char *b = xmalloc(n + 1); if (fread(b, 1, n, f) != (size_t)n) die("read"); b[n] = 0; fclose(f); return b;
}
static int AXONLY;   /* --axioms-only: read only included files, to harvest theory lemmas */
static char **NAMES; static int NNAMES, CNAMES;
static long NINPUTS, CINPUTS;
static int ECANON; static void e_sort_lits(int nl, char *sg, int *at);
static void parse_file(const char *path, const char *root, char **sel, int nsel, int depth);
static void parse_toks(const char *root, char **sel, int nsel, int depth) {
    while (TI < NTK && !BAD) {
        char *kw = TK[TI++].s;
        if (!strcmp(kw, "include")) {
            expect("("); char *fn = TK[TI++].s; char *sub[4096]; int ns = 0, has = 0;
            if (at_(",")) { TI++; expect("["); has = 1; while (TI < NTK && !at_("]")) { if (!at_(",")) { if (ns < 4096) sub[ns++] = TK[TI].s; } TI++; } expect("]"); }
            expect(")"); expect(".");
            char name[4096]; size_t L = strlen(fn); snprintf(name, sizeof name, "%s/%.*s", root, (int)(L - 2), fn + 1);
            int savTI = TI, savN = NTK, savC = CTK; tok *savT = TK; TK = NULL; NTK = CTK = 0;
            parse_file(name, root, has ? sub : NULL, has ? ns : -1, depth + 1);
            TK = savT; NTK = savN; CTK = savC; TI = savTI;
            continue;
        }
        if (strcmp(kw, "cnf")) { BAD = 1; WHY = "non-CNF formula"; return; }
        expect("("); char *name = TK[TI++].s; expect(","); int isgoal = TI < NTK && !strcmp(TK[TI].s, "negated_conjecture"); TI++; expect(",");
        int keepit = 1; if (nsel >= 0) { keepit = 0; for (int i = 0; i < nsel; i++) if (!strcmp(sel[i], name)) keepit = 1; }
        CNV = 0; char sg[1024]; int at[1024], nl = 0, taut = 0, depth2 = 0;
        while (TI < NTK) {
            if (at_("(")) { depth2++; TI++; continue; }
            if (at_(")")) { if (depth2 == 0) break; depth2--; TI++; continue; }
            if (at_("|")) { TI++; continue; }
            if (at_(",")) break;
            int ng = 0; if (at_("~")) { ng = 1; TI++; }
            int t = term_p();
            if (at_("=") || at_("!=")) { int ne = at_("!="); TI++; int t2 = term_p(); if (EQ < 0) EQ = sym_of("=", 2); int a2[2] = { t, t2 }; t = mk(EQ, 2, a2); if (ne) ng = !ng; }
            const char *pn = SY[T[t].f].name;
            if (!strcmp(pn, "$true")) { if (!ng) taut = 1; continue; }
            if (!strcmp(pn, "$false")) { if (ng) taut = 1; continue; }
            if (nl == 1024) die("clause too long");
            sg[nl] = (char)!ng; at[nl] = t; nl++;
        }
        int d3 = 0; while (TI < NTK && !(at_(".") && d3 <= 0)) { if (at_("(")) d3++; if (at_(")")) d3--; TI++; }
        TI++;
        if (AXONLY && depth == 0) keepit = 0;   /* theory mode: only clauses from included axiom files */
        if (!keepit || taut) continue;
        GROW(NAMES, NNAMES, CNAMES); NAMES[NNAMES] = name;
        if (ECANON) e_sort_lits(nl, sg, at);
        int c = new_clause(nl, sg, at, CNV, R_INPUT, -1, -1, 0, 0, 0, 0, NULL, 0); C[c].name = NNAMES++; C[c].goal = (char)isgoal;
        { int pos = 0; for (int k = 0; k < nl; k++) pos += sg[k] != 0; C[c].sos = (char)(SOSM == 'g' ? isgoal : SOSM == 'n' ? pos == 0 : 0); }
        GROW(INPUTS, NINPUTS, CINPUTS); INPUTS[NINPUTS++] = c;
    }
    (void)depth;
}
static void parse_file(const char *path, const char *root, char **sel, int nsel, int depth) {
    if (depth > 64) { BAD = 1; WHY = "includes nest too deep"; return; }
    char *b = readall(path); if (!b) { BAD = 1; WHY = "cannot open an included file"; return; }
    lex(b); free(b); parse_toks(root, sel, nsel, depth);
}
/* symbol occurrences in the input clauses, counted as in the term trees but walked as the shared graph
   (each term once, with its number of tree occurrences): unfolding can make terms exponentially large as trees */
static unsigned char *MKV; static double *MULT; static long CMKV;
static void mkv_room(void) { if (CMKV >= NT) return; long nc = CMKV ? CMKV : 1 << 16; while (nc < NT) nc *= 2; MKV = xrealloc(MKV, nc); MULT = xrealloc(MULT, nc * sizeof(double)); CMKV = nc; }
static void mark_conj_rec(int t) { if (ISVAR(t) || MKV[t]) return; MKV[t] = 1; SY[T[t].f].conj = 1; for (int i = 0; i < T[t].n; i++) mark_conj_rec(ARG(t, i)); }
static void mark_conj_all(long nprob) {
    mkv_room(); memset(MKV, 0, CMKV);
    for (long i = 0; i < nprob; i++) if (C[INPUTS[i]].goal) for (int k = 0; k < C[INPUTS[i]].n; k++) mark_conj_rec(AT(INPUTS[i], k));
}
static void count_syms_all(long nprob) {
    mkv_room(); memset(MULT, 0, CMKV * sizeof(double));
    int maxt = -1;
    for (long i = 0; i < nprob; i++) for (int k = 0; k < C[INPUTS[i]].n; k++) { int a = AT(INPUTS[i], k); MULT[a] += 1; if (a > maxt) maxt = a; }
    for (int t = maxt; t >= 0; t--) {   /* arguments are made before the terms holding them: smaller ids */
        if (MULT[t] == 0 || ISVAR(t)) continue;
        double m = MULT[t]; SY[T[t].f].freq = m + SY[T[t].f].freq > 1e9 ? 1000000000 : SY[T[t].f].freq + (int)m;
        for (int i = 0; i < T[t].n; i++) MULT[ARG(t, i)] += m;
    }
}

/* ---------------- proof output in check_gen.py's form */
static void put_str(FILE *f, const char *s) { fputc('"', f); for (; *s; s++) { if (*s == '"' || *s == '\\') fputc('\\', f); fputc(*s, f); } fputc('"', f); }
static void put_term(FILE *f, int t) {
    if (ISVAR(t)) { fprintf(f, "\"?%d\"", VNO(t)); return; }
    fputc('[', f); put_str(f, SY[T[t].f].name); for (int i = 0; i < T[t].n; i++) { fputc(',', f); put_term(f, ARG(t, i)); } fputc(']', f);
}
static int TRACE;   /* env SUP_TRACE=1: each given clause with its queue keys on stderr; 2: also its ancestors (for comparing with E -l4) */
static void tr_term(int t) {
    if (ISVAR(t)) { fprintf(stderr, "X%d", VNO(t)); return; }
    fputs(SY[T[t].f].name, stderr); if (!T[t].n) return; fputc('(', stderr);
    for (int i = 0; i < T[t].n; i++) { if (i) fputc(',', stderr); tr_term(ARG(t, i)); } fputc(')', stderr);
}
static int PROOF_NL = 1;
static long write_proof_f(FILE *f, int root);
static long write_proof(const char *out, int root) {
    FILE *f = out ? fopen(out, "w") : NULL; long n = write_proof_f(f, root);
    if (f) { fputc('\n', f); fclose(f); }
    return n;
}
static void put_lits(FILE *f, int c) {
    fputc('[', f);
    for (int i = 0; i < C[c].n; i++) { if (i) fputc(',', f); fprintf(f, "[%s,", SG(c, i) ? "true" : "false"); put_term(f, AT(c, i)); fputc(']', f); }
    fputc(']', f);
}
static long write_proof_f(FILE *f, int root) {
    char *need = calloc(NC, 1); int *st = xmalloc(NC * sizeof(int)); long sp = 0; st[sp++] = root;
    while (sp) { int c = st[--sp]; if (c < 0 || need[c]) continue; need[c] = 1; if (C[c].p1 >= 0) st[sp++] = C[c].p1; if (C[c].p2 >= 0) st[sp++] = C[c].p2;
        if (C[c].rule == R_ACRES) { st = xrealloc(st, (NC + sp + C[c].plen) * sizeof(int)); for (int i = 0; i < C[c].plen; i++) st[sp++] = PATHS[C[c].pa0 + i]; } }
    for (int c = root; c >= 0; c--) if (need[c]) for (int i = 0; i < C[c].n; i++) if (ISLAB(c, i)) need[NMDEF[lab_var(c, i)]] = 1;
    long n = 0;
    if (f) fputc('[', f);
    for (int c = 0; c <= root; c++) {
        if (!need[c]) continue; clause *x = &C[c]; n++;
        if (!f) continue;
        if (n > 1) fputs(PROOF_NL ? ",\n" : ",", f);
        fprintf(f, "{\"id\":\"c%d\",\"lits\":[", c);
        for (int i = 0; i < x->n; i++) { if (i) fputc(',', f); fprintf(f, "[%s,", SG(c, i) ? "true" : "false"); put_term(f, AT(c, i)); fputc(']', f); }
        fputs("]", f);
        switch (x->rule) {
        case R_INPUT: fputs(",\"input\":", f); put_str(f, NAMES[x->name]); break;
        case R_LEMMA: fprintf(f, ",\"rule\":\"lemma\",\"proof\":%s", LEMPROOF[x->name]); break;
        case R_DEFINE: fputs(",\"rule\":\"define\",\"name\":", f); put_str(f, SY[NMSYM[x->name]].name); break;
        case R_COMP: fputs(",\"rule\":\"comp\",\"name\":", f); put_str(f, SY[NMSYM[x->name]].name); break;
        case R_FUNDEF: fputs(",\"rule\":\"fundef\",\"name\":", f); put_str(f, SY[x->name].name); break;
        case R_SPLITDEF: {
            const int *dd = PATHS + x->pa0; int pn = dd[0], np = dd[1 + pn];
            fprintf(f, ",\"rule\":\"splitdef\",\"from\":[\"c%d\"],\"parts\":[", x->p1);
            for (int p = 0; p < np; p++) { fputs(p ? ",[" : "[", f); int first = 1; for (int i = 0; i < pn; i++) if (dd[1 + i] == p) { fprintf(f, first ? "%d" : ",%d", i); first = 0; } fputc(']', f); }
            fputs("],\"repl\":[", f);
            for (int p = 0; p < np; p++) { int r = dd[2 + pn + p]; if (p) fputc(',', f); if (r < 0) fputs("null", f); else { fprintf(f, "[%s,", (r & 1) ? "true" : "false"); put_str(f, SY[NMSYM[r / 2]].name); fputc(']', f); } }
            fputc(']', f); break; }
        case R_RES: fprintf(f, ",\"rule\":\"res\",\"from\":[\"c%d\",%d,\"c%d\",%d]", x->p1, x->a, x->p2, x->b); break;
        case R_SUP: fprintf(f, ",\"rule\":\"sup\",\"from\":[\"c%d\",%d,%d,\"c%d\",%d],\"path\":[", x->p1, x->a, x->d, x->p2, x->b);
            for (int i = 0; i < x->plen; i++) fprintf(f, "%s%d", i ? "," : "", PATHS[x->pa0 + i]); fputc(']', f); if (x->sim) fputs(",\"sim\":true", f); break;
        case R_EQRES: fprintf(f, ",\"rule\":\"eqres\",\"from\":[\"c%d\",%d]", x->p1, x->a); break;
        case R_ACRES: fprintf(f, ",\"rule\":\"acres\",\"from\":[\"c%d\",%d", x->p1, x->a); for (int i = 0; i < x->plen; i++) fprintf(f, ",\"c%d\"", PATHS[x->pa0 + i]); fputc(']', f); break;
        case R_FACT: fprintf(f, ",\"rule\":\"fact\",\"from\":[\"c%d\",%d,%d]", x->p1, x->a, x->b); break;
        case R_EQFACT: fprintf(f, ",\"rule\":\"eqfact\",\"from\":[\"c%d\",%d,%d,%d,%d]", x->p1, x->a, x->b, x->d, x->e); break;
        }
        fputc('}', f);
    }
    if (f) fputs("]", f);
    free(need); free(st); return n;
}

/* ---------------- lemmas: clauses proved before (on this or another problem), each with its proof from
   problem clauses. A line of the library file: LITS-JSON <tab> PROOF-JSON. The caller passes only
   lemmas whose proof inputs are clauses of this problem; check_gen.py checks each proof again. */
static const char *JP; static int JBAD; static int JVMAP[4096], JVN; static int JVNAME[4096];
static void jws(void) { while (*JP == ' ' || *JP == '\n' || *JP == '\t' || *JP == '\r') JP++; }
static int jstr(char *buf, int cap) {
    jws(); if (*JP != '"') { JBAD = 1; return 0; } JP++; int n = 0;
    while (*JP && *JP != '"') { if (*JP == '\\' && JP[1]) JP++; if (n + 1 < cap) buf[n++] = *JP; JP++; }
    if (*JP != '"') { JBAD = 1; return 0; } JP++; buf[n] = 0; return 1;
}
static int JDEP;
static int jterm(void) {
    jws(); char name[4096];
    if (JDEP >= MAXDEPTH) { JBAD = 1; return mkvar(0); }
    if (*JP == '"') { if (!jstr(name, sizeof name) || name[0] != '?') { JBAD = 1; return mkvar(0); }
        int v = atoi(name + 1); for (int i = 0; i < JVN; i++) if (JVNAME[i] == v) return mkvar(JVMAP[i]);
        if (JVN >= MAXV) { JBAD = 1; return mkvar(0); } JVNAME[JVN] = v; JVMAP[JVN] = JVN; JVN++; return mkvar(JVN - 1); }
    if (*JP != '[') { JBAD = 1; return mkvar(0); } JP++;
    if (!jstr(name, sizeof name)) return mkvar(0);
    int a[MAXARITY], n = 0; jws();
    JDEP++; while (*JP == ',') { JP++; if (n == MAXARITY) { JBAD = 1; JDEP--; return mkvar(0); } a[n++] = jterm(); jws(); } JDEP--;
    if (*JP != ']') { JBAD = 1; return mkvar(0); } JP++;
    if (!strcmp(name, "=") && n == 2) { if (EQ < 0) EQ = sym_of("=", 2); return mk(EQ, 2, a); }
    return mk(sym_of(name, n), n, a);
}
static void load_lemmas(const char *path) {
    char *b = readall(path); if (!b) return;
    for (char *line = b; line && *line;) {
        char *nl = strchr(line, '\n'); if (nl) *nl = 0;
        char *tab = strchr(line, '\t');
        if (tab) {
            *tab = 0; JP = line; JBAD = 0; JVN = 0; char sg[1024]; int at[1024], n = 0;
            jws(); if (*JP == '[') JP++; else JBAD = 1;
            while (!JBAD) {
                jws(); if (*JP == ']') { JP++; break; } if (*JP == ',') { JP++; continue; }
                if (*JP != '[') { JBAD = 1; break; } JP++; jws();
                int sgn = !strncmp(JP, "true", 4); if (sgn) JP += 4; else if (!strncmp(JP, "false", 5)) JP += 5; else { JBAD = 1; break; }
                jws(); if (*JP != ',') { JBAD = 1; break; } JP++;
                int t = jterm(); jws(); if (*JP != ']') { JBAD = 1; break; } JP++;
                if (n < 1024) { sg[n] = (char)sgn; at[n] = t; n++; }
            }
            if (!JBAD && n > 0) {
                GROW(LEMPROOF, NLEM, CLEM); LEMPROOF[NLEM] = strdup(tab + 1);
                int c = new_clause(n, sg, at, JVN, R_LEMMA, -1, -1, 0, 0, 0, 0, NULL, 0); C[c].name = NLEM++;
                GROW(INPUTS, NINPUTS, CINPUTS); INPUTS[NINPUTS++] = c;
            }
        }
        line = nl ? nl + 1 : NULL;
    }
    free(b);
}

static signed char *PLAIN; static long CPLAIN;   /* per clause: 1 derived by plain inferences from problem clauses, 0 not, -1 unknown */
static int *PLSTK; static long CPLSTK;   /* explicit stack: derivations can be far deeper than the C stack */
static void plain_room(int c) {
    if (c < CPLAIN) return;
    long nc = CPLAIN ? CPLAIN : 1 << 16; while (nc <= c) nc *= 2;
    PLAIN = xrealloc(PLAIN, nc); memset(PLAIN + CPLAIN, -1, nc - CPLAIN); CPLAIN = nc;
}
static int plain_base(int c) {   /* 1 or 0 when the rule decides it, -1 when the parents do */
    int r = C[c].rule;
    return r == R_INPUT ? 1 : (r == R_LEMMA || r == R_DEFINE || r == R_COMP || r == R_SPLITDEF || r == R_FUNDEF) ? 0 : -1;
}
static int plain_deriv(int c) {
    if (c < 0) return 1;
    plain_room(c);
    if (PLAIN[c] >= 0) return PLAIN[c];
    long sp = 0;
    if (CPLSTK < 1) { CPLSTK = 1024; PLSTK = xrealloc(PLSTK, CPLSTK * sizeof(int)); }
    PLSTK[sp++] = c;
    while (sp) {
        int x = PLSTK[sp - 1];
        if (PLAIN[x] >= 0) { sp--; continue; }
        int v = plain_base(x);
        if (v >= 0) { PLAIN[x] = (signed char)v; sp--; continue; }
        int ps[2] = { C[x].p1, C[x].p2 }, wait = 0;
        for (int i = 0; i < 2; i++) {
            int q = ps[i]; if (q < 0) continue;
            plain_room(q);
            if (PLAIN[q] < 0) {   /* parents are older than their child: no cycles */
                if (sp == CPLSTK) { CPLSTK *= 2; PLSTK = xrealloc(PLSTK, CPLSTK * sizeof(int)); }
                PLSTK[sp++] = q; wait = 1;
            }
        }
        if (wait) continue;
        PLAIN[x] = (signed char)((ps[0] < 0 || PLAIN[ps[0]] == 1) && (ps[1] < 0 || PLAIN[ps[1]] == 1));
        sp--;
    }
    return PLAIN[c];
}
static int BACKON = 1; static long BSUB, BDEM;
/* backward simplification: the new active clause g removes active clauses it subsumes, and, when it is a
   unit equation, rewrites active clauses it applies to (the rewritten clause goes back to passive) */
static unsigned long long *BVIS; static long CBVIS; static unsigned long long BVSTAMP;   /* 64-bit: no wrap */
static int by_rule(int t, int g) {   /* some subterm of t rewrites by unit equation g (as add_demod files it) */
    if (ISVAR(t)) return 0;
    if (t >= CBVIS) { long nc = CBVIS ? CBVIS : 1 << 16; while (nc <= t) nc *= 2; BVIS = xrealloc(BVIS, nc * sizeof(*BVIS)); memset(BVIS + CBVIS, 0, (nc - CBVIS) * sizeof(*BVIS)); CBVIS = nc; }
    if (BVIS[t] == BVSTAMP) return 0; BVIS[t] = BVSTAMP;
    for (int i = 0; i < T[t].n; i++) if (by_rule(ARG(t, i), g)) return 1;
    int e = AT(g, 0), o = kbo(ARG(e, 0), ARG(e, 1));
    for (int d = 0; d < 2; d++) {
        if ((d == 0 && o == KLT) || (d == 1 && o == KGT)) continue;
        int l = ARG(e, d), r = ARG(e, 1 - d); if (ISVAR(l) || T[l].f != T[t].f) continue;
        int m = NTR; if (!match(l, t)) { undo_to(m); continue; }
        if (!all_bound(r)) { undo_to(m); continue; }
        int rr = minst(r); undo_to(m);
        if (kbo(t, rr) == KGT) return 1;
    }
    return 0;
}
static void backward(int g) {
    int unit_eq = C[g].n == 1 && SG(g, 0) && ISEQ(AT(g, 0));
    for (long i = 0; i < NACT; i++) {
        int a = ACT[i]; if (a == g || C[a].st != 2) continue;
        if (subsumes(g, a)) { C[a].st = 4; BSUB++; continue; }
        if (BREFL && C[g].n == 1 && !ISLAB(g, 0)) {   /* a literal of a that g contradicts goes (backward simplify-reflect) */
            int hit = 0;
            for (int k = 0; k < C[a].n && !hit; k++) {
                if (ISLAB(a, k)) continue;
                if (ISEQ(AT(g, 0)) ? (ISEQ(AT(a, k)) && (reflect_try(g * 2, SG(a, k), AT(a, k)) || reflect_try(g * 2 + 1, SG(a, k), AT(a, k))))
                                   : reflect_try(g * 2, SG(a, k), AT(a, k))) hit = 1;
            }
            if (hit) { C[a].st = 4; BDEM++; keep_now(a); if ((REFUTED >= 0 || HALT)) return; continue; }
        }
        if (!unit_eq) continue;
        /* only g's own rule can make a reducible now (a was simplified by all the others): a's terms are
           searched for an instance of g's rewriting side, each shared subterm once */
        int hit = 0; BVSTAMP++;
        for (int k = 0; k < C[a].n && !hit; k++) if (by_rule(AT(a, k), g)) hit = 1;
        if (!hit) continue;
        C[a].st = 4;
        BDEM++; keep_now(a);
        if ((REFUTED >= 0 || HALT)) return;
    }
    if (NACT > 64) { long j = 0; for (long i = 0; i < NACT; i++) if (C[ACT[i]].st == 2) ACT[j++] = ACT[i]; NACT = j; }
}
/* ---------------- splitting with names (AVATAR, read as definitions). A clause whose literals fall into
   parts that share no variable becomes a clause over names, one name per part (define and splitdef
   steps); each part comes back as ~P | part (comp step). Name literals are labels: they ride along in
   every inference and are never selected or ordered. A small DPLL over the clauses made only of labels
   picks which names hold; a clause whose labels that choice contradicts is frozen until the choice
   changes. When the label clauses have no model, the DPLL's refutation, written as resolution steps,
   ends the proof, and check_gen.py checks all of it. */
static int SPLITON = 1;
static int *PCL; static long NPCL, CPCL;
static int *FROZ; static long NFROZ, CFROZ;
static int MODEL_DIRTY, NAMECTR; static long NSPLITS, NSATCALLS, NSATBUDGET;
static int enabled(int c) {
    for (int i = 0; i < C[c].n; i++) if (ISLAB(c, i)) { int v = lab_var(c, i); if (SG(c, i) ? MODEL[v] : !MODEL[v]) return 0; }
    return 1;
}
static int all_labels(int c) { if (C[c].n == 0) return 0; for (int i = 0; i < C[c].n; i++) if (!ISLAB(c, i)) return 0; return 1; }
static void add_pcl(int c) { GROW(PCL, NPCL, CPCL); PCL[NPCL++] = c; MODEL_DIRTY = 1; }
static int sym_exists(const char *s) { for (int i = 0; i < NSY; i++) if (!strcmp(SY[i].name, s)) return 1; return 0; }
static int new_name(int defc) {
    char buf[64]; do snprintf(buf, sizeof buf, "zsp%d", NAMECTR++); while (sym_exists(buf));
    if (NNM == CNM) { CNM = CNM ? CNM * 2 : 256; NMSYM = xrealloc(NMSYM, CNM * sizeof(int)); NMDEF = xrealloc(NMDEF, CNM * sizeof(int));
        NMCOMPP = xrealloc(NMCOMPP, CNM * sizeof(int)); NMCOMPN = xrealloc(NMCOMPN, CNM * sizeof(int)); MODEL = xrealloc(MODEL, CNM); PHASE = xrealloc(PHASE, CNM); ASG = xrealloc(ASG, CNM); }
    int v = NNM++; int f = sym_of(buf, 0); SY[f].nm = v; NMSYM[v] = f; NMDEF[v] = defc; NMCOMPP[v] = NMCOMPN[v] = -1; MODEL[v] = 0; PHASE[v] = 0; ASG[v] = -1;
    C[defc].name = v; return v;
}
static int name_atom(int v) { return mk(NMSYM[v], 0, NULL); }
/* ---------------- Twee's goal transformation (Vampire's --tgt ground): each compound ground subterm t of a
   negated conjecture gets a fresh constant c and the definition c = t, and the conjecture is folded bottom
   up, one superposition by a definition per subterm, so it ends up over the new constants alone. Under KBO
   each definition orients t -> c, which turns completion toward the goal's own terms. Defining a fresh
   symbol is a conservative extension (check_gen.py's rule fundef). */
static int TGT; static int *TGTDEF; static long CTGT;   /* per term: its definition clause, or -1 */
static int TGTCUR;   /* the conjecture clause as folded so far */
static int tgt_def(int t) {
    if (t >= CTGT) { long nc = CTGT ? CTGT : 1 << 12; while (nc <= t) nc *= 2; TGTDEF = xrealloc(TGTDEF, nc * sizeof(int)); for (long i = CTGT; i < nc; i++) TGTDEF[i] = -1; CTGT = nc; }
    if (TGTDEF[t] >= 0) return TGTDEF[t];
    static int ctr; char buf[64]; do snprintf(buf, sizeof buf, "sF%d", ctr++); while (sym_exists(buf));
    /* --tgt 2: a subterm with variables gets sF(X1..Xk) over its distinct variables (Vampire's tgt=full) */
    int xs[MAXV], k = 0, nv = 0;
    if (!T[t].gr) { int *vv, n; vvec(t, &vv, &n); for (int q = 0; q < n && k < MAXARITY; q++) { xs[k++] = mkvar(vv[2 * q]); if (vv[2 * q] + 1 > nv) nv = vv[2 * q] + 1; } }
    int f = sym_of(buf, k); if (EQ < 0) EQ = sym_of("=", 2);
    if (TGT == 2) SY[f].tg = 1;
    int a2[2] = { mk(f, k, xs), t }; char sg = 1; int at = mk(EQ, 2, a2);
    int d = new_clause(1, &sg, &at, nv, R_FUNDEF, -1, -1, 0, 0, 0, 0, NULL, 0); C[d].name = f;
    TGTDEF[t] = d; return d;
}
static int sub_at(int t, const int *p, int n) { for (int i = 0; i < n; i++) t = ARG(t, p[i]); return t; }
static int put_at(int t, const int *p, int n, int x) {
    if (!n) return x;
    int a[MAXARITY]; for (int i = 0; i < T[t].n; i++) a[i] = ARG(t, i);
    a[p[0]] = put_at(a[p[0]], p + 1, n - 1, x); return mk(T[t].f, T[t].n, a);
}
static void tgt_fold(int li, const int *p, int n, int d) {   /* one superposition: definition d, right to left, at p in literal li */
    int c = TGTCUR, m = C[c].n; char *sg = xmalloc(m); int *at = xmalloc(m * sizeof(int));
    for (int k = 0; k < m; k++) { sg[k] = SG(c, k); at[k] = AT(c, k); }
    at[li] = put_at(at[li], p, n, ARG(AT(d, 0), 0));
    TGTCUR = new_clause(m, sg, at, C[c].nv, R_SUP, d, c, 0, li, 1, 0, p, n);
    free(sg); free(at);
}
static void tgt_walk(int li, int *p, int n) {
    int t = sub_at(AT(TGTCUR, li), p, n);
    if (ISVAR(t) || n >= 250) return;
    for (int i = 0; i < T[t].n; i++) { p[n] = i; tgt_walk(li, p, n + 1); }
    if (n == 0) return;   /* the atom itself stays */
    t = sub_at(AT(TGTCUR, li), p, n);
    if (T[t].n == 0) return;
    if (!T[t].gr) {   /* --tgt 2 only, and only a term heavier than a symbol over its own variables */
        if (TGT != 2) return;
        int *vv, nvv; vvec(t, &vv, &nvv); int allv = 1;
        for (int i = 0; i < T[t].n && allv; i++) if (!ISVAR(ARG(t, i))) allv = 0;
        if (allv && nvv == T[t].n) return;   /* f(X, Y, ...) over distinct variables: nothing to name */
        if (nvv > MAXARITY) return;
    }
    tgt_fold(li, p, n, tgt_def(t));
}
static void tgt_apply(void) {
    long n0 = NINPUTS;
    for (long i = 0; i < n0; i++) {
        int c = INPUTS[i]; if (!C[c].goal) continue;
        TGTCUR = c; int p[256];
        for (int li = 0; li < C[c].n; li++) tgt_walk(li, p, 0);
        INPUTS[i] = TGTCUR;
    }
    for (long t = 0; t < CTGT; t++) if (TGTDEF[t] >= 0) { GROW(INPUTS, NINPUTS, CINPUTS); INPUTS[NINPUTS++] = TGTDEF[t]; }
}

/* ---------------- --unfold: equational definitions unfolded before search, as E's preprocessing does. A unit
   f(X1..Xn) = t (n >= 1, the Xi distinct, f not in t, t's variables among the Xi, t at most 20 heavier in E's
   standard weight) rewrites every other input clause, left to right, as superposition steps, and then leaves
   the clause set; the next definition is looked for in what is left. A step that would make a literal heavier
   than twice its input weight plus 2000 puts the definition back and ends unfolding. */
static void ac_detect(long nprob) {
    int *cm = xmalloc((NSY + 1) * sizeof(int)), *as = xmalloc((NSY + 1) * sizeof(int)); memset(cm, 0, (NSY + 1) * sizeof(int)); memset(as, 0, (NSY + 1) * sizeof(int));
    for (long i = 0; i < nprob; i++) {   /* cm[f], as[f]: 1 + the input clause that says so */
        int c = INPUTS[i]; if (C[c].n != 1 || !SG(c, 0) || !ISEQ(AT(c, 0))) continue;
        int l = ARG(AT(c, 0), 0), r = ARG(AT(c, 0), 1), f;
        if (is_comm(l, r, &f) && !cm[f]) cm[f] = c + 1;
        if ((is_assoc(l, r, &f) || is_assoc(r, l, &f)) && !as[f]) as[f] = c + 1;
    }
    CACF = NSY; ACF = xmalloc((NSY + 1) * sizeof(int)); memset(ACF, 0, (NSY + 1) * sizeof(int));
    for (int f = 0; f < NSY; f++) if (cm[f] && as[f] && NACAX + 2 <= 512) { ACF[f] = 1; NACSYM++; ACAX[NACAX++] = cm[f] - 1; ACAX[NACAX++] = as[f] - 1; }
    free(cm); free(as);
}
static int UNFOLD; static long UNFOLDN;
/* E's standard weight of t (2 per function symbol, 1 per variable), but stopping once it passes cap, so a shared
   term that is exponentially large as a tree costs at most cap steps */
static int std_w_cap(int t, int cap) { if (ISVAR(t)) return 1; int w = 2; for (int i = 0; i < T[t].n && w <= cap; i++) w += std_w_cap(ARG(t, i), cap - w); return w; }
static int has_sym(int t, int f) { if (ISVAR(t)) return 0; if (T[t].f == f) return 1; if (T[t].gr && T[t].n == 0) return 0; for (int i = 0; i < T[t].n; i++) if (has_sym(ARG(t, i), f)) return 1; return 0; }
/* whether a shared term holds f, cached per term for the definition at hand (HFSTAMP), so a term that
   unfolding makes exponentially large as a tree is still walked once as a graph */
static unsigned *HFS; static char *HFV; static long CHF; static unsigned HFSTAMP;
static int hasf(int t, int f) {
    if (ISVAR(t)) return 0;
    if (t >= CHF) { long nc = CHF ? CHF : 1 << 16; while (nc <= t) nc *= 2; HFS = xrealloc(HFS, nc * sizeof(unsigned)); HFV = xrealloc(HFV, nc); memset(HFS + CHF, 0, (nc - CHF) * sizeof(unsigned)); CHF = nc; }
    if (HFS[t] == HFSTAMP) return HFV[t];
    int r = T[t].f == f; for (int i = 0; i < T[t].n && !r; i++) r = hasf(ARG(t, i), f);
    if (t >= CHF) return r;   /* a recursive call grew nothing past t, but stay safe */
    HFS[t] = HFSTAMP; HFV[t] = (char)r; return r;
}
static int find_sym(int t, int f, int *path, int depth) {   /* an occurrence of f in t, innermost first: its depth, or -1 */
    if (ISVAR(t) || depth >= 250 || !hasf(t, f)) return -1;
    for (int i = 0; i < T[t].n; i++) { if (!hasf(ARG(t, i), f)) continue; path[depth] = i; int r = find_sym(ARG(t, i), f, path, depth + 1); if (r >= 0) return r; }
    return T[t].f == f ? depth : -1;
}
static int def_side(int c) {   /* the side of unit c that is f(distinct variables) defined by the other side, or -1 */
    if (C[c].n != 1 || !SG(c, 0) || !ISEQ(AT(c, 0))) return -1;
    for (int d = 0; d < 2; d++) {
        int l = ARG(AT(c, 0), d), r = ARG(AT(c, 0), 1 - d);
        if (ISVAR(l) || T[l].n == 0 || T[l].f == EQ) continue;
        int ok = 1; for (int i = 0; i < T[l].n && ok; i++) { int x = ARG(l, i); if (!ISVAR(x)) ok = 0; for (int j = 0; j < i && ok; j++) if (ARG(l, j) == x) ok = 0; }
        /* weight first, with a cap, so the walks below see a tree of at most cap nodes */
        if (!ok || std_w_cap(r, 2 + T[l].n + 21) - (2 + T[l].n) > 20) continue;
        if (has_sym(r, T[l].f)) continue;
        int *vv, nv; if (!T[r].gr && !ISVAR(r)) { vvec(r, &vv, &nv); for (int q = 0; q < nv && ok; q++) { int x = mkvar(vv[2 * q]), in = 0; for (int i = 0; i < T[l].n; i++) if (ARG(l, i) == x) in = 1; ok = in; } }
        else if (ISVAR(r)) { int in = 0; for (int i = 0; i < T[l].n; i++) if (ARG(l, i) == r) in = 1; ok = in; }
        if (!ok) continue;
        return d;
    }
    return -1;
}
static void unfold_apply(void) {
    for (int round = 0; round < 1000; round++) {
        long di = -1; int side = -1;
        for (long i = 0; i < NINPUTS && di < 0; i++) { int c = INPUTS[i]; if (C[c].goal) continue; int d = def_side(c); if (d >= 0) { di = i; side = d; } }
        if (di < 0) return;
        int dc = INPUTS[di], l = ARG(AT(dc, 0), side), r = ARG(AT(dc, 0), 1 - side), f = T[l].f; HFSTAMP++;
        INPUTS[di] = INPUTS[--NINPUTS]; UNFOLDN++;
        for (long i = 0; i < NINPUTS; i++) {
            int c = INPUTS[i], path[256];
            for (int k = 0; k < C[c].n; k++) {
                for (int guard = 0; guard < 100000; guard++) {
                    if ((guard & 63) == 0) halt_check(); if (HALT) return;   /* out of time: what is unfolded so far stays (each step is checked) */
                    int len = find_sym(AT(c, k), f, path, 0); if (len < 0) break;
                    int t = sub_at(AT(c, k), path, len), m = NTR;
                    if (!match(l, t)) { undo_to(m); break; }
                    int rr = minst(r); undo_to(m);
                    /* a definition that repeats a variable can double a term at each step: past the cap the
                       definition goes back into the clause set and unfolding stops, so nothing is lost */
                    int na = put_at(AT(c, k), path, len, rr), cap = 2 * std_w_cap(AT(c, k), 1 << 20) + 2000;
                    if (std_w_cap(na, cap) > cap) { INPUTS[i] = c; INPUTS[NINPUTS++] = dc; UNFOLDN--; return; }
                    NN = 0; for (int j = 0; j < C[c].n; j++) push_lit(SG(c, j), j == k ? na : AT(c, j));
                    int nc = finish_keep(R_SUP, dc, c, 0, k, side, 0, path, len, C[c].nv); if (nc < 0) break; GENERATED--;
                    if (C[nc].n != C[c].n) { c = nc; k = -1; break; }   /* a literal merged: start the clause over */
                    c = nc;
                }
                if (k < 0) { k = -1; continue; }
            }
            INPUTS[i] = c;
        }
    }
}

/* the name literal for a part (sg/at, n literals, nv variables): 2*v+1 for P, 2*v for ~P (the complement
   of a ground unit already named) */
static int part_name(int n, const char *sg, const int *at, int nv) {
    int ground = 1; for (int i = 0; i < n; i++) ground &= T[at[i]].gr;
    if (n == 1 && ground) {
        for (int v = 0; v < NNM; v++) { int d = NMDEF[v]; if (C[d].n == 1 && AT(d, 0) == at[0]) return 2 * v + (SG(d, 0) == sg[0]); }
    }
    int tmp = new_clause(n, sg, at, nv, R_DEFINE, -1, -1, 0, 0, 0, 0, NULL, 0);
    for (int v = 0; v < NNM; v++) { int d = NMDEF[v]; if (C[d].n == n && C[d].w == C[tmp].w && C[d].mask == C[tmp].mask && variant(d, tmp)) return 2 * v + 1; }
    return 2 * new_name(tmp) + 1;
}
static void make_comp(int code) {
    int v = code / 2, pos = code & 1, d = NMDEF[v];
    if ((pos ? NMCOMPP[v] : NMCOMPN[v]) >= 0) return;
    char sg[1024]; int at[1024], n = 0;
    if (pos) { sg[n] = 0; at[n++] = name_atom(v); for (int i = 0; i < C[d].n && n < 1024; i++) { sg[n] = SG(d, i); at[n++] = AT(d, i); } }
    else { sg[n] = 1; at[n++] = name_atom(v); sg[n] = !SG(d, 0); at[n++] = AT(d, 0); }
    int c = new_clause(n, sg, at, C[d].nv, R_COMP, d, -1, 0, 0, 0, 0, NULL, 0); C[c].name = v;
    if (pos) NMCOMPP[v] = c; else NMCOMPN[v] = c;
    keep_now(c);
}
static void lit_vars(int t, uint64_t *m) { if (ISVAR(t)) { int v = VNO(t); m[(v >> 6) & 7] |= 1ULL << (v & 63); return; } if (T[t].gr) return; for (int i = 0; i < T[t].n; i++) lit_vars(ARG(t, i), m); }
static int try_split(int g) {   /* 1: g was split and is gone */
    int n = C[g].n; if (!SPLITON || n < 2 || n > 64) return 0;
    int par[64]; uint64_t vm[64][8]; memset(vm, 0, sizeof vm);
    for (int i = 0; i < n; i++) { par[i] = ISLAB(g, i) ? -1 : i; if (par[i] >= 0) lit_vars(AT(g, i), vm[i]); }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        if (par[i] < 0 || par[j] < 0) continue; int share = 0; for (int k = 0; k < 8; k++) share |= (vm[i][k] & vm[j][k]) != 0;
        if (!share) continue; int a = par[i], b = par[j]; if (a == b) continue;
        for (int k = 0; k < n; k++) if (par[k] == b) par[k] = a;   /* merge, and keep each part's mask */
        for (int k = 0; k < 8; k++) { vm[i][k] |= vm[j][k]; }
        for (int k = 0; k < n; k++) if (par[k] == a) for (int q = 0; q < 8; q++) vm[k][q] |= vm[i][q];
    }
    int roots[64], nr = 0; for (int i = 0; i < n; i++) if (par[i] == i) roots[nr++] = i;
    if (nr < 2) return 0;
    /* parts: labels one each (they stay), then one part per root (it goes to its name) */
    int data[1 + 64 + 1 + 128], np = 0, partof[64], repl[128];
    for (int i = 0; i < n; i++) if (par[i] < 0) { partof[i] = np; repl[np++] = -1; }
    int codes[64];
    for (int r = 0; r < nr; r++) {
        char sg[64]; int at[64], k = 0;
        for (int i = 0; i < n; i++) if (par[i] == roots[r]) { partof[i] = np; sg[k] = SG(g, i); at[k++] = AT(g, i); }
        codes[r] = part_name(k, sg, at, C[g].nv); repl[np++] = codes[r];
    }
    int dl = 0; data[dl++] = n; for (int i = 0; i < n; i++) data[dl++] = partof[i]; data[dl++] = np; for (int p = 0; p < np; p++) data[dl++] = repl[p];
    char sg[128]; int at[128], k = 0;
    for (int i = 0; i < n; i++) if (par[i] < 0) { sg[k] = SG(g, i); at[k++] = AT(g, i); }
    for (int r = 0; r < nr; r++) { int dup = 0; int a = name_atom(codes[r] / 2), s1 = codes[r] & 1;
        for (int q = 0; q < k; q++) if (at[q] == a && sg[q] == s1) dup = 1; if (!dup) { sg[k] = (char)s1; at[k++] = a; } }
    int sd = new_clause(k, sg, at, 0, R_SPLITDEF, g, -1, 0, 0, 0, 0, data, dl);
    NSPLITS++; GENERATED++;
    keep_now(sd);
    for (int r = 0; r < nr; r++) make_comp(codes[r]);
    return 1;
}
/* DPLL over the label clauses: -1 a model (in MODEL), -2 over budget, else a label clause false under
   the current assignment, derived by resolution when it is not one of the clauses */
static long SATWORK;
static int lval(int c, int i) { int v = lab_var(c, i); if (ASG[v] < 0) return -1; return SG(c, i) ? ASG[v] : !ASG[v]; }
static int dpll(void) {
    int unit = -1, ulit = -1, open = -1;
    SATWORK += NPCL; if (SATWORK > 40000000) return -2;
    for (long q = 0; q < NPCL; q++) {
        int c = PCL[q], sat = 0, nun = 0, last = -1;
        for (int i = 0; i < C[c].n; i++) { int lv = lval(c, i); if (lv == 1) { sat = 1; break; } if (lv < 0) { nun++; last = i; } }
        if (sat) continue;
        if (nun == 0) return c;
        if (nun == 1 && unit < 0) { unit = c; ulit = last; }
        if (open < 0) open = c;
    }
    if (unit < 0 && open < 0) { for (int v = 0; v < NNM; v++) MODEL[v] = ASG[v] < 0 ? PHASE[v] : ASG[v]; return -1; }
    int c = unit, i = ulit;
    if (c < 0) {   /* a decision: make a literal of the first open clause true, one the last model agreed with if any */
        c = open; i = -1;
        for (int q = 0; q < C[c].n; q++) if (lval(c, q) < 0) { if (i < 0) i = q; if ((SG(c, q) ? 1 : 0) == PHASE[lab_var(c, q)]) { i = q; break; } }
    }
    int v = lab_var(c, i), first = SG(c, i) ? 1 : 0, r[2] = {-1, -1}, ri[2] = {-1, -1};
    for (int t = 0; t < 2; t++) {
        int val = t ? !first : first;
        ASG[v] = (signed char)val; int x = dpll(); ASG[v] = -1;
        if (x < 0) return x;
        int idx = -1; for (int q = 0; q < C[x].n; q++) if (lab_var(x, q) == v) idx = q;
        if (idx < 0) return x;   /* false whatever v is */
        r[val] = x; ri[val] = idx;
    }
    NN = 0;
    for (int q = 0; q < C[r[0]].n; q++) if (q != ri[0]) push_lit(SG(r[0], q), AT(r[0], q));
    for (int q = 0; q < C[r[1]].n; q++) if (q != ri[1]) push_lit(SG(r[1], q), AT(r[1], q));
    int nc = finish(R_RES, r[0], r[1], ri[0], ri[1], 0, 0, NULL, 0);
    if (nc < 0) return -2;
    if (C[nc].n) { GROW(PCL, NPCL, CPCL); PCL[NPCL++] = nc; }   /* learned */
    return nc;
}
/* CDCL over the label clauses (the default; --olddpll keeps the DPLL above): two watched literals per
   clause, first-UIP learning, phase saving, and the DPLL's own decisions. Each learned clause is the chain of
   binary resolution steps that derives it (finish R_RES), so a refutation is checked step by step exactly as
   the DPLL's was. The watches and learned clauses persist from one call to the next; each call starts from an
   empty assignment and reaches a model close to the last one through the saved phases. */
static int SATOLD;
typedef struct { int c, w0, w1; } scl;
static scl *SC; static long NSC, CSC;
static int **SW; static int *NSW, *CSW;
static int *SUNIT; static long NSUNIT, CSUNIT;
static long PATT;
static int SVC; static int *SLEV, *SREAS, *SPOS, *STRAIL, *SOCCV; static char *SOCC; static double *SACT; static double SINC = 1;
static long STN, SQH, NSOCC, CSOCC, DPTR; static int SDL;
static void s_vars(void) {
    if (NNM <= SVC) return;
    int nc = SVC ? SVC : 256; while (nc < NNM) nc *= 2;
    SLEV = xrealloc(SLEV, nc * sizeof(int)); SREAS = xrealloc(SREAS, nc * sizeof(int)); SPOS = xrealloc(SPOS, nc * sizeof(int));
    STRAIL = xrealloc(STRAIL, nc * sizeof(int)); SACT = xrealloc(SACT, nc * sizeof(double)); SOCC = xrealloc(SOCC, nc);
    SW = xrealloc(SW, 2 * nc * sizeof(int *)); NSW = xrealloc(NSW, 2 * nc * sizeof(int)); CSW = xrealloc(CSW, 2 * nc * sizeof(int));
    for (int v = SVC; v < nc; v++) { SACT[v] = 0; SOCC[v] = 0; SW[2 * v] = SW[2 * v + 1] = NULL; NSW[2 * v] = NSW[2 * v + 1] = CSW[2 * v] = CSW[2 * v + 1] = 0; }
    SVC = nc;
}
static int slit(int c, int i) { return 2 * lab_var(c, i) + (SG(c, i) ? 1 : 0); }
static int slv(int l) { int a = ASG[l >> 1]; return a < 0 ? -1 : a == (l & 1); }
static void s_watch(int l, int k) { if (NSW[l] == CSW[l]) { CSW[l] = CSW[l] ? 2 * CSW[l] : 4; SW[l] = xrealloc(SW[l], CSW[l] * sizeof(int)); } SW[l][NSW[l]++] = k; }
static void s_occ(int v) { if (!SOCC[v]) { SOCC[v] = 1; GROW(SOCCV, NSOCC, CSOCC); SOCCV[NSOCC++] = v; } }
static void s_attach(int c) {   /* a label clause enters the solver */
    int n = C[c].n;
    if (n == 0) { REFUTED = c; return; }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if ((slit(c, i) ^ slit(c, j)) == 1) return;   /* both signs of a name: always true */
    for (int i = 0; i < n; i++) s_occ(lab_var(c, i));
    if (n == 1) { GROW(SUNIT, NSUNIT, CSUNIT); SUNIT[NSUNIT++] = c; return; }
    GROW(SC, NSC, CSC); SC[NSC] = (scl){ c, 0, 1 }; s_watch(slit(c, 0), NSC); s_watch(slit(c, 1), NSC); NSC++;
}
static void s_assign(int l, int reason) { int v = l >> 1; ASG[v] = (signed char)(l & 1); SLEV[v] = SDL; SREAS[v] = reason; SPOS[v] = STN; STRAIL[STN++] = l; }
static void s_cancel(int lev) {   /* back to decision level lev */
    long keep = STN;
    while (keep > 0 && SLEV[STRAIL[keep - 1] >> 1] > lev) { int v = STRAIL[keep - 1] >> 1; PHASE[v] = (char)ASG[v]; ASG[v] = -1; keep--; }
    STN = keep; if (SQH > STN) SQH = STN; SDL = lev; DPTR = 0;
}
/* the SAT work budget per call, and --limit: every scan below is charged, and the time limit is looked at
   every 4096 units, so one call stops near the limit whatever the label clauses are */
static long SLASTCK;
static int s_over(void) {
    if (SATWORK > 40000000) return 1;
    if (SATWORK - SLASTCK >= 4096) { SLASTCK = SATWORK; halt_check(); }
    return HALT;
}
static int s_prop(void) {   /* -1 no conflict, -2 over budget, else the false label clause */
    while (SQH < STN) {
        int fl = STRAIL[SQH++] ^ 1;   /* this literal just became false */
        int *ws = SW[fl]; long n = NSW[fl], i = 0, j = 0;
        SATWORK += n + 1; if (s_over()) return -2;
        while (i < n) {
            int k = ws[i++]; scl *s = &SC[k]; int c = s->c;
            if (slit(c, s->w0) == fl) { int t = s->w0; s->w0 = s->w1; s->w1 = t; }   /* w1 is the false one */
            int other = slit(c, s->w0);
            if (slv(other) == 1) { ws[j++] = k; continue; }
            int found = -1;
            for (int q = 0; q < C[c].n; q++) if (q != s->w0 && q != s->w1 && slv(slit(c, q)) != 0) { found = q; break; }
            if (found >= 0) { s->w1 = found; s_watch(slit(c, found), k); ws = SW[fl]; continue; }
            ws[j++] = k;
            if (slv(other) == 0) { while (i < n) ws[j++] = ws[i++]; NSW[fl] = j; return c; }
            s_assign(other, c);
        }
        NSW[fl] = j;
    }
    return -1;
}
/* resolve cur with the reason of its latest literal at level lev (any level when lev < 0) */
static int s_resolve_latest(int cur, int lev) {
    int bi = -1, bp = -1;
    SATWORK += C[cur].n + 1; if (s_over()) return -2;
    for (int q = 0; q < C[cur].n; q++) { int v = lab_var(cur, q); if ((lev < 0 || SLEV[v] == lev) && SPOS[v] > bp) { bp = SPOS[v]; bi = q; } }
    int v = lab_var(cur, bi), r = SREAS[v]; if (r < 0) return -2;
    int ri = -1; for (int q = 0; q < C[r].n; q++) if (lab_var(r, q) == v) ri = q;
    NN = 0;
    for (int q = 0; q < C[cur].n; q++) if (q != bi) push_lit(SG(cur, q), AT(cur, q));
    for (int q = 0; q < C[r].n; q++) if (q != ri) push_lit(SG(r, q), AT(r, q));
    int nc = finish(R_RES, cur, r, bi, ri, 0, 0, NULL, 0);
    return nc < 0 ? -2 : nc;
}
static int s_refute(int confl) {   /* a conflict at level 0: resolve down to the empty clause */
    int cur = confl;
    while (C[cur].n > 0) { cur = s_resolve_latest(cur, -1); if (cur < 0) return -2; }
    REFUTED = cur; return cur;
}
static int cdcl(void) {   /* -1 a model (in MODEL), -2 over budget, else the empty clause */
    s_vars();
    for (int v = 0; v < NNM; v++) ASG[v] = -1;
    STN = SQH = 0; SDL = 0; DPTR = 0; SLASTCK = SATWORK;
    while (PATT < NPCL) { s_attach(PCL[PATT++]); if (REFUTED >= 0) return REFUTED; }
    for (long u = 0; u < NSUNIT; u++) {
        int c = SUNIT[u], l = slit(c, 0), val = slv(l);
        if (val == 1) continue;
        if (val == 0) return s_refute(c);
        s_assign(l, c);
    }
    for (;;) {
        int confl = s_prop();
        if (confl == -2) return -2;
        if (confl >= 0) {
            if (SDL == 0) return s_refute(confl);
            int cur = confl;
            for (;;) {   /* first UIP: one literal of the current level left */
                int cnt = 0; for (int q = 0; q < C[cur].n; q++) if (SLEV[lab_var(cur, q)] == SDL) cnt++;
                if (cnt <= 1) break;
                cur = s_resolve_latest(cur, SDL); if (cur < 0) return -2;
            }
            int n = C[cur].n, ui = -1, bl = 0, bi = -1;
            for (int q = 0; q < n; q++) { int v = lab_var(cur, q); SACT[v] += SINC; if (SLEV[v] == SDL) ui = q; else if (SLEV[v] >= bl) { bl = SLEV[v]; bi = q; } }
            SINC *= 1.05; if (SINC > 1e100) { for (int v = 0; v < SVC; v++) SACT[v] *= 1e-100; SINC *= 1e-100; }
            if (ui < 0) return -2;
            GROW(PCL, NPCL, CPCL); PCL[NPCL++] = cur; PATT = NPCL;   /* learned */
            s_cancel(n == 1 ? 0 : bl);
            if (n == 1) { GROW(SUNIT, NSUNIT, CSUNIT); SUNIT[NSUNIT++] = cur; }
            else { GROW(SC, NSC, CSC); SC[NSC] = (scl){ cur, ui, bi }; s_watch(slit(cur, ui), NSC); s_watch(slit(cur, bi), NSC); NSC++; }
            s_assign(slit(cur, ui), cur);
            continue;
        }
        /* a decision as the DPLL made it, so the names chosen (and so the clauses kept active) stay the same:
           in the first label clause not yet true, make true a literal that agrees with the last model if one does,
           else the first open one. The scan restarts after a backjump, which can make a clause false again. */
        int dc = -1, di = -1;
        for (; DPTR < NPCL && dc < 0; DPTR++) {
            int c = PCL[DPTR], sat = 0, op = -1, pref = -1;
            SATWORK += C[c].n + 1; if (s_over()) return -2;
            for (int q = 0; q < C[c].n && !sat; q++) { int l = slit(c, q), x = slv(l); if (x == 1) sat = 1; else if (x < 0) { if (op < 0) op = q; if (pref < 0 && (l & 1) == PHASE[l >> 1]) pref = q; } }
            if (!sat && op >= 0) { dc = c; di = pref >= 0 ? pref : op; break; }
        }
        if (dc < 0) { for (int v = 0; v < NNM; v++) MODEL[v] = ASG[v] < 0 ? PHASE[v] : ASG[v]; return -1; }
        SDL++; s_assign(slit(dc, di), -1);
    }
}
static void sat_update(void) {
    MODEL_DIRTY = 0; NSATCALLS++;
    for (int v = 0; v < NNM; v++) ASG[v] = -1;
    SATWORK = 0; int r = SATOLD ? dpll() : cdcl();
    if (r == -2) { NSATBUDGET++; return; }   /* keep the last choice: still sound, possibly incomplete */
    if (r >= 0) { if (C[r].n == 0) REFUTED = r; return; }
    for (int v = 0; v < NNM; v++) PHASE[v] = MODEL[v];
    for (long i = 0; i < NACT; i++) { int a = ACT[i]; if (C[a].st == 2 && !enabled(a)) { C[a].st = 5; GROW(FROZ, NFROZ, CFROZ); FROZ[NFROZ++] = a; } }
    long j = 0;
    for (long i = 0; i < NFROZ; i++) {
        int a = FROZ[i]; if (C[a].st != 5) continue;
        if (enabled(a)) { C[a].st = 1; push_passive(a); }
        else FROZ[j++] = a;
    }
    NFROZ = j;
}
/* --urr: unit-resulting resolution. A clause of up to 8 literals resolved with active unit clauses on all
   but one of its literals (predicate literals only) gives that literal as a unit; written as a chain of
   binary resolution steps, so the checker checks each. A new unit tries again the clauses it can resolve with. */
static int URR; static long URRN, URRBUD;
static int PRESAT;   /* --presat: E's presaturation interreduction. The input clauses are first taken through the queues with
                        simplification only (no generating inference), then put back in the order E's reset uses: positive
                        orientable units (predicate atoms count), unorientable positive units, negative units, the rest,
                        each group in the order it was processed. Their ages, and so the age queue, follow that order. */
static int UORD;   /* --uord: input clauses enter the queues in E's Uniqweight order (lightest first), so their ages and ties follow E's, not the file's */
/* --ecanon: E's preprocessing order (ClauseSetCanonize): literals of each input clause sorted by E's
   EqnStructWeightLexCompare after EqnCanonize, then the input clauses by ClauseStructWeightLexCompare, which decides
   between input clauses of equal Uniqweight. -1 stands for $true; E's variable codes fall with first occurrence, so an
   earlier variable is lexically greater, and every variable is less than every symbol. */
static int ECANON;
static long e_sw(int t) { if (t < 0) return 2; if (ISVAR(t)) return 1; long w = 2; for (int i = 0; i < T[t].n; i++) w += e_sw(ARG(t, i)); return w; }
static long e_tswc(int a, int b) {   /* TermStructWeightCompare */
    if (a < 0) return b < 0 ? 0 : -1; if (b < 0) return 1;
    long r = e_sw(a) - e_sw(b); if (r) return r;
    if (ISVAR(a)) return 0;
    r = T[a].n - T[b].n; if (r) return r;
    for (int i = 0; i < T[a].n; i++) if ((r = e_tswc(ARG(a, i), ARG(b, i)))) return r;
    return 0;
}
static long e_code(int t) { return t < 0 ? 1 : ISVAR(t) ? -2L * (VNO(t) + 1) : 1000L + T[t].f; }
static long e_tlex(int a, int b) {   /* TermLexCompare */
    long r = e_code(a) - e_code(b); if (r) return r;
    if (a < 0 || ISVAR(a)) return 0;
    for (int i = 0; i < T[a].n; i++) if ((r = e_tlex(ARG(a, i), ARG(b, i)))) return r;
    return 0;
}
static void e_sides(int a, int *l, int *r) {   /* EqnCanonize: equal-structure sides put lexically greater first */
    if (!ISEQ(a)) { *l = a; *r = -1; return; }
    *l = ARG(a, 0); *r = ARG(a, 1);
    if (!e_tswc(*l, *r) && e_tlex(*l, *r) < 0) { int x = *l; *l = *r; *r = x; }
}
static long e_eswc(int s1, int a1, int s2, int a2) {   /* EqnStructWeightCompare */
    if (s1 && !s2) return -1; if (s2 && !s1) return 1;
    int q1 = ISEQ(a1), q2 = ISEQ(a2); if (q1 && !q2) return -1; if (q2 && !q1) return 1;
    int l1, r1, l2, r2; e_sides(a1, &l1, &r1); e_sides(a2, &l2, &r2);
    long r = (e_sw(l1) + e_sw(r1)) - (e_sw(l2) + e_sw(r2)); if (r) return r;
    if ((r = e_tswc(l1, l2))) return r; return e_tswc(r1, r2);
}
static long e_eswlc(int s1, int a1, int s2, int a2) {   /* EqnStructWeightLexCompare */
    long r = e_eswc(s1, a1, s2, a2); if (r) return r;
    int l1, r1, l2, r2; e_sides(a1, &l1, &r1); e_sides(a2, &l2, &r2);
    if ((r = e_tlex(l1, l2))) return r; return e_tlex(r1, r2);
}
static void e_sort_lits(int nl, char *sg, int *at) {   /* insertion sort (E sorts with a total order up to equal literals) */
    for (int i = 1; i < nl; i++) { char s0 = sg[i]; int a0 = at[i]; int j = i; while (j > 0 && e_eswlc(sg[j - 1], at[j - 1], s0, a0) > 0) { sg[j] = sg[j - 1]; at[j] = at[j - 1]; j--; } sg[j] = s0; at[j] = a0; }
}
static long e_cswlc(int c1, int c2) {   /* ClauseStructWeightLexCompare, without the final ident (the caller sorts stably) */
    int p1 = 0, n1 = 0, p2 = 0, n2 = 0; long w1 = 0, w2 = 0;
    for (int i = 0; i < C[c1].n; i++) { if (SG(c1, i)) p1++; else n1++; int l, r; e_sides(AT(c1, i), &l, &r); w1 += e_sw(l) + e_sw(r); }
    for (int i = 0; i < C[c2].n; i++) { if (SG(c2, i)) p2++; else n2++; int l, r; e_sides(AT(c2, i), &l, &r); w2 += e_sw(l) + e_sw(r); }
    long t1 = !n1 ? 0 : !p1 ? 2 : 1, t2 = !n2 ? 0 : !p2 ? 2 : 1, r;
    if ((r = t1 - t2)) return r; if ((r = n1 - n2)) return r; if ((r = p1 - p2)) return r; if ((r = w1 - w2)) return r;
    for (int i = 0; i < C[c1].n; i++) if ((r = e_eswc(SG(c1, i), AT(c1, i), SG(c2, i), AT(c2, i)))) return r;
    for (int i = 0; i < C[c1].n; i++) if ((r = e_eswlc(SG(c1, i), AT(c1, i), SG(c2, i), AT(c2, i)))) return r;
    return 0;
}
static double uq_term(int t) { if (ISVAR(t)) return 3.0; double w = 1; for (int i = 0; i < T[t].n; i++) w *= 5; for (int i = 0; i < T[t].n; i++) w += 2 * uq_term(ARG(t, i)); return w; }
static double uq_clause(int c) {   /* E's UniqWeightCompute: a predicate atom P stands as P = $true, $true weighing 1 */
    double w = 0; for (int i = 0; i < C[c].n; i++) { int a = AT(c, i); double x = ISEQ(a) ? uq_term(ARG(a, 0)) + uq_term(ARG(a, 1)) : uq_term(a) + 1; w += (SG(c, i) ? 7 : 11) * x; } return w; }
static int INITFIRST; static int *INITLIST; static long NINITQ, CINITQ, INITQ;   /* --initfirst: every input clause is picked before any derived one (E's prefer_initial_clauses) */
static ivec *URL; static int URLCAP;   /* per predicate * 2 + sign: active clauses with such a literal */
static void urr_rec(int cur, int k) {
    if (REFUTED >= 0 || HALT || URRBUD <= 0) return;
    if (C[cur].n == 1) { URRN++; keep(cur); return; }
    int r = k == 0 ? 1 : 0, a = AT(cur, r), sg = SG(cur, r);
    if (ISEQ(a) || ISLAB(cur, r)) return;
    int f = T[a].f; if (f >= UCAP) return;
    for (int q = 0; q < UPR[f].n && URRBUD > 0; q++) {
        int u = UPR[f].v[q] / 2; if (C[u].st != 2 || SG(u, 0) == sg) continue;
        URRBUD--;
        int m = NTR, nc = -1;
        if (unify(a, 0, AT(u, 0), 1)) {
            NN = 0; for (int i = 0; i < C[cur].n; i++) if (i != r) push_lit(SG(cur, i), inst(AT(cur, i), 0));
            nc = finish(R_RES, cur, u, r, 0, 0, 0, NULL, 0);
        }
        undo_to(m);
        if (nc >= 0) urr_rec(nc, r < k ? k - 1 : k);
    }
}
static void urr_given(int g) {
    int n = C[g].n; if (n == 0) return;
    for (int i = 0; i < n; i++) if (ISLAB(g, i)) return;
    URRBUD = 4000;
    if (n >= 2 && n <= 8) {
        for (int k = 0; k < n; k++) urr_rec(g, k);
        for (int i = 0; i < n; i++) {   /* filed for later units */
            int a = AT(g, i); if (ISEQ(a)) continue; int key = T[a].f * 2 + SG(g, i);
            if (key >= URLCAP) { int nc = URLCAP ? URLCAP : 128; while (nc <= key) nc *= 2; URL = xrealloc(URL, nc * sizeof(ivec)); memset(URL + URLCAP, 0, (nc - URLCAP) * sizeof(ivec)); URLCAP = nc; }
            if (!URL[key].n || URL[key].v[URL[key].n - 1] != g) iv_push(&URL[key], g);
        }
    } else if (n == 1 && !ISEQ(AT(g, 0))) {
        int key = T[AT(g, 0)].f * 2 + !SG(g, 0); if (key >= URLCAP) return;
        ivec *x = &URL[key]; long w = 0;
        for (long q = 0; q < x->n; q++) {
            int a = x->v[q]; if (C[a].st != 2) continue; x->v[w++] = a;
            if (URRBUD <= 0) continue;
            for (int k = 0; k < C[a].n; k++) if (!(SG(a, k) == !SG(g, 0) && T[AT(a, k)].f == T[AT(g, 0)].f)) urr_rec(a, k);
        }
        x->n = (int)w;
    }
}
static const char *HARVEST; static int HLITS = 1, HWMAX = 12;
int main(int argc, char **argv) {
    {   /* term depth is capped (MAXDEPTH), so every recursion is bounded; a 64 MiB stack leaves room for the
           deepest call chains (raise the soft limit if it is lower, then start again once) */
        struct rlimit rl; const rlim_t want = (rlim_t)64 << 20;
        if (!getenv("SUP_STACK_SET") && !getrlimit(RLIMIT_STACK, &rl) && rl.rlim_cur != RLIM_INFINITY && rl.rlim_cur < want) {
            rlim_t to = (rl.rlim_max == RLIM_INFINITY || rl.rlim_max > want) ? want : rl.rlim_max;
            if (to > rl.rlim_cur) {
                rl.rlim_cur = to;
                if (setrlimit(RLIMIT_STACK, &rl)) fprintf(stderr, "%% note: could not raise the stack limit; very deep terms may crash sup\n");
                else { setenv("SUP_STACK_SET", "1", 1); execv("/proc/self/exe", argv); fprintf(stderr, "%% note: could not restart with a larger stack; very deep terms may crash sup\n"); }
            }
        }
    }
    if (argc < 2) { fprintf(stderr, "usage: sup PROBLEM.p [--root DIR] [--limit S] [--proof-json OUT] [--nosel] [--ratio N]\n"); return 2; }
    const char *prob = argv[1], *root = NULL, *out = NULL, *LIBPATH = NULL; double limit = 30;
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "--root") && i + 1 < argc) root = argv[++i];
        else if (!strcmp(argv[i], "--limit") && i + 1 < argc) limit = atof(argv[++i]);
        else if (!strcmp(argv[i], "--proof-json") && i + 1 < argc) out = argv[++i];
        else if (!strcmp(argv[i], "--nosel")) SELON = 0;
        else if (!strcmp(argv[i], "--ratio") && i + 1 < argc) RATIO = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--noside")) SIDEON = 0;   /* also superpose into the smaller side (unrestricted paramodulation: redundant, sometimes a shorter way) */
        else if (!strcmp(argv[i], "--maxkept") && i + 1 < argc) MAXKEPT = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--maxgiven") && i + 1 < argc) MAXGIVEN = atol(argv[++i]);
        else if (!strcmp(argv[i], "--features")) FEATURES = 1;
        else if (!strcmp(argv[i], "--lazy")) LAZY = 1;
        else if (!strcmp(argv[i], "--tgt")) { TGT = 1; if (i + 1 < argc && !strcmp(argv[i + 1], "2")) { TGT = 2; i++; } }
        else if (!strcmp(argv[i], "--prec") && i + 1 < argc) { const char *m = argv[++i]; PRECF = !strcmp(m, "f"); if (strchr("orFhcm", m[0]) && m[0]) PRECM = m[0]; }
        else if (!strcmp(argv[i], "--lpo")) LPO = 1;
        else if (!strcmp(argv[i], "--unfold")) UNFOLD = 1;
        else if (!strcmp(argv[i], "--psel")) PSEL = 1;
        else if (!strcmp(argv[i], "--symw") && i + 1 < argc) SYMW = argv[++i];
        else if (!strcmp(argv[i], "--ecanon")) ECANON = 1;
        else if (!strcmp(argv[i], "--csr")) CSR = 1;
        else if (!strcmp(argv[i], "--kconst") && i + 1 < argc) { i++; KCONST = argv[i][0] == '1' ? 1 : 0; }
        else if (!strcmp(argv[i], "--initfirst")) INITFIRST = 1;
        else if (!strcmp(argv[i], "--uord")) UORD = 1;
        else if (!strcmp(argv[i], "--presat")) PRESAT = 1;
        else if (!strcmp(argv[i], "--sos") && i + 1 < argc) SOSM = argv[++i][0];
        else if (!strcmp(argv[i], "--nwc") && i + 1 < argc) NWC = atof(argv[++i]);
        else if (!strcmp(argv[i], "--lrs")) LRS = 1;
        else if (!strcmp(argv[i], "--sld")) SLD = 1;
        else if (!strcmp(argv[i], "--urr")) URR = 1;
        else if (!strcmp(argv[i], "--lib") && i + 1 < argc) LIBPATH = argv[++i];
        else if (!strcmp(argv[i], "--axioms-only")) AXONLY = 1;
        else if (!strcmp(argv[i], "--noback")) BACKON = 0;
        else if (!strcmp(argv[i], "--nosplit")) SPLITON = 0;
        else if (!strcmp(argv[i], "--olddpll")) SATOLD = 1;
        else if (!strcmp(argv[i], "--sel") && i + 1 < argc) SELON = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--goal") && i + 1 < argc) GOALPICKS = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--age") && i + 1 < argc) AGEPICKS = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--ac")) ACON = 1;
        else if (!strcmp(argv[i], "--simul")) SIMPM = 1;
        else if (!strcmp(argv[i], "--smax")) SMAX = 1;
        else if (!strcmp(argv[i], "--eexact")) EEXACT = 1;
        else if (!strcmp(argv[i], "--heur") && i + 1 < argc) { const char *h = argv[++i];
            for (int j = i + 1; j < argc; j++) if (!strcmp(argv[j], "--eexact")) EEXACT = 1;   /* the weights are read here, so --eexact counts wherever it stands */
            if (!strcmp(h, "e")) h = "(1.ConjectureRelativeSymbolWeight(SimulateSOS,0.5,100,100,100,100,1.5,1.5,1),4.ConjectureRelativeSymbolWeight(ConstPrio,0.1,100,100,100,100,1.5,1.5,1.5),1.FIFOWeight(PreferProcessed),1.ConjectureRelativeSymbolWeight(PreferNonGoals,0.5,100,100,100,100,1.5,1.5,1),4.Refinedweight(SimulateSOS,3,2,2,1.5,2))";
            if (!eq_parse(h)) { fprintf(stderr, "bad --heur\n"); return 2; } }
        else if (!strcmp(argv[i], "--kbow")) { KBOW = 1; if (i + 1 < argc && (!strcmp(argv[i + 1], "2") || !strcmp(argv[i + 1], "3") || !strcmp(argv[i + 1], "4"))) { KBOW = argv[i + 1][0] - '0'; i++; } }
        else if (!strcmp(argv[i], "--novarsup")) VARSUP = 0;
        else if (!strcmp(argv[i], "--noirr")) IRRON = 0;
        else if (!strcmp(argv[i], "--nobrefl")) BREFL = 0;
        else if (!strcmp(argv[i], "--harvest") && i + 1 < argc) HARVEST = argv[++i];
        else if (!strcmp(argv[i], "--hlits") && i + 1 < argc) HLITS = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--hw") && i + 1 < argc) HWMAX = atoi(argv[++i]);
    }
    char rootbuf[4096];
    if (!root) { snprintf(rootbuf, sizeof rootbuf, "%s", prob); for (int k = 0; k < 3; k++) { char *s = strrchr(rootbuf, '/'); if (s) *s = 0; else { strcpy(rootbuf, "."); break; } } root = rootbuf; }
    for (int b = 0; b < NBANK; b++) for (int v = 0; v < MAXV; v++) { BT[b][v] = -1; RMAP[b][v] = -1; }
    for (int k = 0; k < MAXV; k++) DSL[k] = -1;
    TRACE = getenv("SUP_TRACE") ? atoi(getenv("SUP_TRACE")) : 0;
    double t0 = now_s(); DEADLINE = t0 + limit;
    parse_file(prob, root, NULL, -1, 0);
    if (BAD) { printf("%% SZS status Inappropriate (%s)\n", WHY); return 0; }
    if (UNFOLD) unfold_apply();
    if (TGT) tgt_apply();
    long nprob = NINPUTS;
    NPROB0 = nprob;
    if (ACON) ac_detect(nprob);
    if (LIBPATH) load_lemmas(LIBPATH);
    count_syms_all(nprob);
    mark_conj_all(nprob);
    if (FEATURES) {   /* the problem's shape, for choosing strategies: one line of numbers, then stop */
        long ncl = nprob, units = 0, horn = 0, ground = 0, goals = 0, lits = 0, eqlits = 0, poseq = 0, maxlen = 0, maxw = 0, neglits = 0;
        for (long i = 0; i < nprob; i++) {
            int c = INPUTS[i], n = C[c].n, pos = 0, gr = 1; units += n == 1; goals += C[c].goal; lits += n; if (n > maxlen) maxlen = n;
            for (int k = 0; k < n; k++) { int a = AT(c, k); pos += SG(c, k); neglits += !SG(c, k); if (ISEQ(a)) { eqlits++; poseq += SG(c, k); } gr &= T[a].gr; if (T[a].w > maxw) maxw = T[a].w; }
            horn += pos <= 1; ground += gr;
        }
        int nf = 0, np = 0, nc = 0, maxar = 0;
        for (int f = 0; f < NSY; f++) { if (f == EQ || SY[f].nm >= 0 || !SY[f].freq) continue; if (SY[f].arity > maxar) maxar = SY[f].arity; if (SY[f].arity == 0) nc++; else nf++; }
        { int seen[1 << 12] = {0}; for (long i = 0; i < nprob; i++) for (int k = 0; k < C[INPUTS[i]].n; k++) { int a = AT(INPUTS[i], k); if (!ISEQ(a) && T[a].f < (1 << 12) && !seen[T[a].f]) { seen[T[a].f] = 1; np++; } } }
        printf("%% features %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld %d %d %d %d\n", ncl, units, horn, ground, goals, lits, eqlits, poseq, neglits, maxlen, maxw, nf, np, nc, maxar);
        return 0;
    }
    for (int t = 0; t < NT; t++) {   /* conjecture symbols are known now: the input terms' queue weights again (arguments have smaller ids) */
        if (ISVAR(t)) continue; int ew = SY[T[t].f].conj ? 2 : 3; for (int i = 0; i < T[t].n; i++) ew = satadd(ew, T[ARG(t, i)].ew); T[t].ew = ew;
    }
    for (long i = 0; i < NINPUTS; i++) C[INPUTS[i]].ew = clause_ew(INPUTS[i]);
    if (PRECM == 'h') for (int f = 0; f < NSY; f++) if (f != EQ && SY[f].arity == 1 && SY[f].freq > HACKMAXU) HACKMAXU = SY[f].freq;
    if (SYMW) {   /* --symw FILE: lines "W name weight rank" (E's own term-order weights and precedence ranks, as a debug
                     build of E prints them); symbols not listed keep weight 1 and rank 0 */
        FILE *fp = fopen(SYMW, "r"); if (!fp) die("cannot read --symw file");
        char nm[4096]; long w, rk; for (int f = 0; f < NSY; f++) { SY[f].kw = 1; SY[f].prk = 0; }
        while (fscanf(fp, " W %4095s %ld %ld%*[^\n]", nm, &w, &rk) == 3) for (int f = 0; f < NSY; f++) if (f != EQ && SY[f].nm < 0 && !strcmp(SY[f].name, nm)) { SY[f].kw = (int)w; SY[f].prk = (int)rk; }
        fclose(fp); PRECM = 'x'; KBOW = 0;
        for (int t = 0; t < NT; t++) { if (ISVAR(t)) continue; int w2 = SY[T[t].f].kw; for (int i = 0; i < T[t].n; i++) w2 = satadd(w2, T[ARG(t, i)].w); T[t].w = w2; }
        for (int c = 0; c < NC; c++) { int w2 = 0; for (int i = 0; i < C[c].n; i++) w2 = satadd(w2, T[AT(c, i)].w); C[c].w = w2; }
    }
    if (KBOW) {   /* E's invfreqrank: a rarer symbol weighs more in the term order (1 to 4); weights are set before search */
        int *ord = xmalloc(NSY * sizeof(int)), no = 0;
        for (int f = 0; f < NSY; f++) if (f != EQ && SY[f].nm < 0 && !SY[f].tg) ord[no++] = f;
        for (int i = 1; i < no; i++) { int x = ord[i], j = i; while (j > 0 && SY[ord[j - 1]].freq < SY[x].freq) { ord[j] = ord[j - 1]; j--; } ord[j] = x; }
        if (KBOW == 4) {   /* E's "precedence" weights: 1 + the number of symbols below in the precedence, E's 21 internal
                              symbols ($false, $eq, $not, ...) counted where E puts them: under invfreqhack $false sits above the
                              constants and the rest, of frequency 0, above every other symbol but the most frequent unary one */
            int top = -1; if (PRECM == 'h') for (int r = 0; r < no; r++) { int f = ord[r]; if (SY[f].arity == 1 && SY[f].freq == HACKMAXU) top = f; }
            for (int r = 0; r < no; r++) {
                int f = ord[r], below = 0; for (int q = 0; q < no; q++) if (q != r && prec_gt(f, ord[q])) below++;
                if (PRECM == 'h' && SY[f].arity > 0) below += f == top ? 21 : 1;
                SY[f].kw = SY[f].arity == 0 && KCONST == 1 ? 1 : 1 + below;
            }
        } else
        if (KBOW == 3) {   /* E's aritymax0: arity + 1, and the greatest function symbol, when unary, weighs 0 */
            ispred_init(); int top = -1;
            for (int r = 0; r < no; r++) { int f = ord[r]; SY[f].kw = SY[f].arity + 1; if (!is_pred(f) && (top < 0 || prec_gt(f, top))) top = f; }
            if (top >= 0 && SY[top].arity == 1) SY[top].kw = 0;   /* only a unary symbol may weigh 0, or KBO is not well founded (E sets 0 for any arity) */
        } else
        if (KBOW == 2) {   /* E's invfreqrank exactly: the most frequent symbols weigh 1, and each rarer frequency one more; constants 1 (to_const_weight 1) */
            int w = 0, fq = -1;
            for (int r = 0; r < no; r++) { if (SY[ord[r]].freq != fq) { fq = SY[ord[r]].freq; w++; } SY[ord[r]].kw = SY[ord[r]].arity == 0 && KCONST != 0 ? 1 : w; }
        } else
        for (int r = 0; r < no; r++) SY[ord[r]].kw = 1 + (no > 1 ? (r * 3) / (no - 1) : 0);
        free(ord);
        for (int t = 0; t < NT; t++) { if (ISVAR(t)) continue; int w = SY[T[t].f].kw; for (int i = 0; i < T[t].n; i++) w = satadd(w, T[ARG(t, i)].w); T[t].w = w; }
        for (int c = 0; c < NC; c++) { int w = 0; for (int i = 0; i < C[c].n; i++) w = satadd(w, T[AT(c, i)].w); C[c].w = w; }
    }
    if (ECANON) for (long i = 1; i < NINPUTS; i++) { int x = INPUTS[i]; long j = i; while (j > 0 && e_cswlc(INPUTS[j - 1], x) > 0) { INPUTS[j] = INPUTS[j - 1]; j--; } INPUTS[j] = x; }
    if (UORD) {   /* stable insertion sort by E's Uniqweight; equal weights keep the file's order, as E's evaluation count does */
        double *uw = xmalloc((NINPUTS + 1) * sizeof(double)); for (long i = 0; i < NINPUTS; i++) uw[i] = uq_clause(INPUTS[i]);
        for (long i = 1; i < NINPUTS; i++) { int x = INPUTS[i]; double w = uw[i]; long j = i; while (j > 0 && uw[j - 1] > w) { INPUTS[j] = INPUTS[j - 1]; uw[j] = uw[j - 1]; j--; } INPUTS[j] = x; uw[j] = w; }
        free(uw);
    }
    if (SELON >= 11)   /* lookahead 11 and 12 start from the input's literals: how many of each predicate and sign */
        for (long i = 0; i < NINPUTS; i++) { int c = INPUTS[i]; for (int k = 0; k < C[c].n; k++) if (!ISLAB(c, k)) { if (SG(c, k)) pcnt_add(T[AT(c, k)].f); else ncnt_add(T[AT(c, k)].f); } }
    for (long i = 0; i < NINPUTS && REFUTED < 0 && !HALT; i++) {
        int c = INPUTS[i]; if (C[c].n == 0) { REFUTED = c; break; }
        int s = simplify(c); if (s < 0) continue; if (C[s].n == 0) { REFUTED = s; break; }
        C[s].init = 1;
        if (UORD) C[s].age = i - NINPUTS - 1;   /* before every derived clause, in this order (ages of derived clauses start at 0) */
        C[s].st = 1; KEPT++; push_passive(s);
        if (INITFIRST) { GROW(INITLIST, NINITQ, CINITQ); INITLIST[NINITQ++] = s; }
    }
    long pick = 0; int timeout = 0; DEADLINE = t0 + limit;
    double lrs_next = limit * 0.1, lrs_t = 0; long lrs_g = 0;
    while (REFUTED < 0) {
        if (HALT || ((GIVEN & 15) == 0 && now_s() - t0 > limit)) { timeout = 1; break; }
        if (LRS && (GIVEN & 31) == 0) {
            double el = now_s() - t0;
            if (el >= lrs_next) {   /* the rate over the last stretch, times the time left */
                double rate = (GIVEN - lrs_g) / (el - lrs_t > 1e-6 ? el - lrs_t : 1e-6);
                lrs_update(rate * (limit - el)); lrs_t = el; lrs_g = GIVEN; lrs_next = el + limit * 0.05;
            }
        }
        if (MODEL_DIRTY) { sat_update(); if (REFUTED >= 0) break; }
        if (KEPT > MAXKEPT || GIVEN >= MAXGIVEN) { timeout = 1; break; }
        int g = -1;
        while (INITFIRST && INITQ < NINITQ && g < 0) { int q = INITLIST[INITQ++]; if (C[q].st == 1) g = q; }
        if (g >= 0) {}
        else if (NEQ) {   /* the parts of the definition in turn, each its ratio times */
            int tot = 0; for (int k = 0; k < NEQ; k++) tot += EQS[k].ratio;
            long ph = pick++ % tot; int k = 0; while (ph >= EQS[k].ratio) { ph -= EQS[k].ratio; k++; }
            EQK = k; g = hpop(EH[k], &NEH[k], lesse);
            /* with --eexact a queue's turn passes only on a clause still waiting, as E takes a chosen clause out of
               every queue at once; otherwise an entry already used elsewhere ends the turn and shifts the rotation */
            while (EEXACT && g >= 0 && C[g].st != 1) { EQK = k; g = hpop(EH[k], &NEH[k], lesse); }
            if (g < 0) g = hpop(HA, &NHA, lessa);
            while (EEXACT && g >= 0 && C[g].st != 1) g = hpop(HA, &NHA, lessa);
        } else {
        long ph = pick++ % (RATIO + GOALPICKS + AGEPICKS);   /* GOALPICKS from the goal-first queue, RATIO by weight, AGEPICKS by age */
        g = ph < GOALPICKS ? hpop(HG, &NHG, lessg) : ph >= RATIO + GOALPICKS ? hpop(HA, &NHA, lessa) : hpop(HW, &NHW, lessw);
        if (g < 0) g = hpop(HW, &NHW, lessw);
        }
        if (g < 0 && PRESAT == 1) {   /* interreduction done: every surviving input back to the queues, in E's reset order */
            PRESAT = 2; long n = 0; int *keep = xmalloc((NACT + 1) * sizeof(int));
            if (NEQ && pick > 0) pick--;   /* E asks for a clause only while one waits: the empty ask that ended the interreduction does not turn the queues */
            for (int grp = 0; grp < 4; grp++) for (long i = 0; i < NACT; i++) {
                int a = ACT[i]; if (C[a].st != 2) continue;
                int unit = C[a].n == 1, k;
                if (!unit) k = 3; else if (!SG(a, 0)) k = 2;
                else if (!ISEQ(AT(a, 0))) k = 0; else { int o = kbo(ARG(AT(a, 0), 0), ARG(AT(a, 0), 1)); k = (o == KGT || o == KLT) ? 0 : 1; }
                if (k == grp) keep[n++] = a;
            }
            NACT = 0;   /* the indexes keep their entries, but they only use clauses that are active again */
            if (NEQ) for (int k = 0; k < NEQ; k++) NEH[k] = 0;
            NHA = NHW = NHG = 0;
            for (long i = 0; i < n; i++) { int a = keep[i]; C[a].st = 1; C[a].age = AGE++; push_passive(a); }
            free(keep); continue;
        }
        if (g < 0) break;   /* saturated, but with pruning that may lose completeness: no answer */
        if (C[g].st != 1) continue;
        if (!enabled(g)) { C[g].st = 5; GROW(FROZ, NFROZ, CFROZ); FROZ[NFROZ++] = g; continue; }
        C[g].st = 3;
        if (TRACE > 1) { int x = g; for (int d = 0; d < 6 && x >= 0; d++) { fprintf(stderr, "  anc c%d r%d p1=%d p2=%d a=%d b=%d d=%d e=%d: ", x, C[x].rule, C[x].p1, C[x].p2, C[x].a, C[x].b, C[x].d, C[x].e); for (int i = 0; i < C[x].n; i++) { tr_term(AT(x, i)); fputc(' ', stderr); } if (C[x].p1 >= 0) { fputs(" || p1: ", stderr); for (int i = 0; i < C[C[x].p1].n; i++) { tr_term(AT(C[x].p1, i)); fputc(' ', stderr); } } fputc('\n', stderr); x = C[x].p2; } }
        if (TRACE) { fprintf(stderr, "given %ld w", GIVEN); for (int k = 0; k < NEQ; k++) fprintf(stderr, " %g", (double)EKEY[(long)g * NEQ + k]); fputc(' ', stderr); for (int i = 0; i < C[g].n; i++) { fputs(SG(g, i) ? "+" : "-", stderr); tr_term(AT(g, i)); fputc(' ', stderr); } fputc('\n', stderr); }
        int s = simplify(g); if (s < 0) continue;
        if (C[s].n == 0) { REFUTED = s; break; }
        if (all_labels(s)) { C[s].st = 6; add_pcl(s); continue; }
        if (try_split(s)) { C[s].st = 4; if (REFUTED >= 0) break; continue; }
        g = s; set_elig(g); C[g].st = 2; GIVEN++;
        if (SELON >= 9 && SELON != 11) for (int i = 0; i < C[g].n; i++) {
            if (ISLAB(g, i)) continue;
            if (elig_from(g, i)) pcnt_add(T[AT(g, i)].f);
            if (!SG(g, i) && elig_into(g, i)) ncnt_add(T[AT(g, i)].f);
        }
        GROW(ACT, NACT, CACT); ACT[NACT++] = g; fsub_add(g);
        if (C[g].n == 1 && SG(g, 0) && ISEQ(AT(g, 0))) {
            int e = AT(g, 0), o = kbo(ARG(e, 0), ARG(e, 1));
            if (o != KLT) add_demod(g, 0);
            if (o != KGT) add_demod(g, 1);
        }
        if (C[g].n == 1 && !ISLAB(g, 0)) add_unit(g);
        if (BACKON) backward(g);
        if (PRESAT == 1) continue;   /* interreduction: simplification only */
        if (!SLD || C[g].sos) { infer_self(g); flush(); }
        if (URR) { urr_given(g); flush(); }
        if (EEXACT) {   /* E: g's equations into every processed clause (g's literals from the last), then every
                           processed clause into g (again from g's last literal) */
            for (int li = C[g].n - 1; li >= 0; li--) { IPI = li; for (long i = 0; i < NACT && (REFUTED < 0 && !HALT); i++) { int a = ACT[i]; if ((++PAIRSTEP & 255) == 0) halt_check(); if (C[a].st != 2) continue; infer_pair(g, a); flush(); } }
            IPI = -1;
            for (int lj = C[g].n - 1; lj >= 0; lj--) { IPJ = lj; for (long i = 0; i < NACT && (REFUTED < 0 && !HALT); i++) { int a = ACT[i]; if ((++PAIRSTEP & 255) == 0) halt_check(); if (C[a].st != 2 || a == g) continue; infer_pair(a, g); flush(); } }
            IPJ = -1;
        } else
        for (long i = 0; i < NACT && (REFUTED < 0 && !HALT); i++) {
            int a = ACT[i]; if ((++PAIRSTEP & 255) == 0) halt_check(); if (C[a].st != 2) continue;
            if (SLD && !C[g].sos && !C[a].sos) continue;
            infer_pair(g, a); flush();
            if (a != g) { infer_pair(a, g); flush(); }
        }
    }
    double secs = now_s() - t0;
    if (HARVEST) {   /* theory lemmas: every active clause with at most HLITS literals and weight at most HW_, with its proof
                        (only clauses derived without lemmas or case splits, so a lemma's proof never nests) */
        FILE *h = fopen(HARVEST, "w"); long nh = 0;
        if (h) {
            for (long i = 0; i < NACT; i++) {
                int a = ACT[i]; if (C[a].st != 2 || C[a].rule == R_INPUT || C[a].rule == R_LEMMA) continue;
                if (C[a].n > HLITS || C[a].w > HWMAX || !plain_deriv(a)) continue;
                { int lab = 0; for (int q = 0; q < C[a].n; q++) lab |= ISLAB(a, q); if (lab) continue; }   /* conditional clauses are no lemmas */
                put_lits(h, a); fputc('\t', h); PROOF_NL = 0; write_proof_f(h, a); PROOF_NL = 1; fputc('\n', h); nh++;
            }
            fclose(h);
        }
        printf("%% harvested %ld bsub %ld bdem %ld nact %ld\n", nh, BSUB, BDEM, NACT);
    }
    if (REFUTED >= 0) {
        long n = write_proof(out, REFUTED);
        printf("%% SZS status Unsatisfiable\n%% engine sup\n%% lemmas_loaded %d\n", NLEM); printf("%% secs %.4f given %ld kept %ld generated %ld proof_steps %ld splits %ld names %d sat %ld lrsdrop %ld urr %ld unfolded %ld acdel %ld acres %ld csr %ld\n", secs, GIVEN, KEPT, GENERATED, n, NSPLITS, NNM, NSATCALLS, LRSDROP, URRN, UNFOLDN, ACDEL, ACRES, CSRN);
    } else {
        printf("%% SZS status %s\n%% secs %.4f given %ld kept %ld generated %ld splits %ld names %d sat %ld satbudget %ld frozen %ld lrsdrop %ld urr %ld unfolded %ld acdel %ld acres %ld csr %ld\n", timeout ? "Timeout" : "GaveUp", secs, GIVEN, KEPT, GENERATED, NSPLITS, NNM, NSATCALLS, NSATBUDGET, NFROZ, LRSDROP, URRN, UNFOLDN, ACDEL, ACRES, CSRN);
    }
    return 0;
}
