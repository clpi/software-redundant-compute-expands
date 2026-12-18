/* ufront.c: the union's fast path, in C.
 *
 * The native prover runs alone for a short window (--stagger S, default 0.1 s). If it proves the
 * problem in that window and the C checker (cchk.c, a port of check_hyp.py) accepts the proof, that
 * is the answer: one process, one core, the native prover's memory, no Python start. In every other
 * case nothing is decided here and the full portfolio (portfolio.py: native, Vampire, E, Z3-core,
 * every proof checked by check_hyp.py) takes over with all solvers from the start, so the problems
 * solved are exactly the portfolio's: the fast path only answers sooner and lighter when it can.
 *
 * A native proof the C checker does not accept (UNKNOWN or REJECTED) is not dropped: the Python
 * checker decides it before anything else runs.
 *
 * build: cc -O2 -o ufront ufront.c
 * usage: ufront PROBLEM.p ROOT [--stagger S] [--proof-json OUT] [portfolio options...]
 * env: HORNC (native driver), PORTFOLIO (portfolio.py), PYTHON (default python3)
 * prints one JSON line, like portfolio.py
 */
#define _GNU_SOURCE
#include "cchk.c"
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }

static void jstr_out(FILE *f, const char *s) {
    fputc('"', f);
    for (; *s; s++) {
        if (*s == '"' || *s == '\\') { fputc('\\', f); fputc(*s, f); }
        else if ((unsigned char)*s < 32) fprintf(f, "\\u%04x", *s);
        else fputc(*s, f);
    }
    fputc('"', f);
}

static int count_steps(const char *pf) {
    /* top-level steps of the proof: the number of objects at depth one */
    FILE *f = fopen(pf, "rb");
    if (!f) return -1;
    int depth = 0, n = 0, c, instr = 0, esc = 0;
    while ((c = fgetc(f)) != EOF) {
        if (instr) { if (esc) esc = 0; else if (c == '\\') esc = 1; else if (c == '"') instr = 0; continue; }
        if (c == '"') instr = 1;
        else if (c == '[' || c == '{') { depth++; if (depth == 2 && c == '{') n++; }
        else if (c == ']' || c == '}') depth--;
    }
    fclose(f);
    return n;
}

static int copy_file(const char *a, const char *b) {
    char tmp[8192]; snprintf(tmp, sizeof tmp, "%s.part", b);
    FILE *in = fopen(a, "rb"), *out = fopen(tmp, "wb");
    if (!in || !out) { if (in) fclose(in); if (out) fclose(out); return 0; }
    char buf[65536]; size_t k;
    while ((k = fread(buf, 1, sizeof buf, in)) > 0) fwrite(buf, 1, k, out);
    fclose(in);
    if (fclose(out) != 0) return 0;
    return rename(tmp, b) == 0;
}

static const char *engine_checker(const char *out) {
    const char *e = strstr(out, "% engine ");
    char eng[64] = "";
    if (e) sscanf(e + 9, "%63s", eng);
    if (strncmp(eng, "ord", 3) == 0) return "check_res.py";
    if (strcmp(eng, "hyper") == 0 || strcmp(eng, "res") == 0) return "check_hyp.py";
    return "check.py";
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: ufront PROBLEM.p ROOT [--stagger S] [portfolio options]\n"); return 2; }
    double t0 = now();
    const char *prob = argv[1], *root = argv[2];
    double stagger = 0.1;
    const char *outp = NULL;
    for (int i = 3; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--stagger") == 0) stagger = atof(argv[i + 1]);
        if (strcmp(argv[i], "--proof-json") == 0) outp = argv[i + 1];
    }
    const char *hornc = getenv("HORNC"); if (!hornc) hornc = "horn";
    const char *portfolio = getenv("PORTFOLIO"); if (!portfolio) portfolio = "portfolio.py";
    const char *python = getenv("PYTHON"); if (!python) python = "python3";
    char reason[4096];   /* the directory above portfolio.py's, where the checkers are */
    snprintf(reason, sizeof reason, "%s", portfolio);
    for (int k = 0; k < 2; k++) { char *p = strrchr(reason, '/'); if (p) *p = 0; else { strcpy(reason, ".."); break; } }

    char tmpd[] = "/tmp/ufrontXXXXXX";
    if (!mkdtemp(tmpd)) goto full;
    char pf[4200]; snprintf(pf, sizeof pf, "%s/native.json", tmpd);
    int pp[2];
    if (pipe(pp)) goto full;
    pid_t kid = fork();
    if (kid < 0) goto full;
    if (kid == 0) {
        setpgid(0, 0);
        dup2(pp[1], 1); dup2(pp[1], 2);
        close(pp[0]); close(pp[1]);
        execl(hornc, hornc, prob, "--root", root, "--proof-json", pf, (char *)NULL);
        _exit(127);
    }
    setpgid(kid, kid);
    close(pp[1]);
    fcntl(pp[0], F_SETFL, O_NONBLOCK);
    size_t cap = 1 << 16, n = 0; char *out = malloc(cap);
    int status = 0, exited = 0;
    struct rusage ru; memset(&ru, 0, sizeof ru);
    double found = 0;
    for (;;) {
        ssize_t r;
        while ((r = read(pp[0], out + n, cap - n - 1)) > 0) { n += r; if (n + 1 >= cap) { cap *= 2; out = realloc(out, cap); } }
        pid_t w = wait4(kid, &status, WNOHANG, &ru);
        if (w == kid) { exited = 1; found = now() - t0; break; }
        if (now() - t0 >= stagger) break;
        struct timespec ts = {0, 200000}; nanosleep(&ts, NULL);
    }
    if (!exited) { kill(-kid, SIGKILL); kill(kid, SIGKILL); waitpid(kid, &status, 0); }
    else { ssize_t r; while ((r = read(pp[0], out + n, cap - n - 1)) > 0) { n += r; if (n + 1 >= cap) { cap *= 2; out = realloc(out, cap); } } }
    close(pp[0]);
    out[n] = 0;
    char front_note[256] = "native did not finish in the window";
    if (exited && strstr(out, "SZS status Unsatisfiable")) {
        const char *checker = engine_checker(out);
        char msg[700] = "";
        int v = V_UNK;
        if (strcmp(checker, "check_hyp.py") == 0) v = cchk_check(prob, pf, root, msg, sizeof msg);
        const char *by = "cchk";
        if (v != V_OK) {   /* the Python checker decides what the C one does not accept */
            char cmd[3][4300]; snprintf(cmd[0], sizeof cmd[0], "%s/%s", reason, checker);
            pid_t c = fork();
            if (c == 0) {
                int dn = open("/dev/null", O_WRONLY); int cp[2];
                (void)cp; dup2(dn, 2);
                char outf[4300]; snprintf(outf, sizeof outf, "%s/chk.out", tmpd);
                int fo = open(outf, O_WRONLY | O_CREAT | O_TRUNC, 0600); dup2(fo, 1);
                execlp(python, python, cmd[0], prob, pf, "--root", root, (char *)NULL);
                _exit(127);
            }
            int cs = 0; waitpid(c, &cs, 0);
            char outf[4300]; snprintf(outf, sizeof outf, "%s/chk.out", tmpd);
            FILE *f = fopen(outf, "r"); char line[800] = "";
            int checked = 0;
            if (f) { while (fgets(line, sizeof line, f)) if (strstr(line, "CHECKED")) checked = 1; fclose(f); }
            if (WIFEXITED(cs) && WEXITSTATUS(cs) == 0 && checked) { v = V_OK; by = checker; }
            else snprintf(front_note, sizeof front_note, "native proof not accepted: %s", msg);
        }
        if (v == V_OK) {
            double wall = now() - t0;
            struct rusage self; getrusage(RUSAGE_SELF, &self);
            int steps = count_steps(pf);
            if (outp && !copy_file(pf, outp)) { /* written whole or not at all; a failed copy decides nothing */
                snprintf(front_note, sizeof front_note, "could not write the proof file");
                goto cleanup_full;
            }
            printf("{\"problem\": "); jstr_out(stdout, prob);
            printf(", \"status\": \"Unsatisfiable\", \"winner\": \"native\", \"wall\": %.3f, \"fast_path\": true, "
                   "\"checked_by\": ", wall);
            jstr_out(stdout, by);
            printf(", \"stagger\": %.3f, \"found\": {\"native\": [\"Unsatisfiable\", %.3f]}, \"rejected\": {}, "
                   "\"proof_steps\": %d, \"proof_steps_with_replays\": %d, "
                   "\"rss_kib\": {\"native\": %ld}, \"rss_sum_kib\": %ld, \"rss_max_kib\": %ld, "
                   "\"rss_driver_kib\": %ld, \"rss_sampled_all_kib\": %ld}\n",
                   stagger, found, steps, steps, ru.ru_maxrss, ru.ru_maxrss, ru.ru_maxrss, self.ru_maxrss,
                   ru.ru_maxrss + self.ru_maxrss);
            fflush(stdout);
            unlink(pf);
            char p2[4300]; snprintf(p2, sizeof p2, "%s/chk.out", tmpd); unlink(p2);
            rmdir(tmpd);
            return 0;
        }
    } else if (exited) {
        snprintf(front_note, sizeof front_note, "native stopped without a proof");
    }
cleanup_full:
    unlink(pf);
    { char p2[4300]; snprintf(p2, sizeof p2, "%s/chk.out", tmpd); unlink(p2); }
    rmdir(tmpd);
full:;
    /* the full portfolio, all solvers from the start; it is told how long the fast path took */
    char spent[64]; snprintf(spent, sizeof spent, "%.4f", now() - t0);
    char **av = calloc(argc + 8, sizeof(char *));
    int k = 0;
    av[k++] = (char *)python; av[k++] = (char *)portfolio; av[k++] = (char *)prob; av[k++] = (char *)root;
    for (int i = 3; i < argc; i++) {
        if (strcmp(argv[i], "--stagger") == 0) { i++; continue; }
        av[k++] = argv[i];
    }
    av[k++] = "--front-spent"; av[k++] = spent;
    av[k++] = "--front-note"; av[k++] = front_note;
    av[k] = NULL;
    execvp(python, av);
    perror("ufront: cannot start the portfolio");
    return 2;
}
