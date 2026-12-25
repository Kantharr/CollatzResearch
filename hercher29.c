/*
hercher29.c -- Hercher's Corollary 29 at Barina's verification limit (notes section 2.21).

CLAIM. Let X0 = 2^71 (Barina 2025: every n < 2^71 reaches 1) and U = 3781 * 2^60. Let a cycle of the shortcut map
T(x) = (3x+1)/2 (x odd), x/2 (x even) other than {1, 2} have K odd members, and let n_1, ..., n_m be the first members
of its increasing runs (n_i odd, preceded by a halving). Then
    sum_i T(n_i) <= K / U,      T(n_i) = the sum of 1/x over the odd members x of the i-th run.
Since 2^(K+L) / 3^K = prod (1 + 1/(3x)) over the odd members <= exp(sum_i T(n_i) / 3), this gives
(K+L)/K <= log2 3 + 1/(3 U ln 2), which excludes the convergent 114208327604/72057431991 (it needs only
U >= 3780.385 * 2^60), so K > 1.375e11 and the cycle has at least 355,504,839,929 members (Hercher, Corollary 29 and
Remark 28, there with X0 = 1536 * 2^60).

METHOD (Hercher's proof of Corollary 29: the case analysis of his Lemma 26 run automatically, with residue classes).
Every member of such a cycle is >= X0. Start at the first member n of a run and fix the parity bits of n, T(n), T^2(n),
... one at a time; j bits fix n mod 2^j (Terras), and give lower bounds on n:
  (a) every member T^i(n) = 3^a n P / 2^i is >= X0, where a = odd members before it and 1 <= P <= (1 + 1/(3 X0))^a;
  (b) n is at least the smallest member of its residue class mod 2^j that satisfies (a).
A case is closed when
  A: n >= U. Then U T(n) <= k, since every odd member of the run is >= n: a block of one run.
  B: the runs completed so far satisfy U * sum 1/x <= their number of odd members, with x >= n 3^a / 2^i.
  I: only one member of the class is below U. It is followed exactly (the others are case A) until its completed runs
     satisfy the bound with their exact values (I), or a member falls below X0, so it is not a cycle member (X).
Every branch ends by depth 72, since 2^72 > U. Starting at n_1 and taking each case's block of runs in turn covers the
cycle; as in Hercher's proof of Theorem 27 the blocks give sum <= K/U (the unfinished last block costs a bounded
amount, which vanishes when the cycle is traversed t times and t grows).

Exact arithmetic: residues and the values of case I in 128-bit integers. The bounds in double precision, with a
relative slack of 1e-12 that keeps lower bounds lower and upper bounds upper: it is far above the rounding error of the
at most ~150 operations behind each bound (each 1.1e-16), and above the factor (1 + 1/(3 X0))^a <= 1 + 1e-19.

The search is split into the open cases at depth SPLIT (units), run on several threads and logged unit by unit, so a
stopped run resumes where it left off. Usage:
  gcc -O2 -pthread -o hercher29 hercher29.c -lm
  ./hercher29 run LOG THREADS DEADLINE_EPOCH [UNUM] [SPLIT]   the search (resumable; stops at the deadline)
  ./hercher29 sample N THREADS [UNUM] [SPLIT]                N random units: speed and an estimate of the total
  ./hercher29 test E N [UNUM]                                soundness test at X0 = 2^E against exact trajectories
UNUM sets U = UNUM * X0 / 2048 (default 3781; 2731 = Hercher's Theorem 27 with c = 3/4 as a check).
Exit code 1 on any error.
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>

typedef unsigned __int128 u128;
typedef long double ld;
typedef double fl;

static int E = 71, SPLIT = 30;
static long UNUM = 3781;
static u128 X0, U;
static fl X0f, Uf, HODD;
static const fl SLACK = 1e-12;

typedef struct {
    int j, a, kc, kr, runs;
    u128 r, v, p3;          /* n = r mod 2^j, v = T^j(r), p3 = 3^a */
    fl g, h, hmin, Q, Qr;   /* g = 3^a/2^j, h = g (1 + 1/(3 X0))^a, hmin over the values so far;
                               Q, Qr = sum of 1/g over odd members of completed runs / of the current run */
} Node;

typedef struct {
    unsigned long long nodes, A, B, I, X, err;
    int maxj, maxruns, maxint;
} Stats;

enum { OPEN = 0, LA, LB, LI, LX, LERR };

static void setup(int e, long unum) {
    E = e; UNUM = unum;
    X0 = (u128)1 << E;
    U = (u128)UNUM << (E - 11);
    X0f = ldexp(1.0, E);
    Uf = (fl)UNUM * ldexp(1.0, E - 11);
    HODD = 1.5 * (1.0 + 1.0 / (3.0 * X0f));
}

static Node root(void) {
    Node n; memset(&n, 0, sizeof n);
    n.p3 = 1; n.g = n.h = n.hmin = 1.0;
    return n;
}


/* Case I: n is the only member of nd's class below U. Its completed runs are bounded as in case B (odd members
x >= n g); from T^j(n) = v + 3^a (n - r)/2^j on, it is followed exactly. Returns LI or LX (or LERR). */
static int follow(const Node *nd, u128 n, int *runs, int *steps) {
    fl nf = (fl)n;
    fl S = Uf * nd->Q / nf, Sr = Uf * nd->Qr / nf;
    int kc = nd->kc, kr = nd->kr, rr = nd->runs;
    u128 x = nd->v + nd->p3 * ((n - nd->r) >> nd->j);
    const u128 LIM = (u128)1 << 125;
    for (int i = nd->j; i < 100000; i++) {
        if (x < X0) { *runs = rr; *steps = i; return LX; }
        if (x & 1) {
            if (x > LIM) return LERR;
            Sr += Uf / (fl)x; kr++;
            x = (3 * x + 1) >> 1;
        } else {
            if (kr) {
                S += Sr; kc += kr; rr++; Sr = 0; kr = 0;
                if (S * (1 + SLACK) <= (fl)kc) { *runs = rr; *steps = i; return LI; }
            }
            x >>= 1;
        }
    }
    return LERR;
}

/* Decide a node. *nmin = the lower bound (b) on n when it is computed. */
static int decide(const Node *nd, u128 *nmin, int *runs, int *steps) {
    *runs = 0; *steps = 0; *nmin = 0;
    if (nd->j == 0) return OPEN;
    fl lb = X0f / nd->hmin * (1 - SLACK);
    if (lb >= Uf) { *runs = 1; return LA; }
    u128 lbi = (u128)floor(lb), m = (u128)1 << nd->j, n = nd->r;
    if (n < lbi) n += ((lbi - n + m - 1) >> nd->j) << nd->j;
    *nmin = n;
    if (n >= U) { *runs = 1; return LA; }
    if (nd->kc > 0 && Uf * nd->Q * (1 + SLACK) <= (fl)nd->kc * (fl)n) { *runs = nd->runs; return LB; }
    if (n + m >= U) return follow(nd, n, runs, steps);
    return OPEN;
}

static void child(const Node *p, int bit, u128 r, u128 v, Node *c) {
    *c = *p; c->r = r; c->j = p->j + 1;
    if (bit) {
        c->Qr = p->Qr + 1.0 / p->g; c->kr = p->kr + 1;
        c->v = (3 * v + 1) >> 1; c->a = p->a + 1; c->p3 = p->p3 * 3;
        c->g = p->g * 1.5; c->h = p->h * HODD;
    } else {
        if (p->kr) { c->Q = p->Q + p->Qr; c->kc = p->kc + p->kr; c->runs = p->runs + 1; c->Qr = 0; c->kr = 0; }
        c->v = v >> 1; c->g = p->g * 0.5; c->h = p->h * 0.5;
        if (c->h < c->hmin) c->hmin = c->h;
    }
}

/* The two children of nd: the one whose bit is the parity of v keeps r; the other is r + 2^j with value v + 3^a. */
static int children(const Node *nd, Node out[2]) {
    int b0 = (int)(nd->v & 1), k = 0;
    u128 m = (u128)1 << nd->j;
    for (int t = 0; t < 2; t++) {
        int bit = t ? !b0 : b0;
        if (nd->j == 0 && bit == 0) continue;          /* n is odd */
        child(nd, bit, t ? nd->r + m : nd->r, t ? nd->v + nd->p3 : nd->v, &out[k++]);
    }
    return k;
}

static volatile int stop_flag = 0;
static time_t deadline = 0;

static void record(Stats *st, int res, int runs, int steps) {
    switch (res) {
    case LA: st->A++; break;
    case LB: st->B++; break;
    case LI: st->I++; if (steps > st->maxint) st->maxint = steps; break;
    case LX: st->X++; if (steps > st->maxint) st->maxint = steps; break;
    default: st->err++;
    }
    if (res != LX && runs > st->maxruns) st->maxruns = runs;
}

static void dfs(const Node *nd, Stats *st) {
    st->nodes++;
    if (nd->j > st->maxj) st->maxj = nd->j;
    if ((st->nodes & 0xFFFFF) == 0 && deadline && time(NULL) >= deadline) stop_flag = 1;
    if (stop_flag) return;
    u128 nmin; int runs, steps;
    int res = decide(nd, &nmin, &runs, &steps);
    if (res != OPEN) { record(st, res, runs, steps); return; }
    if (nd->j >= 100) { st->err++; return; }
    Node c[2]; int k = children(nd, c);
    for (int i = 0; i < k; i++) dfs(&c[i], st);
}

/* The units: open nodes at depth SPLIT, in a fixed order. Leaves above SPLIT go into *top. */
static Node *units; static long nunits, capunits;
static void collect(const Node *nd, Stats *top) {
    top->nodes++;
    if (nd->j > top->maxj) top->maxj = nd->j;
    u128 nmin; int runs, steps;
    int res = decide(nd, &nmin, &runs, &steps);
    if (res != OPEN) { record(top, res, runs, steps); return; }
    if (nd->j == SPLIT) {
        top->nodes--;                                  /* counted again in its unit */
        if (nunits == capunits) { capunits = capunits ? 2 * capunits : 1 << 16; units = realloc(units, capunits * sizeof(Node)); }
        units[nunits++] = *nd; return;
    }
    Node c[2]; int k = children(nd, c);
    for (int i = 0; i < k; i++) collect(&c[i], top);
}

static void add(Stats *t, const Stats *s) {
    t->nodes += s->nodes; t->A += s->A; t->B += s->B; t->I += s->I; t->X += s->X; t->err += s->err;
    if (s->maxj > t->maxj) t->maxj = s->maxj;
    if (s->maxruns > t->maxruns) t->maxruns = s->maxruns;
    if (s->maxint > t->maxint) t->maxint = s->maxint;
}

static void show(const char *label, const Stats *s) {
    printf("%s: nodes %llu; closed A %llu, B %llu, I %llu, X (not a cycle member) %llu; errors %llu; "
           "max depth %d, max block %d runs, max exact steps %d\n",
           label, s->nodes, s->A, s->B, s->I, s->X, s->err, s->maxj, s->maxruns, s->maxint);
}

/* ---------- threads ---------- */
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static long *order; static long norder, next_i;
static char *done; static FILE *logfp;
static Stats total;
static long finished;

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&mu);
        long i = -1;
        while (next_i < norder && i < 0) { long u = order[next_i++]; if (!done || !done[u]) i = u; }
        pthread_mutex_unlock(&mu);
        if (i < 0 || stop_flag) return NULL;
        Stats st; memset(&st, 0, sizeof st);
        dfs(&units[i], &st);
        if (stop_flag) return NULL;                     /* unit unfinished: not logged */
        pthread_mutex_lock(&mu);
        add(&total, &st); finished++;
        if (logfp) {
            fprintf(logfp, "u %ld %llu %llu %llu %llu %llu %llu %d %d %d\n", i, st.nodes, st.A, st.B, st.I, st.X, st.err,
                    st.maxj, st.maxruns, st.maxint);
            fflush(logfp);
        }
        pthread_mutex_unlock(&mu);
    }
}

static void run_threads(int nt) {
    pthread_t th[64];
    if (nt > 64) nt = 64;
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
}

static unsigned long long rng = 0x9E3779B97F4A7C15ULL;
static unsigned long long next64(void) {          /* splitmix64 */
    unsigned long long z = (rng += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

/* ---------- test: walk exact numbers down the tree and check each leaf's claim against their trajectories ---------- */
static ld exact_block(u128 n, int g, int *ok_members, int depth) {   /* U * sum over g runs of 1/x, minus their odd count */
    u128 x = n; ld S = 0; int k = 0, rr = 0, kr = 0; *ok_members = 1;
    for (int i = 0; i < 100000 && (rr < g || i <= depth); i++) {
        if (x < X0 && i <= depth) *ok_members = 0;
        if (x & 1) { if (rr < g) { S += Uf / (ld)x; kr++; } x = (3 * x + 1) >> 1; }
        else { if (kr) { k += kr; kr = 0; rr++; } x >>= 1; }
    }
    return S - k;
}

static int falls_below(u128 n, int steps) {      /* does a member T^i(n), i <= steps, fall below X0? */
    u128 x = n;
    for (int i = 0; i <= steps; i++) { if (x < X0) return 1; x = (x & 1) ? (3 * x + 1) >> 1 : x >> 1; }
    return 0;
}

static int test(long N) {
    long checked = 0, invalid = 0, bad = 0, terras = 0;
    u128 span = 2 * U - X0;
    long count = E <= 24 ? (long)((2 * U - X0) / 2) : N;
    for (long t = 0; t < count; t++) {
        u128 n = E <= 24 ? X0 + 1 + 2 * (u128)t : X0 + ((((u128)next64() << 64) | next64()) % span);
        n |= 1;
        Node nd = root(), c[2]; u128 x = n, nmin; int runs, steps, res;
        for (;;) {
            res = decide(&nd, &nmin, &runs, &steps);
            if (res != OPEN) break;
            int k = children(&nd, c), pick = -1;
            u128 want = n & ((((u128)1) << (nd.j + 1)) - 1);
            for (int i = 0; i < k; i++) if (c[i].r == want) pick = i;
            if (pick < 0) { terras++; break; }
            int bit = c[pick].a > nd.a;                   /* the bit this child took */
            if (bit != (int)(x & 1)) terras++;
            x = (x & 1) ? (3 * x + 1) >> 1 : x >> 1;
            nd = c[pick];
        }
        if (res == OPEN) continue;
        checked++;
        int okm; ld ex;
        if (res == LI || res == LX) {
            if (n == nmin) {                          /* checked against the exact trajectory, not against follow() */
                if (res == LX) { if (!falls_below(n, steps)) bad++; continue; }
                ex = exact_block(n, runs, &okm, nd.j);
                if (!okm) invalid++; else if (ex > 1e-12L) bad++;
                continue;
            }
            if (n < nmin + ((u128)1 << nd.j)) { exact_block(n, 1, &okm, nd.j); if (okm) bad++; else invalid++; continue; }
            res = LA; runs = 1;
        }
        ex = exact_block(n, runs, &okm, nd.j);
        if (!okm) { invalid++; continue; }             /* a member < X0 within the bits used: not a cycle member */
        if (n < nmin) { bad++; continue; }             /* the lower bound (b) failed */
        if (res == LA && n < U) { bad++; continue; }
        if (ex > 1e-12L) bad++;                        /* the block's claim fails for this n */
    }
    printf("test E=%d U=%ld*2^%d: %ld numbers reached a leaf, %ld of them not cycle members, %ld violations, %ld Terras mismatches\n",
           E, UNUM, E - 11, checked, invalid, bad, terras);
    return (bad || terras) ? 1 : 0;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: see the comment at the top\n"); return 2; }
    const char *mode = argv[1];
    if (!strcmp(mode, "test")) {
        if (argc < 4) return 2;
        setup(atoi(argv[2]), argc > 4 ? atol(argv[4]) : 3781);
        return test(atol(argv[3]));
    }
    int isrun = !strcmp(mode, "run");
    if (!isrun && strcmp(mode, "sample")) return 2;
    int base = isrun ? 5 : 4;                          /* position of UNUM: run has the deadline before it */
    if (argc < base) return 2;
    setup(71, argc > base ? atol(argv[base]) : 3781);
    if (argc > base + 1) SPLIT = atoi(argv[base + 1]);
    int nt = atoi(argv[3]);
    Stats top; memset(&top, 0, sizeof top);
    Node r = root();
    time_t t0 = time(NULL);
    collect(&r, &top);
    printf("U = %ld * 2^60, X0 = 2^71, split depth %d: %ld units; above the split ", UNUM, SPLIT, nunits);
    show("", &top);
    fflush(stdout);
    order = malloc(nunits * sizeof(long));
    if (isrun) {
        deadline = (time_t)atoll(argv[4]);
        done = calloc(nunits, 1);
        FILE *f = fopen(argv[2], "r");
        long prev = 0;
        if (f) {
            char line[512]; long i; Stats s;
            while (fgets(line, sizeof line, f)) {
                memset(&s, 0, sizeof s);
                if (sscanf(line, "u %ld %llu %llu %llu %llu %llu %llu %d %d %d", &i, &s.nodes, &s.A, &s.B, &s.I, &s.X, &s.err,
                           &s.maxj, &s.maxruns, &s.maxint) == 10 && i >= 0 && i < nunits && !done[i]) {
                    done[i] = 1; add(&total, &s); prev++;
                }
            }
            fclose(f);
        }
        printf("resuming: %ld of %ld units already done\n", prev, nunits); fflush(stdout);
        logfp = fopen(argv[2], "a");
        for (long i = 0; i < nunits; i++) order[i] = i;
        norder = nunits;
        finished = prev;
        run_threads(nt);
        fclose(logfp);
        Stats all = total; add(&all, &top);
        printf("%s after %lld s: %ld of %ld units done\n", stop_flag ? "STOPPED at the deadline" : "FINISHED",
               (long long)(time(NULL) - t0), finished, nunits);
        show("total", &all);
        if (!stop_flag && finished == nunits)
            printf(all.err ? "RESULT: errors, no conclusion\n" : "RESULT: every case closed; the claim holds for U = %ld * 2^60\n", UNUM);
        return all.err ? 1 : 0;
    }
    long N = atol(argv[2]);
    if (N > nunits) N = nunits;
    for (long i = 0; i < nunits; i++) order[i] = i;
    for (long i = nunits - 1; i > 0; i--) { long k = (long)(next64() % (unsigned long long)(i + 1)), t = order[i]; order[i] = order[k]; order[k] = t; }
    norder = N;
    run_threads(nt);
    double secs = difftime(time(NULL), t0);
    show("sample", &total);
    printf("sample of %ld units in %.0f s: mean %.3g nodes per unit; estimated total %.3g nodes, %.3g thread-hours "
           "at this sample's speed\n", N, secs, (double)total.nodes / N, (double)total.nodes / N * nunits,
           secs * nt / 3600.0 * nunits / N);
    return total.err ? 1 : 0;
}
