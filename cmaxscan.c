/*
 * cmaxscan.c -- fast candidate scan for cmax.py (notes 2.9, 2.14).
 *
 * For every n in [3, B) it needs k(n), m(n) (odd and even steps until the first 4) and
 * ln P(n) = (m+2) ln 2 - k ln 3 - ln n. Doubling n keeps k and P, so only odd n are scanned:
 *  - "A" candidates for M_k(B): odd n < B whose ln P is within EPS of the best for its k
 *    (an even n has the same P as its odd part, which is smaller);
 *  - "T" candidates for M'_j: odd o < B, 3 not dividing o, represented by its unique doubling
 *    v = o 2^s in [B/2, B) (same k and P, m + s);
 *  - "N" lines: for k <= KN, the smallest odd n with each pair (k, m) (cmax.py rebuilds the
 *    smallest n of every pair from these, n_min(k, m) = min over m' <= m of o(k, m') 2^(m - m')).
 * cmax.py --scan-file reads the output and decides every maximum exactly (fractions) and every
 * bound with interval arithmetic; this program only has to keep every n that could be a maximum.
 * Floating-point ln P has error far below EPS = 1e-9 (long double), so no maximum is lost.
 *
 * Memory: k and m (uint16) for odd n < T = min(B, TMAX); larger n follow their trajectory until it
 * drops below T. Values are checked before each 3x+1 and continue in 128-bit arithmetic if needed.
 *
 *   gcc -O3 -march=native -pthread -o cmaxscan cmaxscan.c -lm
 *   ./cmaxscan B [threads [T]] > scan_B.txt     (T: smaller table, for testing)
 */
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define KMAX 2048         /* odd steps; far above anything below 10^12 */
#define MMAX 8192
#define CAP 64            /* candidates kept per k (exact ties are rare: only doublings tie) */
#define KN 12             /* N lines for k <= KN */
#define EPS 1e-9L
#define TMAX 1000000000ULL

typedef unsigned __int128 u128;

static uint64_t B, T;
static uint16_t *TK, *TM;  /* index (n - 1) / 2 for odd n < T */
static long double LN2, LN3;

typedef struct {
    long double best[KMAX];
    int cnt[KMAX];
    uint64_t n[KMAX][CAP];
    uint16_t m[KMAX][CAP];
    long double lp[KMAX][CAP];
    int overflow;
} Cands;

typedef struct {
    Cands A, Tc;
    uint64_t nmin[KN + 1][MMAX];
    uint64_t scanned, wide;
    int kmax, mmax;
} Local;

static void cand_init(Cands *c) {
    for (int k = 0; k < KMAX; k++) { c->best[k] = -1e30L; c->cnt[k] = 0; }
    c->overflow = 0;
}

static void cand_add(Cands *c, int k, uint64_t n, int m, long double lp) {
    if (lp < c->best[k] - EPS) return;
    if (lp > c->best[k]) {
        c->best[k] = lp;
        int j = 0; /* drop entries that fell out of the window */
        for (int i = 0; i < c->cnt[k]; i++)
            if (c->lp[k][i] >= lp - EPS) {
                c->n[k][j] = c->n[k][i]; c->m[k][j] = c->m[k][i]; c->lp[k][j] = c->lp[k][i]; j++;
            }
        c->cnt[k] = j;
    }
    if (c->cnt[k] >= CAP) { c->overflow = 1; return; }
    int i = c->cnt[k]++;
    c->n[k][i] = n; c->m[k][i] = (uint16_t)m; c->lp[k][i] = lp;
}

/* k, m of odd n >= 3 via its trajectory down below 'lim' (lim <= T), then the table. */
static void km_of(uint64_t n, uint64_t lim, int *kk, int *mm, uint64_t *wide) {
    uint64_t x = n;
    int k = 0, m = 0;
    for (;;) {
        if (x & 1) {
            if (x > (UINT64_MAX - 1) / 3) { /* 3x+1 would overflow: continue in 128 bits */
                u128 y = x;
                (*wide)++;
                do { /* at least one step, then until 3y+1 fits in 64 bits again */
                    if (y & 1) { y = 3 * y + 1; k++; } else { y >>= 1; m++; }
                } while (y > (u128)((UINT64_MAX - 1) / 3));
                x = (uint64_t)y;
                continue;
            }
            x = 3 * x + 1; k++;
        } else { x >>= 1; m++; }
        if (x == 4 || x < lim) break;
    }
    if (x == 4) { *kk = k; *mm = m; return; }
    int s = __builtin_ctzll(x);
    uint64_t o = x >> s;
    if (o == 1) { *kk = k; *mm = m + s - 2; return; } /* 2^s, s >= 3, reaches 4 */
    *kk = k + TK[(o - 1) / 2];
    *mm = m + s + TM[(o - 1) / 2];
}

static void build_table(void) {
    uint64_t w = 0;
    TK[0] = TM[0] = 0; /* n = 1: unused */
    for (uint64_t n = 3; n < T; n += 2) {
        int k, m;
        km_of(n, n, &k, &m, &w);
        if (k >= 65536 || m >= 65536) { fprintf(stderr, "table overflow at %llu\n", (unsigned long long)n); exit(2); }
        TK[(n - 1) / 2] = (uint16_t)k;
        TM[(n - 1) / 2] = (uint16_t)m;
    }
}

static uint64_t next_chunk = 3;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
#define CHUNK (1ULL << 22)

static void *worker(void *arg) {
    Local *L = (Local *)arg;
    for (;;) {
        pthread_mutex_lock(&mu);
        uint64_t lo = next_chunk;
        next_chunk += CHUNK;
        pthread_mutex_unlock(&mu);
        if (lo >= B) break;
        uint64_t hi = lo + CHUNK < B ? lo + CHUNK : B;
        if (!(lo & 1)) lo++;
        for (uint64_t n = lo; n < hi; n += 2) {
            int k, m;
            if (n < T) { k = TK[(n - 1) / 2]; m = TM[(n - 1) / 2]; }
            else km_of(n, T, &k, &m, &L->wide);
            if (k >= KMAX || m + 64 >= MMAX) { fprintf(stderr, "KMAX/MMAX too small at %llu\n", (unsigned long long)n); exit(2); }
            L->scanned++;
            if (k > L->kmax) L->kmax = k;
            if (m > L->mmax) L->mmax = m;
            long double lp = (m + 2) * LN2 - k * LN3 - logl((long double)n);
            cand_add(&L->A, k, n, m, lp);
            if (n % 3 != 0) {
                uint64_t v = n;
                int s = 0;
                while (v < B / 2) { v <<= 1; s++; } /* v in [floor(B/2), B), as in cmax.py */
                if (v < B) cand_add(&L->Tc, k, v, m + s, lp);
            }
            if (k <= KN && n < L->nmin[k][m]) L->nmin[k][m] = n;
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: cmaxscan B [threads]\n"); return 1; }
    if (!strcmp(argv[1], "km") && argc > 2) { /* test hook: k, m of one odd n via a 10^6 table */
        LN2 = logl(2.0L); LN3 = logl(3.0L);
        B = T = 1000000;
        TK = malloc(sizeof(uint16_t) * (T / 2 + 1)); TM = malloc(sizeof(uint16_t) * (T / 2 + 1));
        build_table();
        for (int i = 2; i < argc; i++) {
            uint64_t n = strtoull(argv[i], NULL, 10), w = 0;
            int k, m;
            if (n < T) { k = TK[(n - 1) / 2]; m = TM[(n - 1) / 2]; } else km_of(n, T, &k, &m, &w);
            printf("%llu %d %d wide=%llu\n", (unsigned long long)n, k, m, (unsigned long long)w);
        }
        return 0;
    }
    B = strtoull(argv[1], NULL, 10);
    int nt = argc > 2 ? atoi(argv[2]) : 8;
    if (B < 16) { fprintf(stderr, "B too small\n"); return 1; }
    T = B < TMAX ? B : TMAX;
    if (argc > 3) { uint64_t t = strtoull(argv[3], NULL, 10); if (t >= 16 && t < T) T = t; } /* test hook */
    LN2 = logl(2.0L);
    LN3 = logl(3.0L);
    TK = malloc(sizeof(uint16_t) * (T / 2 + 1));
    TM = malloc(sizeof(uint16_t) * (T / 2 + 1));
    if (!TK || !TM) { fprintf(stderr, "out of memory\n"); return 2; }
    build_table();
    Local *Ls = malloc(sizeof(Local) * nt);
    pthread_t *th = malloc(sizeof(pthread_t) * nt);
    for (int t = 0; t < nt; t++) {
        cand_init(&Ls[t].A); cand_init(&Ls[t].Tc);
        for (int k = 0; k <= KN; k++) for (int m = 0; m < MMAX; m++) Ls[t].nmin[k][m] = UINT64_MAX;
        Ls[t].scanned = Ls[t].wide = 0; Ls[t].kmax = Ls[t].mmax = 0;
        pthread_create(&th[t], NULL, worker, &Ls[t]);
    }
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    /* merge into thread 0 */
    Local *R = &Ls[0];
    for (int t = 1; t < nt; t++) {
        Local *S = &Ls[t];
        for (int k = 0; k < KMAX; k++) {
            for (int i = 0; i < S->A.cnt[k]; i++) cand_add(&R->A, k, S->A.n[k][i], S->A.m[k][i], S->A.lp[k][i]);
            for (int i = 0; i < S->Tc.cnt[k]; i++) cand_add(&R->Tc, k, S->Tc.n[k][i], S->Tc.m[k][i], S->Tc.lp[k][i]);
        }
        R->A.overflow |= S->A.overflow; R->Tc.overflow |= S->Tc.overflow;
        for (int k = 0; k <= KN; k++) for (int m = 0; m < MMAX; m++)
            if (S->nmin[k][m] < R->nmin[k][m]) R->nmin[k][m] = S->nmin[k][m];
        R->scanned += S->scanned; R->wide += S->wide;
        if (S->kmax > R->kmax) R->kmax = S->kmax;
        if (S->mmax > R->mmax) R->mmax = S->mmax;
    }
    if (R->A.overflow || R->Tc.overflow) { fprintf(stderr, "candidate list overflow; raise CAP\n"); return 3; }
    printf("# cmaxscan B=%llu T=%llu threads=%d odd_scanned=%llu wide=%llu kmax=%d mmax=%d eps=1e-9\n",
           (unsigned long long)B, (unsigned long long)T, nt, (unsigned long long)R->scanned,
           (unsigned long long)R->wide, R->kmax, R->mmax);
    for (int k = 0; k < KMAX; k++) {
        for (int i = 0; i < R->A.cnt[k]; i++)
            if (R->A.lp[k][i] >= R->A.best[k] - EPS)
                printf("A %d %llu %d\n", k, (unsigned long long)R->A.n[k][i], R->A.m[k][i]);
        for (int i = 0; i < R->Tc.cnt[k]; i++)
            if (R->Tc.lp[k][i] >= R->Tc.best[k] - EPS)
                printf("T %d %llu %d\n", k, (unsigned long long)R->Tc.n[k][i], R->Tc.m[k][i]);
    }
    for (int k = 0; k <= KN; k++) for (int m = 0; m < MMAX; m++)
        if (R->nmin[k][m] != UINT64_MAX) printf("N %d %d %llu\n", k, m, (unsigned long long)R->nmin[k][m]);
    return 0;
}
