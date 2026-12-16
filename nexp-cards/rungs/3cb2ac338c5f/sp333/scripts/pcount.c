/* Pattern count of card 3cb2ac338c5f, C version.
 *
 * K = GF(2^N) (N even, N <= 12), m = N/2.  For an unordered F2-basis B the
 * m-subsets of B fall into classes J ~ J' iff span(e_J') = c span(e_J), c in K*.
 * P(B, I) is the size of the class of I, so max_I P(B, I) = largest class.
 *
 * Modes:
 *   exh                 all unordered bases containing 1 (WLOG: scaling B and U
 *                       by one c in K* keeps every J(d)), print histogram of
 *                       the largest class size and extremal bases.
 *   hill SEED ITERS R   R restarts of hill-climbing (replace one basis element).
 *   eval e1 .. eN       evaluate one basis (decimal ints, polynomial basis model).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#ifndef N
#define N 6
#endif
#define M (N / 2)
#define Q (1 << N)

#if N == 4
#define POLY 0x13
#elif N == 6
#define POLY 0x43
#elif N == 8
#define POLY 0x11D
#elif N == 10
#define POLY 0x409
#elif N == 12
#define POLY 0x1053
#endif

static uint16_t mult[Q][Q];
static int nsub;
static uint16_t subs[4096];   /* m-subsets as masks */
static int subidx[Q];          /* mask -> index */

static int gmul(int a, int b)
{
    int r = 0;
    while (b) {
        if (b & 1)
            r ^= a;
        b >>= 1;
        a <<= 1;
        if (a >> N)
            a ^= POLY;
    }
    return r;
}

/* coordinate table: coord[x] = mask of basis indices; returns 0 if dependent */
static int make_coord(const int *B, uint16_t *coord)
{
    /* Gaussian elimination on [B | I] */
    int vec[N], cm[N];
    int piv[N];
    for (int b = 0; b < N; b++)
        piv[b] = -1;
    int rows = 0;
    for (int j = 0; j < N; j++) {
        int v = B[j], c = 1 << j;
        for (int b = N - 1; b >= 0; b--)
            if ((v >> b & 1) && piv[b] >= 0) {
                v ^= vec[piv[b]];
                c ^= cm[piv[b]];
            }
        if (!v)
            return 0;
        int hb = 31 - __builtin_clz(v);
        /* back-substitute into existing rows */
        for (int r = 0; r < rows; r++)
            if (vec[r] >> hb & 1) {
                vec[r] ^= v;
                cm[r] ^= c;
            }
        vec[rows] = v;
        cm[rows] = c;
        piv[hb] = rows++;
    }
    /* unit vector 1<<b has coords cm[piv[b]] (rows fully reduced) */
    coord[0] = 0;
    for (int x = 1; x < Q; x++) {
        int lb = __builtin_ctz(x);
        coord[x] = coord[x & (x - 1)] ^ cm[piv[lb]];
    }
    return 1;
}

static int par[4096];
static int find(int x)
{
    while (par[x] != x) {
        par[x] = par[par[x]];
        x = par[x];
    }
    return x;
}

/* returns largest class size; fills csize[] per root, and score (sum of squares) */
static int classes(const int *B, long *score, int *best_root)
{
    static uint16_t coord[Q];
    if (!make_coord(B, coord))
        return -1;
    for (int i = 0; i < nsub; i++)
        par[i] = i;
    uint16_t row[N];
    for (int d = 1; d < Q; d++) {
        for (int j = 0; j < N; j++)
            row[j] = coord[mult[d][B[j]]];
        for (int s = 0; s < nsub; s++) {
            int J = subs[s], u = 0;
            while (J) {
                u |= row[__builtin_ctz(J)];
                J &= J - 1;
            }
            if (__builtin_popcount(u) == M) {
                int a = find(s), b = find(subidx[u]);
                if (a != b)
                    par[a] = b;
            }
        }
    }
    static int cnt[4096];
    memset(cnt, 0, sizeof(int) * nsub);
    int best = 0, br = 0;
    long sc = 0;
    for (int s = 0; s < nsub; s++)
        cnt[find(s)]++;
    for (int s = 0; s < nsub; s++) {
        sc += (long)cnt[s] * cnt[s];
        if (cnt[s] > best) {
            best = cnt[s];
            br = s;
        }
    }
    if (score)
        *score = sc;
    if (best_root)
        *best_root = br;
    return best;
}

static void print_basis(const int *B, int root)
{
    printf("B=[");
    for (int j = 0; j < N; j++)
        printf("%d%s", B[j], j + 1 < N ? "," : "");
    printf("] class=");
    for (int s = 0; s < nsub; s++)
        if (find(s) == root) {
            printf("{");
            for (int j = 0; j < N; j++)
                if (subs[s] >> j & 1)
                    printf("%d", j);
            printf("}");
        }
    printf("\n");
}

static void init(void)
{
    for (int a = 0; a < Q; a++)
        for (int b = 0; b < Q; b++)
            mult[a][b] = gmul(a, b);
    nsub = 0;
    for (int x = 0; x < Q; x++)
        if (__builtin_popcount(x) == M) {
            subidx[x] = nsub;
            subs[nsub++] = x;
        }
}

/* exhaustive: B[0] = 1, B[1] < ... < B[N-1], independent */
static long hist[4096];
static int bestP;
static long nb;
static int printed;

static int indep_add(int *span_piv, int v)
{
    for (int b = N - 1; b >= 0; b--)
        if ((v >> b & 1) && span_piv[b])
            v ^= span_piv[b];
    return v;
}

static void rec(int *B, int k, int lo, int *pv)
{
    if (k == N) {
        int root;
        int P = classes(B, NULL, &root);
        hist[P]++;
        nb++;
        if (P > bestP) {
            bestP = P;
            printed = 0;
        }
        if (P == bestP && printed < 5) {
            printf("P=%d ", P);
            print_basis(B, root);
            printed++;
        }
        return;
    }
    for (int x = lo; x < Q; x++) {
        int r = indep_add(pv, x);
        if (!r)
            continue;
        int hb = 31 - __builtin_clz(r);
        pv[hb] = r;
        B[k] = x;
        rec(B, k + 1, x + 1, pv);
        pv[hb] = 0;
    }
}

static uint64_t rs = 88172645463325252ULL;
static uint64_t rnd(void)
{
    rs ^= rs << 13;
    rs ^= rs >> 7;
    rs ^= rs << 17;
    return rs;
}

int main(int argc, char **argv)
{
    init();
    if (argc >= 2 && !strcmp(argv[1], "exh")) {
        int B[N], pv[N];
        memset(pv, 0, sizeof pv);
        B[0] = 1;
        pv[0] = 1;
        rec(B, 1, 2, pv);
        printf("N=%d bases(containing 1)=%ld maxP=%d\nhist:", N, nb, bestP);
        for (int p = 0; p <= nsub; p++)
            if (hist[p])
                printf(" %d:%ld", p, hist[p]);
        printf("\n");
        return 0;
    }
    if (argc >= 2 && !strcmp(argv[1], "eval")) {
        int B[N];
        for (int j = 0; j < N; j++)
            B[j] = atoi(argv[2 + j]);
        int root;
        long sc;
        int P = classes(B, &sc, &root);
        printf("P=%d score=%ld ", P, sc);
        print_basis(B, root);
        return 0;
    }
    if (argc >= 5 && !strcmp(argv[1], "hill")) {
        rs ^= strtoull(argv[2], 0, 10) * 0x9E3779B97F4A7C15ULL;
        long iters = atol(argv[3]);
        int restarts = atoi(argv[4]);
        int gbest = 0;
        for (int r = 0; r < restarts; r++) {
            int B[N];
            long sc;
            int root;
            do {
                for (int j = 0; j < N; j++)
                    B[j] = 1 + rnd() % (Q - 1);
            } while (classes(B, &sc, &root) < 0);
            int P = classes(B, &sc, &root);
            /* objective: P first, then sum of squares */
            for (long it = 0; it < iters; it++) {
                int j = rnd() % N, old = B[j];
                B[j] = 1 + rnd() % (Q - 1);
                long sc2;
                int root2;
                int P2 = classes(B, &sc2, &root2);
                if (P2 < 0 || P2 < P || (P2 == P && sc2 < sc && (rnd() % 8))) {
                    B[j] = old;
                    continue;
                }
                P = P2;
                sc = sc2;
            }
            P = classes(B, &sc, &root);
            if (P >= gbest) {
                gbest = P;
                printf("restart %d P=%d score=%ld ", r, P, sc);
                print_basis(B, root);
                fflush(stdout);
            }
        }
        printf("N=%d best P=%d\n", N, gbest);
        return 0;
    }
    if (argc >= 4 + N && !strcmp(argv[1], "walk")) {
        /* plateau walk from a given basis: accept moves with P2 >= P */
        rs ^= strtoull(argv[2], 0, 10) * 0x9E3779B97F4A7C15ULL;
        long iters = atol(argv[3]);
        int B[N];
        for (int j = 0; j < N; j++)
            B[j] = atoi(argv[4 + j]);
        long sc;
        int root;
        int P = classes(B, &sc, &root), P0 = P, best = P;
        long acc = 0;
        for (long it = 0; it < iters; it++) {
            int j = rnd() % N, old = B[j];
            B[j] = 1 + rnd() % (Q - 1);
            long sc2;
            int root2;
            int P2 = classes(B, &sc2, &root2);
            if (P2 < 0 || P2 < P) {
                B[j] = old;
                continue;
            }
            acc++;
            P = P2;
            if (P > best) {
                best = P;
                printf("improved P=%d at it=%ld ", P, it);
                print_basis(B, root2);
                fflush(stdout);
            }
        }
        printf("N=%d walk start P=%d best P=%d accepted moves=%ld\n", N, P0, best, acc);
        return 0;
    }
    fprintf(stderr, "usage\n");
    return 1;
}
