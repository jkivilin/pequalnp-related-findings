/* Exact max of P for n = 8 (card 3cb2ac338c5f) by orbits of U.
 *
 * P(B, I) = number of members of the orbit K* U (U = span e_I) that are
 * coordinate subspaces of B.  So max P = max over 4-dim U of the largest
 * subfamily F of K* U that has one adapted basis (every member spanned by
 * basis vectors), U in F.  WLOG 1 in U and U is the least member (as a 256-bit
 * set) of {sigma^i(u^-1 U)} over u in U, Frobenius sigma (P is invariant
 * under scaling and Frobenius).
 *
 * Adapted-basis test for a family F (exact): for T a set of members put
 * X_T = intersection of T, Y_T = span of X_T' over T' strictly containing T.
 * Then sum over T of (dim X_T - dim Y_T) >= n always, with equality iff an
 * adapted basis exists (choose a complement of Y_T in X_T for each T).
 * Only T that occur as the exact member-set of some vector contribute.
 *
 * usage: orbit8 THRESH [first last]   reports every U whose best family has
 *        size >= THRESH, and the overall maximum (if >= THRESH).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define N 8
#define M 4
#define Q 256
#define POLY 0x11D

typedef struct {
    uint64_t w[4];
} set256;

static uint8_t mult[Q][Q];
static int frob[Q];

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

static inline int has(const set256 *s, int x) { return s->w[x >> 6] >> (x & 63) & 1; }
static inline void add(set256 *s, int x) { s->w[x >> 6] |= 1ULL << (x & 63); }
static int cmp(const set256 *a, const set256 *b)
{
    for (int i = 3; i >= 0; i--)
        if (a->w[i] != b->w[i])
            return a->w[i] < b->w[i] ? -1 : 1;
    return 0;
}

static set256 span(const int *v, int k)
{
    set256 s;
    memset(&s, 0, sizeof s);
    int elems[Q], ne = 1;
    elems[0] = 0;
    add(&s, 0);
    for (int i = 0; i < k; i++) {
        if (has(&s, v[i]))
            continue;
        int cur = ne;
        for (int j = 0; j < cur; j++) {
            elems[ne] = elems[j] ^ v[i];
            add(&s, elems[ne]);
            ne++;
        }
    }
    return s;
}

static set256 scale(const set256 *s, int c)
{
    set256 r;
    memset(&r, 0, sizeof r);
    for (int x = 0; x < Q; x++)
        if (has(s, x))
            add(&r, mult[c][x]);
    return r;
}

static set256 frobs(const set256 *s)
{
    set256 r;
    memset(&r, 0, sizeof r);
    for (int x = 0; x < Q; x++)
        if (has(s, x))
            add(&r, frob[x]);
    return r;
}

static int inv_[Q];

/* canonical member: min over u in U\0, Frobenius powers, of sigma^i(u^-1 U) */
static set256 canon(const set256 *U)
{
    set256 best;
    int first = 1;
    for (int u = 1; u < Q; u++) {
        if (!has(U, u))
            continue;
        set256 t = scale(U, inv_[u]);
        for (int i = 0; i < N; i++) {
            if (first || cmp(&t, &best) < 0) {
                best = t;
                first = 0;
            }
            t = frobs(&t);
        }
    }
    return best;
}

/* ---------- adapted-basis test ---------- */
static long ntests;
static int coord_ok(const set256 *fam, int k)
{
    ntests++;
    static uint32_t sig[Q];
    static int stamp[1 << 16], stampv = 0;
    int dist[Q], nd = 0;
    stampv++;
    for (int x = 1; x < Q; x++) {
        uint32_t s = 0;
        for (int i = 0; i < k; i++)
            if (has(&fam[i], x))
                s |= 1u << i;
        sig[x] = s;
        if (stamp[s] != stampv) {
            stamp[s] = stampv;
            dist[nd++] = s;
        }
    }
    /* T = empty is always present unless every vector lies in some member;
       handle it explicitly */
    if (stamp[0] != stampv)
        dist[nd++] = 0;
    int sum = 0;
    for (int t = 0; t < nd; t++) {
        uint32_t T = dist[t];
        int cntX = 0, piv[N], rank = 0;
        memset(piv, 0, sizeof piv);
        for (int x = 1; x < Q; x++)
            if ((sig[x] & T) == T)
                cntX++;
        int dimX = 31 - __builtin_clz(cntX + 1);
        for (int x = 1; x < Q && rank < dimX; x++) {
            if ((sig[x] & T) != T || sig[x] == T)
                continue;
            int v = x;
            for (int b = N - 1; b >= 0 && v; b--)
                if (v >> b & 1) {
                    if (piv[b])
                        v ^= piv[b];
                    else {
                        piv[b] = v;
                        rank++;
                        break;
                    }
                }
        }
        sum += dimX - rank;
        if (sum > N)
            return 0;
    }
    return sum == N;
}

/* ---------- branch and bound ---------- */
static int best;
static set256 bestfam[64];
static set256 fam[64];
static long nodes;

static void rec(int k, const set256 *cand, int nc)
{
    nodes++;
    if (k > best) {
        best = k;
        memcpy(bestfam, fam, sizeof(set256) * k);
    }
    set256 *nc2 = malloc(sizeof(set256) * (nc + 1));
    for (int i = 0; i < nc; i++) {
        if (k + (nc - i) <= best)
            break;
        fam[k] = cand[i];
        int n2 = 0;
        for (int j = i + 1; j < nc; j++) {
            fam[k + 1] = cand[j];
            if (coord_ok(fam, k + 2))
                nc2[n2++] = cand[j];
        }
        if (k + 1 + n2 > best)
            rec(k + 1, nc2, n2);
    }
    free(nc2);
}

static void print_set_basis(const set256 *s)
{
    /* print a basis of s */
    int piv[N] = {0};
    printf("<");
    int first = 1;
    for (int x = 1; x < Q; x++) {
        if (!has(s, x))
            continue;
        int v = x, ok = 0;
        for (int b = N - 1; b >= 0 && v; b--)
            if (v >> b & 1) {
                if (piv[b])
                    v ^= piv[b];
                else {
                    piv[b] = v;
                    ok = 1;
                    break;
                }
            }
        if (ok) {
            printf("%s%d", first ? "" : ",", x);
            first = 0;
        }
    }
    printf(">");
}

int main(int argc, char **argv)
{
    int thresh = argc > 1 ? atoi(argv[1]) : 12;
    int lo = argc > 3 ? atoi(argv[2]) : 0, hi = argc > 3 ? atoi(argv[3]) : 1 << 30;
    for (int a = 0; a < Q; a++)
        for (int b = 0; b < Q; b++)
            mult[a][b] = gmul(a, b);
    for (int x = 0; x < Q; x++) {
        frob[x] = mult[x][x];
        for (int y = 1; y < Q; y++)
            if (mult[x][y] == 1)
                inv_[x] = y;
    }
    if (argc > 1 && !strcmp(argv[1], "fam")) {
        /* stdin lines: k then k groups of "d v1 .. vd" (subspace bases); prints coord_ok */
        int k;
        while (scanf("%d", &k) == 1) {
            for (int i = 0; i < k; i++) {
                int d, v[N];
                if (scanf("%d", &d) != 1)
                    return 1;
                for (int j = 0; j < d; j++)
                    if (scanf("%d", &v[j]) != 1)
                        return 1;
                fam[i] = span(v, d);
            }
            printf("%d\n", coord_ok(fam, k));
        }
        return 0;
    }
    /* enumerate 4-dim subspaces containing 1, keep canonical ones */
    static set256 reps[20000];
    int nrep = 0;
    static set256 seen[20000];
    int nseen = 0;
    for (int a = 2; a < Q; a++)
        for (int b = a + 1; b < Q; b++)
            for (int c = b + 1; c < Q; c++) {
                int v[4] = {1, a, b, c};
                set256 s = span(v, 4);
                int cnt = 0;
                for (int i = 0; i < 4; i++)
                    cnt += __builtin_popcountll(s.w[i]);
                if (cnt != 16)
                    continue;
                /* only take the triple that is the lexicographically first
                   basis extension: a = least element of s outside {0,1},
                   b = least outside span(1,a), c = least outside span(1,a,b) */
                int v2[2] = {1, a};
                set256 s2 = span(v2, 2);
                int ok = 1;
                for (int x = 2; x < a; x++)
                    if (has(&s, x)) { ok = 0; break; }
                if (!ok)
                    continue;
                for (int x = 2; x < b && ok; x++)
                    if (has(&s, x) && !has(&s2, x))
                        ok = 0;
                if (!ok)
                    continue;
                int v3[3] = {1, a, b};
                set256 s3 = span(v3, 3);
                for (int x = 2; x < c && ok; x++)
                    if (has(&s, x) && !has(&s3, x))
                        ok = 0;
                if (!ok)
                    continue;
                seen[nseen++] = s;
                set256 cs = canon(&s);
                if (!cmp(&cs, &s))
                    reps[nrep++] = s;
            }
    printf("4-dim subspaces containing 1: %d, orbit reps under scaling+Frobenius: %d\n", nseen, nrep);
    fflush(stdout);
    int gbest = 0;
    for (int r = 0; r < nrep; r++) {
        if (r < lo || r > hi)
            continue;
        set256 U = reps[r];
        /* orbit members cU, distinct */
        static set256 orb[Q];
        int no = 0, stab = 0;
        static int used[Q];
        memset(used, 0, sizeof used);
        for (int c = 1; c < Q; c++) {
            set256 W = scale(&U, c);
            if (!cmp(&W, &U))
                stab++;
        }
        for (int c = 1; c < Q; c++) {
            if (used[c])
                continue;
            set256 W = scale(&U, c);
            for (int s = 1; s < Q; s++) {
                set256 Ws = scale(&U, s);
                if (!cmp(&Ws, &W))
                    used[s] = 1;
            }
            if (cmp(&W, &U))
                orb[no++] = W;
        }
        fam[0] = U;
        best = thresh - 1;
        nodes = 0;
        ntests = 0;
        rec(1, orb, no);
        if (best >= thresh) {
            printf("rep %d stab=%d orbit=%d best=%d nodes=%ld tests=%ld fam:", r, stab, no + 1, best, nodes, ntests);
            for (int i = 0; i < best; i++) {
                printf(" ");
                print_set_basis(&bestfam[i]);
            }
            printf("\n");
        } else
            printf("rep %d stab=%d orbit=%d best<%d nodes=%ld tests=%ld\n", r, stab, no + 1, thresh, nodes, ntests);
        fflush(stdout);
        if (best >= thresh && best > gbest)
            gbest = best;
    }
    printf("overall max (if >= thresh %d): %d\n", thresh, gbest);
    return 0;
}
