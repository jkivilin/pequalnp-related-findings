/* S1 small cases: all words of RM(r,m), m <= 5, with 0 < wt <= 4*2^(m-r).
 * Functions on F_2^m are bitmasks (bit x = f(x)), N = 2^m <= 32 points.
 * For every word: degree, codim of affine hull of the support (= number of independent
 * affine-linear factors), maximal nontrivial Fourier imbalance, invariant key.
 * Words are grouped by an affine-invariant key; per key the first REPS words are printed
 * for the expensive checks (vanishing flats, covers) done in s1_reps.py.
 * Output: one line per key: m r key-fields count rep1 rep2 rep3 (hex masks). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define REPS 3
static int m, r, N;
static uint32_t mono[64];
static int nmono;
static uint32_t flats2[4096]; static int nf2;
static uint32_t flats3[4096]; static int nf3;
static uint32_t hyper[64]; static int nhyp; /* linear hyperplanes {l=0}, l != 0 */

static int popc(uint32_t x) { return __builtin_popcount(x); }

static uint32_t lowmask[6];
static int degree(uint32_t f) {
    uint32_t a = f; int d = -1;
    for (int i = 0; i < m; i++) a ^= (a & lowmask[i]) << (1 << i);
    for (int x = 0; x < N; x++) if (a >> x & 1) { int w = popc(x); if (w > d) d = w; }
    return d;
}

/* affine hull dimension of support: rank of {x - x0 : x in S} */
static int hull_dim(uint32_t f) {
    int x0 = __builtin_ctz(f);
    int bas[8] = {0}; int nb = 0;
    for (int x = 0; x < N; x++) if (f >> x & 1) {
        int v = x ^ x0;
        for (int bit = m - 1; bit >= 0 && v; bit--) if (v >> bit & 1) {
            if (!bas[bit]) { bas[bit] = v; nb++; v = 0; break; }
            v ^= bas[bit];
        }
    }
    return nb;
}

static void gen_flats(void) {
    /* all flats of dim 2 and 3 as masks: enumerate subsets via spans, dedupe */
    nf2 = nf3 = 0;
    for (int a = 1; a < N; a++) for (int b = a + 1; b < N; b++) {
        if ((a ^ b) == 0) continue;
        if (b == (a ^ b)) continue;
        int dir[3] = {a, b, a ^ b};
        (void)dir;
        uint32_t base = 0; int sp[4] = {0, a, b, a ^ b};
        for (int x0 = 0; x0 < N; x0++) {
            base = 0; for (int i = 0; i < 4; i++) base |= 1u << (x0 ^ sp[i]);
            int dup = 0; for (int i = 0; i < nf2; i++) if (flats2[i] == base) { dup = 1; break; }
            if (!dup) flats2[nf2++] = base;
        }
    }
    for (int a = 1; a < N; a++) for (int b = a + 1; b < N; b++) for (int c = b + 1; c < N; c++) {
        int sp[8]; sp[0] = 0; sp[1] = a; sp[2] = b; sp[3] = a ^ b; sp[4] = c; sp[5] = a ^ c; sp[6] = b ^ c; sp[7] = a ^ b ^ c;
        int ok = 1; for (int i = 1; i < 8; i++) if (sp[i] == 0) ok = 0;
        for (int i = 1; i < 8 && ok; i++) for (int j = i + 1; j < 8; j++) if (sp[i] == sp[j]) ok = 0;
        if (!ok) continue;
        for (int x0 = 0; x0 < N; x0++) {
            uint32_t base = 0; for (int i = 0; i < 8; i++) base |= 1u << (x0 ^ sp[i]);
            int dup = 0; for (int i = 0; i < nf3; i++) if (flats3[i] == base) { dup = 1; break; }
            if (!dup) flats3[nf3++] = base;
        }
    }
}

typedef struct { uint64_t key[6]; long count; uint32_t rep[REPS]; int nrep; int w, deg, hd, imb; } Cls;
static Cls *cls; static int ncls, capcls;

#define HB 1048576
static int *htab;

static uint64_t hash6(const uint64_t *k) { uint64_t h = 1469598103934665603ULL; for (int i = 0; i < 6; i++) { h ^= k[i]; h *= 1099511628211ULL; h ^= h >> 29; } return h; }

static void record(uint32_t f) {
    int w = popc(f);
    int deg = degree(f);
    int hd = hull_dim(f);
    /* Fourier: S(l) = sum_{x in S} (-1)^{l.x}; histogram of |S(l)| over l != 0 */
    int fh[33]; memset(fh, 0, sizeof fh); int imb = 0;
    int wh[32];
    for (int x = 0; x < N; x++) wh[x] = (f >> x) & 1;
    for (int len = 1; len < N; len <<= 1)
        for (int i = 0; i < N; i += len << 1)
            for (int j = i; j < i + len; j++) { int u = wh[j], v = wh[j + len]; wh[j] = u + v; wh[j + len] = u - v; }
    for (int l = 1; l < N; l++) {
        int a = wh[l] < 0 ? -wh[l] : wh[l]; fh[a]++;
        if (a < w && a > imb) imb = a;
    }
    int h2[5]; memset(h2, 0, sizeof h2); for (int i = 0; i < nf2; i++) h2[popc(f & flats2[i])]++;
    int h3[9]; memset(h3, 0, sizeof h3); for (int i = 0; i < nf3; i++) h3[popc(f & flats3[i])]++;
    uint64_t k[6]; memset(k, 0, sizeof k);
    k[0] = (uint64_t)w | ((uint64_t)deg << 8) | ((uint64_t)hd << 16) | ((uint64_t)imb << 24);
    /* pack fourier histogram (33 values each < 2^6? counts up to 31 -> 5 bits) */
    for (int i = 0; i <= 32; i++) { int word = 1 + (i * 5) / 64; int sh = (i * 5) % 64; if (sh > 59) { word++; sh = 0; } k[word] ^= ((uint64_t)fh[i]) << sh; k[word] ^= (uint64_t)fh[i] * 0x9E3779B97F4A7C15ULL * (i + 1); }
    for (int i = 0; i < 5; i++) k[4] = k[4] * 1000003ULL + h2[i];
    for (int i = 0; i < 9; i++) k[5] = k[5] * 1000003ULL + h3[i];
    uint64_t h = hash6(k) & (HB - 1);
    while (htab[h] >= 0) {
        Cls *c = &cls[htab[h]];
        if (memcmp(c->key, k, sizeof k) == 0) { c->count++; if (c->nrep < REPS) c->rep[c->nrep++] = f; return; }
        h = (h + 1) & (HB - 1);
    }
    if (ncls == capcls) { capcls = capcls ? 2 * capcls : 1024; cls = realloc(cls, capcls * sizeof(Cls)); }
    Cls *c = &cls[ncls]; memcpy(c->key, k, sizeof k); c->count = 1; c->rep[0] = f; c->nrep = 1;
    c->w = w; c->deg = deg; c->hd = hd; c->imb = imb;
    htab[h] = ncls++;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: m r\n"); return 1; }
    m = atoi(argv[1]); r = atoi(argv[2]); N = 1 << m;
    int W = 4 << (m - r);
    htab = malloc(HB * sizeof(int)); for (int i = 0; i < HB; i++) htab[i] = -1;
    nmono = 0;
    for (int T = 0; T < N; T++) if (popc(T) <= r) {
        uint32_t mk = 0; for (int x = 0; x < N; x++) if ((x & T) == T) mk |= 1u << x;
        mono[nmono++] = mk;
    }
    for (int i = 0; i < m; i++) { lowmask[i] = 0; for (int x = 0; x < N; x++) if (!(x >> i & 1)) lowmask[i] |= 1u << x; }
    gen_flats();
    uint32_t f = 0; uint64_t total = 1ULL << nmono; long nw = 0;
    for (uint64_t i = 1; i < total; i++) {
        int b = __builtin_ctzll(i); f ^= mono[b];
        if (f && popc(f) <= W) { record(f); nw++; }
    }
    fprintf(stderr, "m=%d r=%d monomials=%d words(0<wt<=%d)=%ld classes=%d flats2=%d flats3=%d\n", m, r, nmono, W, nw, ncls, nf2, nf3);
    for (int i = 0; i < ncls; i++) {
        Cls *c = &cls[i];
        printf("%d %d w=%d deg=%d hulldim=%d imb=%d count=%ld reps", m, r, c->w, c->deg, c->hd, c->imb, c->count);
        for (int j = 0; j < c->nrep; j++) printf(" %08x", c->rep[j]);
        printf("\n");
    }
    return 0;
}
