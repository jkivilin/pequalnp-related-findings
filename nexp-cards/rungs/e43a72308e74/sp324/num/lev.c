/* lev.c: pair-plane levels for the polynomial basis of K = F2[x]/(x^n + x^k + 1).
   For every t != 0 and every level j: N_j(t) = #{x != 0 : x & tx = 0, tx != 0, |x| + |tx| = j},
   so R(t) = 1 + sum_j N_j(t) 2^-j.  Enumerates the 3^n disjoint pairs (x, y), t = y / x.
   Usage: lev n k nthreads outprefix
   Writes outprefix.lev (text summary) and outprefix.bin (per t: uint64 S(t) = 2^n (R(t) - 1),
   uint8 wmin(t) (255 if none), uint8 |t|, uint8 |1/t|). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

static int n, k; static uint32_t f, mask, q, N;
static uint32_t *lg, *ex;

static uint32_t pmul(uint32_t a, uint32_t b) {         /* a * b mod f, a, b < 2^n */
    uint64_t r = 0;
    for (int i = 0; i < n; i++) if ((b >> i) & 1) r ^= (uint64_t)a << i;
    for (int i = 2 * n - 2; i >= n; i--) if ((r >> i) & 1) r ^= (uint64_t)f << (i - n);
    return (uint32_t)r;
}
static int pdeg(uint64_t a) { return a ? 63 - __builtin_clzll(a) : -1; }
static uint64_t pmod(uint64_t a, uint64_t b) {
    int db = pdeg(b);
    while (pdeg(a) >= db) a ^= b << (pdeg(a) - db);
    return a;
}
static int irreducible(uint64_t F, int deg) {
    for (uint64_t g = 2; pdeg(g) <= deg / 2; g++) if (pmod(F, g) == 0) return 0;
    return 1;
}
static uint32_t ppow(uint32_t a, uint64_t e) {
    uint32_t r = 1;
    while (e) { if (e & 1) r = pmul(r, a); a = pmul(a, a); e >>= 1; }
    return r;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage\n"); return 1; }
    n = atoi(argv[1]); k = atoi(argv[2]); int nth = atoi(argv[3]); const char *pre = argv[4];
    f = (1u << n) | (1u << k) | 1u; q = 1u << n; mask = q - 1; N = q - 1;
    if (!irreducible(f, n)) { fprintf(stderr, "not irreducible\n"); return 2; }
    /* generator: g with g^(N/p) != 1 for all primes p | N */
    uint32_t primes[64]; int np = 0; uint32_t m = N;
    for (uint32_t p = 2; (uint64_t)p * p <= m; p++) if (m % p == 0) { primes[np++] = p; while (m % p == 0) m /= p; }
    if (m > 1) primes[np++] = m;
    uint32_t g = 2;
    for (;; g++) { int ok = 1; for (int i = 0; i < np; i++) if (ppow(g, N / primes[i]) == 1) { ok = 0; break; } if (ok) break; }
    lg = calloc(q, 4); ex = calloc(2 * (size_t)N + 2, 4);
    uint32_t v = 1;
    for (uint32_t i = 0; i < N; i++) { ex[i] = v; lg[v] = i; v = pmul(v, g); }
    if (v != 1) { fprintf(stderr, "bad generator\n"); return 3; }
    for (uint32_t i = 0; i < N; i++) ex[N + i] = ex[i];
    int L = n + 1;
    uint32_t *cnt = calloc((size_t)q * L, 4);
    if (!cnt) return 4;
    omp_set_num_threads(nth);
    #pragma omp parallel for schedule(dynamic, 64)
    for (uint32_t x = 1; x < q; x++) {
        uint32_t comp = ~x & mask; int wx = __builtin_popcount(x); uint32_t lx = lg[x];
        for (uint32_t y = comp; y; y = (y - 1) & comp) {
            uint32_t t = ex[lg[y] + N - lx];
            int j = wx + __builtin_popcount(y);
            #pragma omp atomic
            cnt[(size_t)t * L + j]++;
        }
    }
    /* per-t data */
    char fn[512]; snprintf(fn, sizeof fn, "%s.bin", pre);
    FILE *fb = fopen(fn, "wb");
    snprintf(fn, sizeof fn, "%s.lev", pre);
    FILE *fl = fopen(fn, "w");
    double *sq = calloc(L, sizeof(double)); double *D = calloc(L, sizeof(double));
    double *hi = calloc(L + 1, sizeof(double));   /* hi[w] = sum_{t != 0} R^{>w}(t)^2 */
    for (uint32_t t = 0; t < q; t++) {
        if (t) {
            double suf = 0;
            for (int w = L - 1; w >= 0; w--) {
                hi[w] += suf * suf;
                suf += (double)cnt[(size_t)t * L + w] / (double)(1ull << w);
            }
        }
        uint64_t S = 0; uint8_t wmin = 255;
        for (int j = 0; j < L; j++) {
            uint64_t c = cnt[(size_t)t * L + j];
            if (t) { sq[j] += (double)c * c; D[j] += c; }
            S += c << (n - j);
            if (c && wmin == 255) wmin = j;
        }
        uint8_t wt = __builtin_popcount(t), wi = t ? __builtin_popcount(ex[N - lg[t]]) : 0;
        fwrite(&S, 8, 1, fb); fwrite(&wmin, 1, 1, fb); fwrite(&wt, 1, 1, fb); fwrite(&wi, 1, 1, fb);
    }
    fprintf(fl, "n %d k %d generator 0x%x\n", n, k, g);
    fprintf(fl, "# j D_j sum_t N_j(t)^2 rho_j=(sumsq-D)/(D^2/(q-2))\n");
    for (int j = 0; j < L; j++) {
        double rho = D[j] > 0 ? (sq[j] - D[j]) / (D[j] * D[j] / (double)(q - 2)) : 0;
        fprintf(fl, "%d %.0f %.0f %.6f\n", j, D[j], sq[j], rho);
    }
    fprintf(fl, "# w sum_{t!=0} R^{>w}(t)^2 / 2^n  (R^{>w}: pairs x != 0 of total weight > w)\n");
    for (int w = 0; w < L; w++) fprintf(fl, "hi %d %.6f\n", w, hi[w] / (double)q);
    fclose(fb); fclose(fl);
    return 0;
}
