/* Exact degree-B polynomial calculus closure over F2, multilinear form.
   Input (stdin): "v B G", then G generators, each "n m1 ... mn" (monomials as variable bitmasks, v <= 63, multilinear, degree <= B).
   Output: for each k = 0..B the number of monomials of degree <= k and dim(C_B(F) ∩ P_<=k) (multilinear representatives).
   Rows are kept in echelon form for a degree-graded monomial order, so the elements of the closure of degree <= k are
   exactly the span of the basis rows whose leading monomial has degree <= k. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int v, B; static long N, W; static long off[70]; static u64 binom[70][70];
static u64 *mono; static unsigned char *mdeg; static u64 **piv; static long *queue, qh, qt;
static long idx(u64 m){ int d = __builtin_popcountll(m); long r = 0; int t = 1; while (m){ int p = __builtin_ctzll(m); r += binom[p][t]; t++; m &= m - 1; } return off[d] + r; }
static long top(const u64 *r, long w){ for (long i = w - 1; i >= 0; i--) if (r[i]) return i * 64 + 63 - __builtin_clzll(r[i]); return -1; }
static long nb = 0;
static void reduce_insert(u64 *r){
    long w = W;
    for (;;){
        long h = top(r, w); if (h < 0){ free(r); return; }
        w = h / 64 + 1;
        if (!piv[h]){ piv[h] = realloc(r, w * 8); nb++; if (mdeg[h] < B) queue[qt++] = h; return; }
        const u64 *p = piv[h]; for (long i = 0; i < w; i++) r[i] ^= p[i];
    }
}
int main(void){
    int G; if (scanf("%d %d %d", &v, &B, &G) != 3) return 1;
    for (int n = 0; n < 70; n++){ binom[n][0] = 1; for (int k = 1; k < 70; k++) binom[n][k] = n ? binom[n-1][k-1] + binom[n-1][k] : 0; }
    N = 0; for (int d = 0; d <= B; d++){ off[d] = N; N += binom[v][d]; } off[B + 1] = N; W = (N + 63) / 64;
    mono = malloc(N * 8); mdeg = malloc(N); piv = calloc(N, sizeof *piv); queue = malloc(N * sizeof *queue);
    for (int d = 0; d <= B; d++){
        if (d == 0){ mono[off[0]] = 0; mdeg[off[0]] = 0; continue; }
        u64 m = (1ull << d) - 1; long i = off[d];
        for (;;){ mono[i] = m; mdeg[i] = d; i++; if (i == off[d + 1]) break; u64 c = m & -m, r = m + c; m = (((r ^ m) >> 2) / c) | r; }
    }
    for (long i = 0; i < N; i++) if (idx(mono[i]) != i){ fprintf(stderr, "index error\n"); return 1; }
    for (int g = 0; g < G; g++){
        int n; if (scanf("%d", &n) != 1) return 1; u64 *r = calloc(W, 8);
        for (int j = 0; j < n; j++){ unsigned long long m; if (scanf("%llu", &m) != 1) return 1; long i = idx(m); r[i / 64] ^= 1ull << (i % 64); }
        reduce_insert(r);
    }
    while (qh < qt){
        long h = queue[qh++]; long w = h / 64 + 1;
        for (int x = 0; x < v; x++){
            u64 *r = calloc(W, 8); const u64 *p = piv[h];
            for (long i = 0; i < w; i++){ u64 word = p[i]; while (word){ long b = i * 64 + __builtin_ctzll(word); word &= word - 1;
                long j = idx(mono[b] | (1ull << x)); r[j / 64] ^= 1ull << (j % 64); } }
            reduce_insert(r);
        }
    }
    printf("v %d B %d monomials %ld closure %ld\n", v, B, N, nb);
    long c = 0;
    for (int k = 0; k <= B; k++){ for (long i = off[k]; i < off[k + 1]; i++) if (piv[i]) c++; printf("k %d monomials %ld derivable %ld separated %ld\n", k, off[k + 1], c, off[k + 1] - c); }
    return 0;
}
