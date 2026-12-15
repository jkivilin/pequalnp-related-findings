/* Exhaustive oracle for class K3 at small n (n <= 4): find psi in GL_3(GF(2^n)) and B in GL_n(F2) with
   psi(h) not in S_B = {(X, Y, beta_B(X, Y))} for every h in H, where beta_B(X, Y) = B(B^-1 X & B^-1 Y).
   Then phi = psi^-1 gives an image phi(S_B) avoiding H off 0.  Usage: k3_oracle n limit [seed] < H  (one point
   per line, packed X | Y << n | Z << 2n).  Prints "AVOID b0 .. b_{n-1} r1 r2 r3" (columns of B as ints,
   rows of psi as packed points) up to limit lines, then "DONE count".  psi is normalised: the first nonzero
   entry of row r1 is 1 (a scalar on psi is absorbed into B: lambda S_B = S_{lambda B}).
   Search: for each B, r1, r2 the forbidden r3 form the union over h of the K-affine planes
   {r3 : r3.h = beta_B(r1.h, r2.h)}; the singular r3 form the plane {r3 : r3.(r1 x r2) = 0}. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int n, q, N3, W;
static int mul[16][16];
static uint64_t *pm; /* plane masks: pm[(h * q + c) * W ...] = { r3 : r3 . h = c } */

static int gmul(int a, int b) {
    static const int poly[] = {0, 3, 7, 0xb, 0x13};
    int r = 0;
    while (b) { if (b & 1) r ^= a; b >>= 1; a <<= 1; if (a >> n) a ^= poly[n]; }
    return r;
}
static int dot(int r, int h) {
    int m = q - 1;
    return mul[r & m][h & m] ^ mul[(r >> n) & m][(h >> n) & m] ^ mul[r >> (2 * n)][h >> (2 * n)];
}
static int cross(int a, int b) {
    int m = q - 1, a0 = a & m, a1 = (a >> n) & m, a2 = a >> (2 * n), b0 = b & m, b1 = (b >> n) & m, b2 = b >> (2 * n);
    int c0 = mul[a1][b2] ^ mul[a2][b1], c1 = mul[a2][b0] ^ mul[a0][b2], c2 = mul[a0][b1] ^ mul[a1][b0];
    return c0 | c1 << n | c2 << (2 * n);
}
static int rankcols(int *c, int k) {
    int piv[8] = {0}, r = 0;
    for (int i = 0; i < k; i++) {
        int v = c[i];
        for (int b = n - 1; b >= 0 && v; b--) if (v >> b & 1) { if (piv[b]) v ^= piv[b]; else { piv[b] = v; r++; v = 0; } }
    }
    return r;
}
static int apply(int *c, int x) { int v = 0; for (int i = 0; i < n; i++) if (x >> i & 1) v ^= c[i]; return v; }

int main(int argc, char **argv) {
    n = atoi(argv[1]); long limit = atol(argv[2]); q = 1 << n; N3 = 1 << (3 * n); W = (N3 + 63) / 64;
    unsigned long seed = argc > 3 ? strtoul(argv[3], 0, 10) : 0;   /* rotates the search order (diversity) */
    for (int a = 0; a < q; a++) for (int b = 0; b < q; b++) mul[a][b] = gmul(a, b);
    int H[4096], nh = 0, x;
    while (scanf("%d", &x) == 1) if (x) H[nh++] = x;
    pm = calloc((size_t)N3 * q * W, 8);
    for (int h = 1; h < N3; h++) for (int r = 0; r < N3; r++) { int c = dot(r, h); pm[((size_t)h * q + c) * W + r / 64] |= 1ULL << (r % 64); }
    int cols[8], Bt[16], Bi[16], beta[16][16]; long found = 0; uint64_t F[64];
    int idx[8] = {0};
    /* enumerate B by its columns */
    long total = 1; for (int i = 0; i < n; i++) total *= q;
    for (long code0 = 0; code0 < total && found < limit; code0++) {
        long code = (code0 + seed * 7919) % total, cc = code; for (int i = 0; i < n; i++) { cols[i] = cc % q; cc /= q; }
        if (rankcols(cols, n) < n) continue;
        for (int v = 0; v < q; v++) { Bt[v] = apply(cols, v); Bi[Bt[v]] = v; }
        for (int X = 0; X < q; X++) for (int Y = 0; Y < q; Y++) beta[X][Y] = Bt[Bi[X] & Bi[Y]];
        for (int r10 = 1; r10 < N3 && found < limit; r10++) {
            int r1 = 1 + (r10 - 1 + (int)(seed * 104729 % (N3 - 1))) % (N3 - 1);
            int f = (r1 & (q - 1)) ? (r1 & (q - 1)) : (((r1 >> n) & (q - 1)) ? ((r1 >> n) & (q - 1)) : (r1 >> (2 * n)));
            if (f != 1) continue;
            int X1[4096];
            for (int i = 0; i < nh; i++) X1[i] = dot(r1, H[i]);
            for (int r20 = 1; r20 < N3 && found < limit; r20++) {
                int r2 = 1 + (r20 - 1 + (int)(seed * 15485863 % (N3 - 1))) % (N3 - 1);
                int c = cross(r1, r2);
                if (!c) continue;
                memcpy(F, pm + ((size_t)c * q + 0) * W, 8 * W);
                for (int i = 0; i < nh; i++) {
                    int z = beta[X1[i]][dot(r2, H[i])];
                    uint64_t *p = pm + ((size_t)H[i] * q + z) * W;
                    for (int w = 0; w < W; w++) F[w] |= p[w];
                }
                for (int w = 0; w < W; w++) if (~F[w]) {
                    int r3 = w * 64 + __builtin_ctzll(~F[w]);
                    if (r3 >= N3) break;
                    printf("AVOID");
                    for (int i = 0; i < n; i++) printf(" %d", cols[i]);
                    printf(" %d %d %d\n", r1, r2, r3);
                    found++;
                    break;
                }
            }
        }
    }
    printf("DONE %ld\n", found);
    (void)idx;
    return 0;
}
