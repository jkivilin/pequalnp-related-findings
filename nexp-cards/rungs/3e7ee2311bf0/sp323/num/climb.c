/* Search for images of G = {(x, y, x&y)} that meet a candidate set H in few nonzero points.
   Usage: climb n MODE hfile iters restarts seed [samples [polyB]]
     polyB (K3 only): B fixed to the polynomial basis (identity), only phi moves.
     MODE K3: images phi o diag(B, B, B), phi in GL_3(GF(2^n)), B in GL_n(F2) (polynomial basis of K).
     MODE FULL: images D(G), D in GL(F2^(3n)).
   hfile: raw little-endian uint32 points of H (packed X | Y << n | Z << 2n; 0 is ignored).
   An image is given by three linear maps A1, A2, A3 : F2^n -> F2^(3n); its points are
   A1 x + A2 y + A3 (x & y).  f(image) = number of (x, y) != 0 with that point in H.
   Prints: mean f over `samples` uniformly random images of the class, then for each restart the smallest
   f reached by simulated annealing (moves: elementary column operations), then the overall minimum and
   the image that attains it. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static int n, q, N3; static uint64_t *bm;
static uint16_t *MUL; static uint64_t rs;
static const int POLY[] = {0, 3, 7, 0xb, 0x13, 0x25, 0x43, 0x83, 0x11d, 0x211, 0x409, 0x805, 0x1053};

static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }
static int gm(int a, int b) { return MUL[(a << n) | b]; }
static int inH(uint32_t v) { return bm[v >> 6] >> (v & 63) & 1; }

/* image state */
static uint32_t A[3][1 << 12];
static int phi[3][3], Bc[16], Bt[1 << 12];      /* K3 */
static uint32_t Dc[3][16];                       /* FULL: columns (u_k), (v_k), (w_k) */
static char mode[8]; static int fixB;

static void tables(void) {
    if (!strcmp(mode, "K3")) {
        for (int x = 0; x < q; x++) { int v = 0; for (int i = 0; i < n; i++) if (x >> i & 1) v ^= Bc[i]; Bt[x] = v; }
        for (int j = 0; j < 3; j++) for (int x = 0; x < q; x++) {
            int b = Bt[x];
            A[j][x] = gm(phi[0][j], b) | gm(phi[1][j], b) << n | (uint32_t)gm(phi[2][j], b) << (2 * n);
        }
    } else {
        for (int j = 0; j < 3; j++) for (int x = 0; x < q; x++) {
            uint32_t v = 0; for (int i = 0; i < n; i++) if (x >> i & 1) v ^= Dc[j][i]; A[j][x] = v;
        }
    }
}
static long eval(void) {
    long f = 0;
    for (int x = 0; x < q; x++) {
        uint32_t a = A[0][x];
        for (int y = 0; y < q; y++) f += inH(a ^ A[1][y] ^ A[2][x & y]);
    }
    return f - inH(0);
}
/* random elementary move; saves old state for undo */
static int sphi[3][3], sB[16]; static uint32_t sD[3][16];
static void save(void) { memcpy(sphi, phi, sizeof phi); memcpy(sB, Bc, sizeof Bc); memcpy(sD, Dc, sizeof Dc); }
static void undo(void) { memcpy(phi, sphi, sizeof phi); memcpy(Bc, sB, sizeof Bc); memcpy(Dc, sD, sizeof Dc); tables(); }
static void move(void) {
    if (!strcmp(mode, "K3")) {
        int t = fixB ? 1 + rnd() % 2 : rnd() % 3;
        if (t == 0) {            /* B column k += column l */
            int k = rnd() % n, l = rnd() % (n - 1); if (l >= k) l++; Bc[k] ^= Bc[l];
        } else if (t == 1) {     /* phi column j += lambda column j' */
            int j = rnd() % 3, jj = rnd() % 2; if (jj >= j) jj++; int lam = 1 + rnd() % (q - 1);
            for (int i = 0; i < 3; i++) phi[i][j] ^= gm(lam, phi[i][jj]);
        } else {                 /* phi column j *= mu */
            int j = rnd() % 3, mu = 1 + rnd() % (q - 1);
            for (int i = 0; i < 3; i++) phi[i][j] = gm(mu, phi[i][j]);
        }
    } else {
        int c = rnd() % (3 * n), d = rnd() % (3 * n - 1); if (d >= c) d++;
        Dc[c / n][c % n] ^= Dc[d / n][d % n];
    }
    tables();
}
static void randomise(void) {
    if (!strcmp(mode, "K3")) {
        memset(phi, 0, sizeof phi); for (int i = 0; i < 3; i++) phi[i][i] = 1;
        for (int i = 0; i < n; i++) Bc[i] = 1 << i;
    } else {
        for (int c = 0; c < 3 * n; c++) Dc[c / n][c % n] = 1u << c;
    }
    tables();
    for (int s = 0; s < 40 * n * n; s++) move();
}

int main(int argc, char **argv) {
    n = atoi(argv[1]); strcpy(mode, argv[2]); long iters = atol(argv[4]); int restarts = atoi(argv[5]);
    rs = 0x9E3779B97F4A7C15ULL ^ (uint64_t)atol(argv[6]) * 0x100000001B3ULL; long samples = argc > 7 ? atol(argv[7]) : 200;
    fixB = argc > 8 && !strcmp(argv[8], "polyB");
    q = 1 << n; N3 = 1 << (3 * n);
    MUL = malloc(sizeof(uint16_t) * q * q);
    for (int a = 0; a < q; a++) for (int b = 0; b < q; b++) {
        int r = 0, x = a, y = b; while (y) { if (y & 1) r ^= x; y >>= 1; x <<= 1; if (x >> n) x ^= POLY[n]; }
        MUL[(a << n) | b] = r;
    }
    bm = calloc(N3 / 64 + 1, 8);
    FILE *fh = fopen(argv[3], "rb"); uint32_t v; long hs = 0;
    while (fread(&v, 4, 1, fh) == 1) if (v && !inH(v)) { bm[v >> 6] |= 1ULL << (v & 63); hs++; }
    fclose(fh);
    printf("n=%d mode=%s |H \\ 0|=%ld\n", n, mode, hs);
    double sum = 0; long mn = 1L << 40, mx = 0;
    for (long s = 0; s < samples; s++) { randomise(); long f = eval(); sum += f; if (f < mn) mn = f; if (f > mx) mx = f; }
    printf("random images: %ld samples, mean f %.2f, min %ld, max %ld\n", samples, sum / samples, mn, mx);
    long gbest = 1L << 40; int bphi[3][3], bB[16]; uint32_t bD[3][16];
    for (int r = 0; r < restarts; r++) {
        randomise(); long f = eval(), best = f; double T0 = 0.6 + 0.02 * sum / (samples ? samples : 1);
        for (long it = 0; it < iters && best > 0; it++) {
            double T = T0 * (1.0 - (double)it / iters) + 1e-3;
            save(); move(); long g = eval();
            if (g <= f || urand() < exp(-(g - f) / T)) { f = g; if (f < best) best = f;
                if (f < gbest) { gbest = f; memcpy(bphi, phi, sizeof phi); memcpy(bB, Bc, sizeof Bc); memcpy(bD, Dc, sizeof Dc); } }
            else undo();
        }
        printf("restart %d: min f %ld\n", r, best); fflush(stdout);
    }
    printf("overall min f %ld\n", gbest);
    if (!strcmp(mode, "K3")) {
        printf("phi rows:"); for (int i = 0; i < 3; i++) printf(" [%d %d %d]", bphi[i][0], bphi[i][1], bphi[i][2]);
        printf("  B columns:"); for (int i = 0; i < n; i++) printf(" %d", bB[i]); printf("\n");
    } else {
        printf("D columns (u_k | v_k | w_k):"); for (int j = 0; j < 3; j++) { for (int i = 0; i < n; i++) printf(" %u", bD[j][i]); printf(" |"); } printf("\n");
    }
    return 0;
}
