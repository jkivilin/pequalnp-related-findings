/* Project 270 rung 11, card 9269dd577818 (self-contained).  For t random quadratic polynomials p_1..p_t on F2^n
   (random upper-triangular coefficient matrices, diagonal = linear terms), decide exhaustively whether some affine
   k-flat x0 + V carries all p_i constant.  Condition: every polar form B_i vanishes on V x V, and x0 solves
   B_i(x0, v_a) = q_i(v_a) for a basis v_a of V and all i, where q_i is p_i without constant term.
   Subspaces are enumerated in reduced echelon form (leading bits decreasing).
   Usage: flats n k t trials seed.  Prints, per trial, the number of totally isotropic k-subspaces and whether a
   constant affine k-flat exists. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static int n, k, t;
static uint32_t U[32][20];            /* U[i][r] = row r of the upper triangular matrix of p_i (bits c >= r) */
static uint32_t Bm[32][20];           /* polar form rows: Bm[i][r] = bits c with coefficient of x_r x_c, c != r */
static uint64_t rs;
static uint32_t rnd(void){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (uint32_t)(rs >> 11); }
static int par(uint32_t x){ return __builtin_parity(x); }
static int qv(int i, uint32_t v){ int s = 0; for (int r = 0; r < n; r++) if (v >> r & 1) s ^= par(U[i][r] & v); return s; }
static uint32_t Bvec(int i, uint32_t u){ uint32_t w = 0; for (int r = 0; r < n; r++) if (u >> r & 1) w ^= Bm[i][r]; return w; } /* B_i(u, .) as a mask */
static uint32_t basis[8]; static long isoCount; static int found;
static uint32_t cons[8][32];          /* cons[a][i] = mask of B_i(v_a, .) */
static int solvable(void){
    /* equations: <cons[a][i], x0> = q_i(v_a) */
    uint32_t rows[8 * 32]; int rhs[8 * 32]; int m = 0;
    for (int a = 0; a < k; a++) for (int i = 0; i < t; i++) { rows[m] = cons[a][i]; rhs[m] = qv(i, basis[a]); m++; }
    int rank = 0;
    for (int c = 0; c < n && rank < m; c++) {
        int p = -1; for (int r = rank; r < m; r++) if (rows[r] >> c & 1) { p = r; break; }
        if (p < 0) continue;
        uint32_t tr = rows[p]; rows[p] = rows[rank]; rows[rank] = tr; int th = rhs[p]; rhs[p] = rhs[rank]; rhs[rank] = th;
        for (int r = 0; r < m; r++) if (r != rank && (rows[r] >> c & 1)) { rows[r] ^= rows[rank]; rhs[r] ^= rhs[rank]; }
        rank++;
    }
    for (int r = rank; r < m; r++) if (rows[r] == 0 && rhs[r]) return 0;
    return 1;
}
static void rec(int d, int lead, uint32_t leadmask){
    if (d == k) { isoCount++; if (!found && solvable()) found = 1; return; }
    for (int l = lead - 1; l >= k - d - 1; l--) {
        /* new vector: leading bit l, zero at earlier leading positions; earlier vectors must be zero at bit l */
        int ok = 1; for (int a = 0; a < d; a++) if (basis[a] >> l & 1) { ok = 0; break; }
        if (!ok) continue;
        for (uint32_t low = 0; low < (1u << l); low++) {
            uint32_t v = (1u << l) | low;
            if (v & leadmask) continue;
            int good = 1;
            for (int a = 0; a < d && good; a++) for (int i = 0; i < t; i++) if (par(cons[a][i] & v)) { good = 0; break; }
            if (!good) continue;
            basis[d] = v; for (int i = 0; i < t; i++) cons[d][i] = Bvec(i, v);
            rec(d + 1, l, leadmask | (1u << l));
        }
    }
}
int main(int argc, char **argv){
    if (argc < 6) return 1;
    n = atoi(argv[1]); k = atoi(argv[2]); t = atoi(argv[3]); int trials = atoi(argv[4]); rs = strtoull(argv[5], 0, 10) * 2654435761u + 88172645463325252ull;
    int yes = 0; double tot = 0;
    for (int tr = 0; tr < trials; tr++) {
        for (int i = 0; i < t; i++) {
            for (int r = 0; r < n; r++) { U[i][r] = rnd() & ((1u << n) - 1) & ~((1u << r) - 1); }
            for (int r = 0; r < n; r++) { Bm[i][r] = 0; }
            for (int r = 0; r < n; r++) for (int c = r + 1; c < n; c++) if (U[i][r] >> c & 1) { Bm[i][r] |= 1u << c; Bm[i][c] |= 1u << r; }
        }
        isoCount = 0; found = 0; rec(0, n, 0);
        yes += found; tot += isoCount;
    }
    printf("n=%d k=%d t=%d: constant affine %d-flat exists in %d of %d random systems; mean number of totally isotropic %d-subspaces %.1f\n",
           n, k, t, k, yes, trials, k, tot / trials);
    return 0;
}
