/* Exact minimum hitting set for the FULL class at n = 2 (all images D(G), D in GL_6(F2)), on the 63 nonzero
   points of F2^6.  Branch and bound over H with lazily generated constraints: whenever H hits every stored
   image, an exhaustive oracle looks for an image avoiding H; if one exists it is stored and the search goes
   on, otherwise H is a hitting set for the whole class.  Point 1 is fixed in H (GL_6 is transitive on nonzero
   vectors).  Oracle: an image is {a,b,c} + {d,e,f} (one letter from each coordinate's triple, or none),
   letters a basis.  An avoiding image exists iff some independent triple a, b, c outside H leaves
   C1 = {d : d, d+a, d+b, d+c outside H} with span(C1, a, b, c) = F2^6 (then pick d, e, f in C1 independent
   modulo span(a, b, c)).  Usage: mhs_full2 ub [fixedmask [allowedmask]] (searches for |H| < ub; masks in hex).
   WLOG reductions (GL_6 acts on the class): either H spans F2^6, then fix the basis e1..e6 (points 1, 2, 4, 8,
   16, 32: mask 100010116), or H lies in a hyperplane, then allow only points 1..31 (mask fffffffe) and fix
   e1..e5 (mask 10116) when H spans that hyperplane (smaller spans cannot hit: a subspace of dimension <= 4
   is avoided by some image). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static uint64_t *C; static int nc, cap, best; static uint64_t bestH; static long nodes, orc;

static int rank6(int *v, int k) {
    int piv[6] = {0}, r = 0;
    for (int i = 0; i < k; i++) { int x = v[i];
        for (int b = 5; b >= 0 && x; b--) if (x >> b & 1) { if (piv[b]) x ^= piv[b]; else { piv[b] = x; r++; x = 0; } } }
    return r;
}
/* returns 1 and stores the avoiding image mask in *out if one exists */
static int oracle(uint64_t H, uint64_t *out) {
    orc++;
    uint64_t R = ~H & ~1ULL & 0xFFFFFFFFFFFFFFFFULL;  /* allowed: nonzero points not in H */
    for (int a = 1; a < 64; a++) if (R >> a & 1)
    for (int b = a + 1; b < 64; b++) if (R >> b & 1)
    for (int c = b + 1; c < 64; c++) if (R >> c & 1) {
        if (c == (a ^ b)) continue;
        int vs[70], k = 0; vs[k++] = a; vs[k++] = b; vs[k++] = c;
        for (int d = 1; d < 64; d++)
            if ((R >> d & 1) && (R >> (d ^ a) & 1) && (R >> (d ^ b) & 1) && (R >> (d ^ c) & 1)) vs[k++] = d;
        if (rank6(vs, k) < 6) continue;
        int sel[6] = {a, b, c}, s = 3;
        for (int i = 3; i < k && s < 6; i++) { sel[s] = vs[i]; if (rank6(sel, s + 1) == s + 1) s++; }
        int L1[4] = {0, a, b, c}, L2[4] = {0, sel[3], sel[4], sel[5]}; uint64_t m = 0;
        for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (i || j) m |= 1ULL << (L1[i] ^ L2[j]);
        *out = m; return 1;
    }
    return 0;
}
static void add(uint64_t m) { if (nc == cap) { cap *= 2; C = realloc(C, 8 * cap); } C[nc++] = m; }

static void dfs(uint64_t H, uint64_t A, int depth) {
    nodes++;
    if (depth >= best) return;
    for (;;) {
        int bi = -1, bc = 99, lb = 0; uint64_t used = 0;
        for (int i = 0; i < nc; i++) {
            uint64_t c = C[i]; if (c & H) continue;
            int k = __builtin_popcountll(c & A); if (k == 0) return;
            if (k < bc) { bc = k; bi = i; }
            if (!(c & A & used)) { used |= c & A; lb++; }
        }
        if (bi < 0) {
            uint64_t m;
            if (!oracle(H, &m)) { best = depth; bestH = H; fprintf(stderr, "found %d (nodes %ld, constraints %d)\n", depth, nodes, nc); return; }
            add(m); continue;
        }
        if (depth + lb >= best) return;
        uint64_t opts = C[bi] & A;
        while (opts) { uint64_t p = opts & -opts; opts ^= p; dfs(H | p, A, depth + 1); A &= ~p; }
        return;
    }
}
int main(int argc, char **argv) {
    best = atoi(argv[1]); cap = 1024; C = malloc(8 * cap);
    uint64_t H0 = argc > 2 ? strtoull(argv[2], 0, 16) : 2ULL;      /* fixed points (mask) */
    uint64_t A0 = argc > 3 ? strtoull(argv[3], 0, 16) : ~1ULL;     /* allowed points (mask) */
    dfs(H0, A0 & ~1ULL, __builtin_popcountll(H0));
    if (!bestH) { printf("FULL n=2: NO hitting set of size < %s (constraints %d, nodes %ld, oracle calls %ld)\n", argv[1], nc, nodes, orc); return 0; }
    printf("FULL n=2: ub %s, constraints %d, nodes %ld, oracle calls %ld, optimum %d H", argv[1], nc, nodes, orc, best);
    for (int i = 0; i < 64; i++) if (bestH >> i & 1) printf(" %d", i);
    printf("\n");
    return 0;
}
