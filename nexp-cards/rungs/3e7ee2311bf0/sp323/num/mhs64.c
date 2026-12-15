/* Exact minimum hitting set on a universe of at most 64 points (n = 2: the 63 nonzero points of F2^6).
   Usage: mhs64 fixed_point|m<hexmask> [ub] < masks (searches for H with |H| < ub)   (one constraint per line as a hex 64-bit mask; fixed_point = -1 for none,
   otherwise a point that may be assumed in H by symmetry).  Branch and bound: take the unhit constraint with
   the fewest allowed points, branch on its points, excluding earlier siblings; bound = best - 1.
   Prints the optimum and one optimal H.  With fixed_point p the answer is the minimum over hitting sets
   containing p; this equals the global minimum when the class is invariant under a group that is transitive
   on nonzero points (K3 under GL_3(K), FULL under GL(V)). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static uint64_t *C; static int nc, best = 65; static uint64_t bestH; static long nodes;

static void dfs(uint64_t H, uint64_t A, int depth, int *list, int len) {
    nodes++;
    if (depth >= best) return;
    int *nl = malloc(sizeof(int) * (len + 1)), m = 0, bi = -1, bc = 99;
    for (int i = 0; i < len; i++) {
        uint64_t c = C[list[i]];
        if (c & H) continue;
        int k = __builtin_popcountll(c & A);
        if (k == 0) { free(nl); return; }
        nl[m++] = list[i];
        if (k < bc) { bc = k; bi = list[i]; }
    }
    if (m == 0) { best = depth; bestH = H; fprintf(stderr, "found %d (nodes %ld)\n", depth, nodes); free(nl); return; }
    if (depth + 1 >= best) { free(nl); return; }
    /* greedy packing of pairwise disjoint unhit constraints (on allowed points) is a lower bound */
    { uint64_t used = 0; int lb = 0;
      for (int i = 0; i < m && depth + lb < best; i++) { uint64_t c = C[nl[i]] & A; if (!(c & used)) { used |= c; lb++; } }
      if (depth + lb >= best) { free(nl); return; } }
    uint64_t opts = C[bi] & A;
    while (opts) {
        uint64_t p = opts & -opts; opts ^= p;
        dfs(H | p, A, depth + 1, nl, m);
        A &= ~p;
    }
    free(nl);
}

int main(int argc, char **argv) {
    /* argv[1]: fixed point index, or "m<hex>" for a mask of fixed points */
    uint64_t H0 = 0; int d0 = 0;
    if (argv[1][0] == 'm') { H0 = strtoull(argv[1] + 1, 0, 16); d0 = __builtin_popcountll(H0); }
    else { int fixed = atoi(argv[1]); if (fixed >= 0) { H0 = 1ULL << fixed; d0 = 1; } }
    if (argc > 2) best = atoi(argv[2]); int cap = 1 << 20; C = malloc(8 * cap); unsigned long long x;
    while (scanf("%llx", &x) == 1) { if (nc == cap) { cap *= 2; C = realloc(C, 8 * cap); } C[nc++] = x; }
    int *list = malloc(sizeof(int) * nc); for (int i = 0; i < nc; i++) list[i] = i;
    uint64_t A = ~0ULL;
    dfs(H0, A, d0, list, nc);
    printf("constraints %d nodes %ld optimum %d H", nc, nodes, best);
    for (int i = 0; i < 64; i++) if (bestH >> i & 1) printf(" %d", i);
    printf("\n");
    return 0;
}
