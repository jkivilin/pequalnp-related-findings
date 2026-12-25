// SP469: exhaustive search for a symmetric configuration V_7 (V points, V blocks of 7 points, two blocks share at most one point) invariant under a permutation s of prime order P
// with (V - F) / P cycles numbered FIRST (point j*P + a goes to j*P + (a+1) mod P) and F fixed points numbered last (V-F .. V-1), so that the search completes moved points first.
// Search: take the smallest point u lying on fewer than 7 blocks; try every 7-set S containing u whose other points are larger and unsaturated and whose pairs are all uncovered;
// add S together with all its images (one block if S is invariant, P blocks otherwise); recurse. All points on 7 blocks = a solution (then there are V blocks).
// Symmetry reductions (each is a relabelling that fixes everything chosen so far): a fixed point on no block yet may be used only if it is the smallest such one not already in S;
// a cycle none of whose points is on a block yet may be entered only if it is the smallest such cycle not already entered by S, and its first point in S must be its offset 0;
// a non-invariant S must be the lexicographically least among its images that contain u (the images give the same block orbit).
// Note: sorted sets are compared with memcmp on int arrays; that is the lexicographic order because all values are below 256 and the machine is little-endian.
// This variant adds the leave rule (see leave_ok) to the search; everything else is unchanged.
// usage: quot V P F [MAXSOL [K]]   (K = block size = blocks per point, default 7; smaller K for positive controls on projective planes)     prints node counts and every solution found (up to MAXSOL, default 1), each re-checked by plain counting.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MV 64
#define MK 8
static int V, P, F, NC, K = 7; static unsigned char cov[MV][MV]; static int deg[MV];
static int blocks[MV * 2][MK], nb; static unsigned long long nodes, tried; static long nsol, maxsol = 1;
static int M;   // number of moved points = NC * P
static int sg(int x) { if (x >= M) return x; int j = x / P, a = x % P; return j * P + (a + 1) % P; }
static int add_block(const int *S) {                 // returns 1 and marks, or 0 and leaves everything unchanged
  for (int i = 0; i < K; i++) if (deg[S[i]] >= K) return 0;
  for (int i = 0; i < K; i++) for (int j = i + 1; j < K; j++) if (cov[S[i]][S[j]]) return 0;
  for (int i = 0; i < K; i++) { deg[S[i]]++; for (int j = i + 1; j < K; j++) cov[S[i]][S[j]] = cov[S[j]][S[i]] = 1; }
  memcpy(blocks[nb++], S, sizeof(int) * K); return 1; }
static void del_block(void) { const int *S = blocks[--nb]; for (int i = 0; i < K; i++) { deg[S[i]]--; for (int j = i + 1; j < K; j++) cov[S[i]][S[j]] = cov[S[j]][S[i]] = 0; } }
static int cmpi(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
static void solution(void) {
  int ok = nb == V; for (int i = 0; i < nb && ok; i++) for (int j = i + 1; j < nb && ok; j++) { int c = 0; for (int a = 0; a < K; a++) for (int b = 0; b < K; b++) if (blocks[i][a] == blocks[j][b]) c++; if (c > 1) ok = 0; }
  nsol++; printf("SOLUTION %ld recheck=%d blocks:", nsol, ok); for (int i = 0; i < nb; i++) { printf(" ["); for (int a = 0; a < K; a++) printf("%d%s", blocks[i][a], a < K - 1 ? "," : "]"); } printf("\n"); fflush(stdout);
  if (nsol >= maxsol) { printf("stopping after %ld solution(s); nodes %llu\n", nsol, nodes); exit(0); } }
static void search(void);
static int S[MK], u;
static void rec(int k, int last) {
  if (k == K) { tried++;
    int img[MV][MK]; memset(img, 0, sizeof img); memcpy(img[0], S, sizeof(int) * K); int inv = 0, n = 1;
    for (int t = 1; t < P; t++) { for (int i = 0; i < K; i++) img[t][i] = sg(img[t - 1][i]); n++; }
    for (int t = 1; t < P; t++) qsort(img[t], K, sizeof(int), cmpi);
    if (memcmp(img[1], img[0], sizeof(int) * K) == 0) inv = 1;
    if (!inv) for (int t = 1; t < P; t++) { int has = 0; for (int i = 0; i < K; i++) if (img[t][i] == u) has = 1; if (has && memcmp(img[t], img[0], sizeof(int) * K) < 0) return; }
    int added = 0, good = 1; for (int t = 0; t < (inv ? 1 : P) && good; t++) { if (add_block(img[t])) added++; else good = 0; }
    if (good) search();
    while (added--) del_block();
    return; }
  // smallest untouched fixed point and cycle not already used by S
  int minfix = -1, mincyc = -1;
  for (int x = M; x < V && minfix < 0; x++) if (deg[x] == 0) { int in = 0; for (int i = 0; i < k; i++) if (S[i] == x) in = 1; if (!in) minfix = x; }
  for (int j = 0; j < NC && mincyc < 0; j++) if (deg[j * P] == 0) { int in = 0; for (int i = 0; i < k; i++) if (S[i] < M && S[i] / P == j) in = 1; if (!in) mincyc = j; }
  for (int v = last + 1; v < V; v++) { if (deg[v] >= K) continue;
    int bad = 0; for (int i = 0; i < k && !bad; i++) if (cov[S[i]][v]) bad = 1; if (bad) continue;
    if (deg[v] == 0) { if (v >= M) { if (v != minfix) continue; }
      else { int j = v / P, a = v % P, in = 0; for (int i = 0; i < k; i++) if (S[i] < M && S[i] / P == j) in = 1; if (!in && (j != mincyc || a != 0)) continue; } }
    S[k] = v; rec(k + 1, v); }
}
// Leave rule: a point lies on K blocks, which cover K(K-1) other points, so exactly LV = V - 1 - K(K-1) points are never on a block with it. A point v that already has its K blocks
// and is not yet joined to u can never be joined to u; if more than LV such v exist for some u, the partial structure cannot be completed.
static int LV;
static int leave_ok(void) { for (int a = 0; a < V; a++) { if (deg[a] >= K) continue; int c = 0; for (int b = 0; b < V; b++) if (b != a && deg[b] >= K && !cov[a][b]) c++; if (c > LV) return 0; } return 1; }
static unsigned long long pruned;
static void search(void) { nodes++; if (!leave_ok()) { pruned++; return; }
  int uu = -1; for (int x = 0; x < V; x++) if (deg[x] < K) { uu = x; break; }
  if (uu < 0) { solution(); return; }
  int saveS[MK], saveu = u; memcpy(saveS, S, sizeof(int) * K); u = uu; S[0] = u; rec(1, u); u = saveu; memcpy(S, saveS, sizeof(int) * K); }
int main(int argc, char **argv) { V = atoi(argv[1]); P = atoi(argv[2]); F = atoi(argv[3]); if (argc > 4) maxsol = atol(argv[4]); if (argc > 5) K = atoi(argv[5]);
  if ((V - F) % P) { fprintf(stderr, "bad parameters\n"); return 1; } NC = (V - F) / P; LV = V - 1 - K * (K - 1); if (LV < 0) { printf("no configuration: K(K-1) > V - 1\n"); return 0; } M = NC * P;
  search(); printf("V=%d K=%d P=%d F=%d: search complete, solutions %ld, nodes %llu, sets tried %llu\n", V, K, P, F, nsol, nodes, tried); return 0; }
