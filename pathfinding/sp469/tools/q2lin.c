// SP469: exhaustive search for a symmetric configuration V_7 invariant under an involution s with F fixed points and NC = (V - F) / 2 two-cycles, in QUOTIENT form.
// A block not fixed by s lies in an orbit {B, sB}; B has at most one fixed point and meets every two-cycle at most once, so the orbit is described by its set of cycles (6 with a fixed
// point, 7 without) and one bit per cycle (which of the two points is in B). Two orbits that share two cycles c, c' cover two of the four point pairs between c and c' each, and must cover
// different ones: (b_Oc + b_Oc') + (b_O'c + b_O'c') = 1 over the two-element field. No two orbits may share a third pair-cover of the same two cycles. A fixed block is a union of fixed
// points and whole cycles: shapes (7 fixed), (5 fixed + 1 cycle), (3 + 2), (1 + 3); it covers all four point pairs between two of its cycles.
// The search chooses cycle sets (and fixed points) only; the bits are handled as a linear system over the two-element field, kept in echelon form and checked for consistency as equations
// are added. A complete choice with a consistent system is solved and expanded to V blocks, which are re-checked by plain counting.
// Order: complete the smallest cycle that is on fewer than 7 blocks; when all cycles are complete, the smallest fixed point (it can then only get blocks of 7 fixed points).
// Symmetry reductions: an untouched cycle (on no block) may be used only if it is the smallest untouched cycle not already in the set being formed; the same for untouched fixed points.
// usage: q2lin V F [MAXSOL]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MC 32
#define MF 48
typedef unsigned long long u64;
static int V, F, NC; static long maxsol = 1, nsol; static u64 nodes, tried;
static int degc[MC], degf[MF], infix[MC]; static unsigned char cc[MC][MC], fc[MF][MC], ff[MF][MF]; static int orb1[MC][MC];
static int ocyc[64][7], ocnt[64], ofix[64], no;
static int bcyc[64][3], bcn[64], bfx[64][7], bfn[64], nbk;
typedef struct { u64 w[4]; int rhs, piv; } Row; static Row rows[1024]; static int nrows;
static int var_of(int o, int c) { for (int i = 0; i < ocnt[o]; i++) if (ocyc[o][i] == c) return o * 7 + i; fprintf(stderr, "internal error\n"); exit(2); }
static int add_eq(const int *v, int nv, int rhs) { Row r; memset(&r, 0, sizeof r); r.rhs = rhs; for (int i = 0; i < nv; i++) r.w[v[i] >> 6] ^= 1ULL << (v[i] & 63);
  for (int i = 0; i < nrows; i++) if ((r.w[rows[i].piv >> 6] >> (rows[i].piv & 63)) & 1) { for (int k = 0; k < 4; k++) r.w[k] ^= rows[i].w[k]; r.rhs ^= rows[i].rhs; }
  for (int k = 0; k < 4; k++) if (r.w[k]) { r.piv = k * 64 + __builtin_ctzll(r.w[k]); rows[nrows++] = r; return 1; }
  return r.rhs == 0; }
static void solution(void) {
  int val[512]; memset(val, 0, sizeof val);
  for (int i = nrows - 1; i >= 0; i--) { int s = rows[i].rhs; for (int k = 0; k < 4; k++) { u64 w = rows[i].w[k]; while (w) { int b = k * 64 + __builtin_ctzll(w); w &= w - 1; if (b != rows[i].piv) s ^= val[b]; } } val[rows[i].piv] = s; }
  static int B[128][7]; int nb = 0;
  for (int o = 0; o < no; o++) for (int t = 0; t < 2; t++) { int k = 0; for (int i = 0; i < ocnt[o]; i++) B[nb][k++] = 2 * ocyc[o][i] + (val[o * 7 + i] ^ t); if (ofix[o] >= 0) B[nb][k++] = 2 * NC + ofix[o]; if (k != 7) { fprintf(stderr, "size error\n"); exit(2); } nb++; }
  for (int b = 0; b < nbk; b++) { int k = 0; for (int i = 0; i < bcn[b]; i++) { B[nb][k++] = 2 * bcyc[b][i]; B[nb][k++] = 2 * bcyc[b][i] + 1; } for (int i = 0; i < bfn[b]; i++) B[nb][k++] = 2 * NC + bfx[b][i]; if (k != 7) { fprintf(stderr, "size error\n"); exit(2); } nb++; }
  int ok = nb == V; for (int i = 0; i < nb && ok; i++) for (int j = i + 1; j < nb && ok; j++) { int c = 0; for (int a = 0; a < 7; a++) for (int b = 0; b < 7; b++) if (B[i][a] == B[j][b]) c++; if (c > 1) ok = 0; }
  nsol++; printf("SOLUTION %ld recheck=%d blocks:", nsol, ok); for (int i = 0; i < nb; i++) { printf(" ["); for (int a = 0; a < 7; a++) printf("%d%s", B[i][a], a < 6 ? "," : "]"); } printf("\n"); fflush(stdout);
  if (nsol >= maxsol) { printf("stopping after %ld solution(s); nodes %llu\n", nsol, nodes); exit(0); } }
static void search(void);
static int sc[7], nsc, sf[7], nsf;                          // the set being formed: cycles and fixed points
static void try_long(void) { tried++;                        // nsc cycles and nsf (0 or 1) fixed points, already checked for capacities
  int o = no, r0 = nrows; memcpy(ocyc[o], sc, sizeof(int) * nsc); ocnt[o] = nsc; ofix[o] = nsf ? sf[0] : -1; no++;
  int good = 1;
  for (int i = 0; i < nsc && good; i++) for (int j = i + 1; j < nsc && good; j++) if (cc[sc[i]][sc[j]] == 1) { int p = orb1[sc[i]][sc[j]]; int v[4] = { var_of(p, sc[i]), var_of(p, sc[j]), o * 7 + i, o * 7 + j }; if (!add_eq(v, 4, 1)) good = 0; }
  if (good) {
    for (int i = 0; i < nsc; i++) { degc[sc[i]]++; for (int j = i + 1; j < nsc; j++) { if (cc[sc[i]][sc[j]] == 0) orb1[sc[i]][sc[j]] = orb1[sc[j]][sc[i]] = o; cc[sc[i]][sc[j]]++; cc[sc[j]][sc[i]]++; } }
    if (nsf) { degf[sf[0]] += 2; for (int i = 0; i < nsc; i++) fc[sf[0]][sc[i]] = 1; }
    int ksc[7], ksf[7], kn = nsc, kf = nsf; memcpy(ksc, sc, sizeof sc); memcpy(ksf, sf, sizeof sf);
    search();
    memcpy(sc, ksc, sizeof sc); memcpy(sf, ksf, sizeof sf); nsc = kn; nsf = kf;
    for (int i = 0; i < nsc; i++) { degc[sc[i]]--; for (int j = i + 1; j < nsc; j++) { cc[sc[i]][sc[j]]--; cc[sc[j]][sc[i]]--; } }
    if (nsf) { degf[sf[0]] -= 2; for (int i = 0; i < nsc; i++) fc[sf[0]][sc[i]] = 0; } }
  nrows = r0; no--; }
static void try_fixed(void) { tried++;
  int b = nbk++; memcpy(bcyc[b], sc, sizeof(int) * nsc); bcn[b] = nsc; memcpy(bfx[b], sf, sizeof(int) * nsf); bfn[b] = nsf;
  for (int i = 0; i < nsc; i++) { infix[sc[i]] = 1; degc[sc[i]]++; for (int j = i + 1; j < nsc; j++) cc[sc[i]][sc[j]] = cc[sc[j]][sc[i]] = 2; for (int j = 0; j < nsf; j++) fc[sf[j]][sc[i]] = 1; }
  for (int i = 0; i < nsf; i++) { degf[sf[i]]++; for (int j = i + 1; j < nsf; j++) ff[sf[i]][sf[j]] = ff[sf[j]][sf[i]] = 1; }
  int ksc[7], ksf[7], kn = nsc, kf = nsf; memcpy(ksc, sc, sizeof sc); memcpy(ksf, sf, sizeof sf);
  search();
  memcpy(sc, ksc, sizeof sc); memcpy(sf, ksf, sizeof sf); nsc = kn; nsf = kf;
  for (int i = 0; i < nsc; i++) { infix[sc[i]] = 0; degc[sc[i]]--; for (int j = i + 1; j < nsc; j++) cc[sc[i]][sc[j]] = cc[sc[j]][sc[i]] = 0; for (int j = 0; j < nsf; j++) fc[sf[j]][sc[i]] = 0; }
  for (int i = 0; i < nsf; i++) { degf[sf[i]]--; for (int j = i + 1; j < nsf; j++) ff[sf[i]][sf[j]] = ff[sf[j]][sf[i]] = 0; }
  nbk--; }
// choose the remaining objects: tc cycles in all, tf fixed points in all; kind 0 = long orbit, 1 = fixed block
static void pick_fixed(int tf, int kind, int last) {
  if (nsf == tf) { if (kind) try_fixed(); else try_long(); return; }
  int minun = -1; for (int x = 0; x < F && minun < 0; x++) if (degf[x] == 0) { int in = 0; for (int i = 0; i < nsf; i++) if (sf[i] == x) in = 1; if (!in) minun = x; }
  for (int x = last + 1; x < F; x++) { if (degf[x] + (kind ? 1 : 2) > 7) continue; if (degf[x] == 0 && x != minun) continue;
    int bad = 0; for (int i = 0; i < nsc && !bad; i++) if (fc[x][sc[i]]) bad = 1; if (kind) for (int i = 0; i < nsf && !bad; i++) if (ff[x][sf[i]]) bad = 1; if (bad) continue;
    sf[nsf++] = x; pick_fixed(tf, kind, x); nsf--; } }
static void pick_cycles(int tc, int tf, int kind, int last, int fixlast) {
  if (nsc == tc) { pick_fixed(tf, kind, fixlast); return; }
  int minun = -1; for (int c = 0; c < NC && minun < 0; c++) if (degc[c] == 0) { int in = 0; for (int i = 0; i < nsc; i++) if (sc[i] == c) in = 1; if (!in) minun = c; }
  for (int c = last + 1; c < NC; c++) { if (degc[c] >= 7) continue; if (degc[c] == 0 && c != minun) continue; if (kind && infix[c]) continue;
    int bad = 0; for (int i = 0; i < nsc && !bad; i++) if (kind ? cc[c][sc[i]] != 0 : cc[c][sc[i]] >= 2) bad = 1; if (bad) continue;
    sc[nsc++] = c; pick_cycles(tc, tf, kind, c, fixlast); nsc--; } }
static void search(void) { nodes++;
  int u = -1; for (int c = 0; c < NC; c++) if (degc[c] < 7) { u = c; break; }
  if (u >= 0) { nsc = 1; sc[0] = u; nsf = 0;
    pick_cycles(7, 0, 0, u, -1);                              // long orbit without a fixed point
    nsc = 1; sc[0] = u; nsf = 0; pick_cycles(6, 1, 0, u, -1);  // long orbit with a fixed point
    if (!infix[u]) { nsc = 1; sc[0] = u; nsf = 0; pick_cycles(1, 5, 1, u, -1); nsc = 1; sc[0] = u; nsf = 0; pick_cycles(2, 3, 1, u, -1); nsc = 1; sc[0] = u; nsf = 0; pick_cycles(3, 1, 1, u, -1); }
    return; }
  int x = -1; for (int y = 0; y < F; y++) if (degf[y] < 7) { x = y; break; }
  if (x < 0) { solution(); return; }
  nsc = 0; nsf = 1; sf[0] = x; pick_fixed(7, 1, x); }
int main(int argc, char **argv) { V = atoi(argv[1]); F = atoi(argv[2]); if (argc > 3) maxsol = atol(argv[3]);
  if ((V - F) % 2 || F >= MF || (V - F) / 2 >= MC) { fprintf(stderr, "bad parameters\n"); return 1; } NC = (V - F) / 2;
  search(); printf("V=%d P=2 F=%d (quotient search): search complete, solutions %ld, nodes %llu, sets tried %llu\n", V, F, nsol, nodes, tried); return 0; }
