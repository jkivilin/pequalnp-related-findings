// Independent closure check: monotone vs De Morgan formula depth for all monotone functions of NV variables.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
#ifndef NV
#define NV 6
#endif
typedef uint64_t u64;
#define R (1 << NV)
static u64 ALL, VAR[6];
static int cmp(const void *a, const void *b) { u64 x = *(const u64 *)a, y = *(const u64 *)b; return x < y ? -1 : x > y; }
static size_t uniq(u64 *a, size_t n) { qsort(a, n, 8, cmp); size_t k = 0; for (size_t i = 0; i < n; i++) if (!k || a[k - 1] != a[i]) a[k++] = a[i]; return k; }
// lock-free hash set of nonzero keys (0 handled by caller: 0 is always a member of every level)
typedef struct { u64 *t; u64 mask; } HS;
static HS hs_new(int bits) { HS h; h.mask = (1ULL << bits) - 1; h.t = calloc(h.mask + 1, 8); if (!h.t) { perror("calloc"); exit(1); } return h; }
static inline u64 hmix(u64 x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
static inline void hs_add(HS *h, u64 k) { if (!k) return; u64 i = hmix(k) & h->mask; for (;;) { u64 c = __atomic_load_n(&h->t[i], __ATOMIC_RELAXED); if (c == k) return; if (c == 0) { u64 e = 0; if (__atomic_compare_exchange_n(&h->t[i], &e, k, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return; if (e == k) return; } i = (i + 1) & h->mask; } }
static inline int hs_has(const HS *h, u64 k) { if (!k) return 1; u64 i = hmix(k) & h->mask; for (;;) { u64 c = h->t[i]; if (c == k) return 1; if (c == 0) return 0; i = (i + 1) & h->mask; } }
static size_t hs_dump(const HS *h, u64 **out) { size_t n = 1; for (u64 i = 0; i <= h->mask; i++) if (h->t[i]) n++; u64 *a = malloc(n * 8); size_t k = 0; a[k++] = 0; for (u64 i = 0; i <= h->mask; i++) if (h->t[i]) a[k++] = h->t[i]; qsort(a, k, 8, cmp); *out = a; return k; }
// one closure step on a small sorted list
static size_t step(const u64 *a, size_t n, u64 **out) { u64 *b = malloc((n + n * n * 2) * 8); size_t k = 0; for (size_t i = 0; i < n; i++) b[k++] = a[i]; for (size_t i = 0; i < n; i++) for (size_t j = i; j < n; j++) { b[k++] = a[i] & a[j]; b[k++] = a[i] | a[j]; } k = uniq(b, k); *out = b; return k; }
static HS step_hs(const u64 *a, size_t n, int bits) { HS h = hs_new(bits);
#pragma omp parallel for schedule(dynamic, 16)
  for (size_t i = 0; i < n; i++) { hs_add(&h, a[i]); for (size_t j = i; j < n; j++) { hs_add(&h, a[i] & a[j]); hs_add(&h, a[i] | a[j]); } }
  return h; }
static int bs(const u64 *a, size_t n, u64 k) { size_t lo = 0, hi = n; while (lo < hi) { size_t m = (lo + hi) / 2; if (a[m] < k) lo = m + 1; else hi = m; } return lo < n && a[lo] == k; }
// adjacent-variable swap sequence visiting all NV! permutations (Steinhaus-Johnson-Trotter)
static int SW[720], NSW;
static void sjt(void) { int p[6], d[6]; for (int i = 0; i < NV; i++) { p[i] = i; d[i] = -1; } NSW = 0; for (;;) { int bi = -1; for (int i = 0; i < NV; i++) { int j = i + d[i]; if (j < 0 || j >= NV || p[j] > p[i]) continue; if (bi < 0 || p[i] > p[bi]) bi = i; } if (bi < 0) break; int j = bi + d[bi]; int v = p[bi]; int t = p[bi]; p[bi] = p[j]; p[j] = t; t = d[bi]; d[bi] = d[j]; d[j] = t; SW[NSW++] = bi < j ? bi : j; for (int i = 0; i < NV; i++) if (p[i] > v) d[i] = -d[i]; } }
static inline u64 swapv(u64 x, int i) { u64 m = VAR[i] & ~VAR[i + 1]; int s = 1 << i; u64 t = ((x >> s) ^ x) & m; return x ^ t ^ (t << s); }
static u64 canon(u64 x, int *orbit) { u64 best = x; u64 seen[720]; int ns = 0; seen[ns++] = x; for (int k = 0; k < NSW; k++) { x = swapv(x, SW[k]); if (x < best) best = x; seen[ns++] = x; } if (orbit) { *orbit = (int)uniq(seen, ns); } return best; }
// is there a pair e1,e2 in E with e1 & e2 == 0 ?
static int cmppc(const void *a, const void *b) { u64 x = *(const u64 *)a, y = *(const u64 *)b; int px = __builtin_popcountll(x), py = __builtin_popcountll(y); if (px != py) return px - py; return x < y ? -1 : x > y; }
static int disjoint_pair(u64 *E, size_t n, size_t *nmin) { qsort(E, n, 8, cmppc); u64 *m = malloc((n + 1) * 8); size_t k = 0; for (size_t i = 0; i < n; i++) { u64 e = E[i]; int dom = 0; for (size_t j = 0; j < k; j++) if ((m[j] & e) == m[j]) { dom = 1; break; } if (!dom) m[k++] = e; } *nmin = k; int found = 0; for (size_t i = 0; i < k && !found; i++) for (size_t j = i; j < k; j++) if (!(m[i] & m[j])) { found = 1; break; } free(m); return found; }
// f = g op h with g, h in S ?  returns bit0: AND decomposition, bit1: OR decomposition
static int decomposable(u64 f, const u64 *S, size_t n, size_t *st) { size_t ca = 0, cb = 0, na = 0, nb = 0; u64 *A = NULL, *B = NULL; for (size_t i = 0; i < n; i++) { u64 g = S[i]; if ((g & f) == f) { if (na == ca) { ca = ca ? 2 * ca : 1024; A = realloc(A, ca * 8); } A[na++] = g ^ f; } if ((g & ~f) == 0) { if (nb == cb) { cb = cb ? 2 * cb : 1024; B = realloc(B, cb * 8); } B[nb++] = g ^ f; } } size_t ma = 0, mb = 0; int r = 0; if (na && disjoint_pair(A, na, &ma)) r |= 1; if (nb && disjoint_pair(B, nb, &mb)) r |= 2; st[0] = na; st[1] = nb; st[2] = ma; st[3] = mb; free(A); free(B); return r; }
int main(void) {
  ALL = NV == 6 ? ~0ULL : ((1ULL << R) - 1);
  for (int i = 0; i < NV; i++) { u64 v = 0; for (int t = 0; t < R; t++) if ((t >> i) & 1) v |= 1ULL << t; VAR[i] = v; }
  sjt(); fprintf(stderr, "perm swaps %d\n", NSW);
  // monotone levels
  u64 m0[8]; size_t nm0 = 0; m0[nm0++] = 0; m0[nm0++] = ALL; for (int i = 0; i < NV; i++) m0[nm0++] = VAR[i]; nm0 = uniq(m0, nm0);
  u64 *M[5]; size_t nM[5]; M[0] = m0; nM[0] = nm0; for (int d = 1; d <= 3; d++) nM[d] = step(M[d - 1], nM[d - 1], &M[d]);
  printf("monotone depth<=0..3: %zu %zu %zu %zu\n", nM[0], nM[1], nM[2], nM[3]);
  HS hM4 = step_hs(M[3], nM[3], NV == 6 ? 25 : 16); nM[4] = hs_dump(&hM4, &M[4]); printf("monotone depth<=4: %zu\n", nM[4]);
  // De Morgan levels
  u64 d0[14]; size_t nd0 = 0; d0[nd0++] = 0; d0[nd0++] = ALL; for (int i = 0; i < NV; i++) { d0[nd0++] = VAR[i]; d0[nd0++] = ALL ^ VAR[i]; } nd0 = uniq(d0, nd0);
  u64 *D[4]; size_t nD[4]; D[0] = d0; nD[0] = nd0; for (int d = 1; d <= 2; d++) nD[d] = step(D[d - 1], nD[d - 1], &D[d]);
  HS hD3 = step_hs(D[2], nD[2], NV == 6 ? 27 : 22); nD[3] = hs_dump(&hD3, &D[3]);
  printf("De Morgan depth<=0..3: %zu %zu %zu %zu\n", nD[0], nD[1], nD[2], nD[3]); fflush(stdout);
  // all monotone functions of NV variables, built variable by variable
  size_t nmon = 2; u64 *mon = malloc(2 * 8); mon[0] = 0; mon[1] = 1;
  for (int v = 0; v < NV; v++) { int w = 1 << v; size_t cap = 1024, k = 0; u64 *nx = malloc(cap * 8); for (size_t i = 0; i < nmon; i++) for (size_t j = 0; j < nmon; j++) if ((mon[i] & mon[j]) == mon[i]) { if (k == cap) { cap *= 2; nx = realloc(nx, cap * 8); } nx[k++] = mon[i] | (mon[j] << w); } free(mon); mon = nx; nmon = k; }
  printf("monotone functions of %d variables: %zu\n", NV, nmon); fflush(stdout);
  // level of each; gap test for M <= 4 directly; collect those with M >= 5
  size_t lev[6] = {0}, gaplow = 0; size_t nhi = 0; u64 *hi = malloc(nmon * 8);
  for (size_t i = 0; i < nmon; i++) { u64 f = mon[i]; int m = 5; for (int d = 0; d <= 3; d++) if (bs(M[d], nM[d], f)) { m = d; break; } if (m == 5 && bs(M[4], nM[4], f)) m = 4; lev[m]++;
    if (m == 5) { hi[nhi++] = f; continue; }
    int g = 0; if (m >= 1 && m <= 3 && bs(D[m - 1], nD[m - 1], f)) g = 1; if (m == 4 && bs(D[3], nD[3], f)) g = 1; if (g) { gaplow++; printf("GAP below 5: %016llx M=%d\n", (unsigned long long)f, m); } }
  printf("monotone depth exactly 0..4, >=5: %zu %zu %zu %zu %zu %zu ; gaps with M<=4: %zu\n", lev[0], lev[1], lev[2], lev[3], lev[4], lev[5], gaplow); fflush(stdout);
  // classes of the M >= 5 functions
#pragma omp parallel for schedule(static)
  for (size_t i = 0; i < nhi; i++) hi[i] = canon(hi[i], NULL);
  size_t ncl = uniq(hi, nhi); printf("functions with M>=5: %zu in %zu classes\n", nhi, ncl); fflush(stdout);
  int *res = calloc(ncl, sizeof(int)), *m5 = calloc(ncl, sizeof(int)), *d3 = calloc(ncl, sizeof(int)), *orb = calloc(ncl, sizeof(int)); size_t (*st)[4] = calloc(ncl, sizeof(*st));
#pragma omp parallel for schedule(dynamic, 1)
  for (size_t i = 0; i < ncl; i++) { size_t s2[4]; canon(hi[i], &orb[i]); d3[i] = bs(D[3], nD[3], hi[i]); m5[i] = decomposable(hi[i], M[4], nM[4], s2); res[i] = decomposable(hi[i], D[3], nD[3], st[i]); }
  size_t ngap = 0, nfun = 0, nm6 = 0, nd3 = 0, maxA = 0, maxmin = 0;
  for (size_t i = 0; i < ncl; i++) { if (!m5[i]) nm6++; if (d3[i]) nd3++; for (int k = 0; k < 2; k++) if (st[i][k] > maxA) maxA = st[i][k]; for (int k = 2; k < 4; k++) if (st[i][k] > maxmin) maxmin = st[i][k];
    if (res[i] || d3[i]) { ngap++; nfun += orb[i]; printf("GAP %016llx orbit %d D<=%d (and/or %d) M%s5\n", (unsigned long long)hi[i], orb[i], d3[i] ? 3 : 4, res[i], m5[i] ? "=" : ">"); } }
  printf("classes with M>=5: %zu ; of them M>5: %zu ; in DM depth<=3: %zu ; with D<=4 (gap): %zu classes, %zu functions ; max candidates %zu, max antichain %zu\n", ncl, nm6, nd3, ngap, nfun, maxA, maxmin);
  return 0; }
