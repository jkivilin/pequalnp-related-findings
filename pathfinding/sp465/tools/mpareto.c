// SP465 template T14: does every monotone function have a monotone formula (AND / OR of fan-in 2, variable leaves) that has least depth AND least size at once?
// For every monotone function f and every size bound k: D[f][k] = least depth of a monotone formula for f with at most k leaves (255 = none). Closure by size, single thread.
// Stops before a level that needs more than OPSMAX pair operations; functions first reached later are not judged. N inputs at compile time (-DN=5 or 6).
// usage: mpareto OPSMAX      output: per size level the count of functions; then the functions whose least-size formulas are all deeper than their least depth known within the budget.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
#ifndef N
#define N 5
#endif
#define R (1 << N)
#define KM 24
#ifndef SHOW
#define SHOW 12
#endif
#define HB 24
static u64 *K; static int *Vi; static const u64 HM = (1ULL << HB) - 1;
static u64 *F; static unsigned char (*D)[KM + 1]; static size_t nf, capf;
static inline u64 hmix(u64 x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
static int idx(u64 k, int create) { u64 i = hmix(k) & HM; for (;;) { if (Vi[i] && K[i] == k) return Vi[i] - 1; if (!Vi[i]) { if (!create) return -1;
      if (nf == capf) { capf *= 2; F = realloc(F, capf * 8); D = realloc(D, capf * (KM + 1)); }
      F[nf] = k; memset(D[nf], 255, KM + 1); K[i] = k; Vi[i] = (int)++nf; return (int)nf - 1; } i = (i + 1) & HM; } }
int main(int argc, char **argv) {
  double opsmax = atof(argv[1]); u64 ALL = N == 6 ? ~0ULL : ((1ULL << R) - 1); (void)ALL;
  K = calloc(HM + 1, 8); Vi = calloc(HM + 1, sizeof(int)); capf = 1 << 16; F = malloc(capf * 8); D = malloc(capf * (KM + 1));
  for (int i = 0; i < N; i++) { u64 v = 0; for (int t = 0; t < R; t++) if ((t >> i) & 1) v |= 1ULL << t; int j = idx(v, 1); for (int k = 1; k <= KM; k++) D[j][k] = 0; }
  int kdone = 1;
  for (int k = 2; k <= KM; k++) {
    size_t n0 = nf; size_t *cnt = calloc(KM + 1, sizeof(size_t));
    for (size_t j = 0; j < n0; j++) for (int i = 1; i < k; i++) if (D[j][i] != 255) cnt[i]++;
    double ops = 0; for (int i = 1; i <= k / 2; i++) ops += (double)cnt[i] * cnt[k - i]; free(cnt);
    if (ops > opsmax) { printf("stop before size %d: %.3g pair operations\n", k, ops); break; }
    for (int i = 1; i <= k / 2; i++) for (size_t a = 0; a < n0; a++) { int da = D[a][i]; if (da == 255) continue; u64 fa = F[a];
      for (size_t b = 0; b < n0; b++) { int db = D[b][k - i]; if (db == 255) continue; int d = 1 + (da > db ? da : db);
        u64 c = fa & F[b]; int j = idx(c, 1); if (d < D[j][k]) D[j][k] = (unsigned char)d;
        c = fa | F[b]; j = idx(c, 1); if (d < D[j][k]) D[j][k] = (unsigned char)d; } }
    for (size_t j = 0; j < nf; j++) { if (D[j][k - 1] < D[j][k]) D[j][k] = D[j][k - 1]; for (int q = k + 1; q <= KM; q++) if (D[j][k] < D[j][q]) D[j][q] = D[j][k]; }
    printf("size <= %d: %zu functions\n", k, nf); fflush(stdout); kdone = k;
  }
  // judge: for f first reached at size s <= kdone: depth at least size is D[f][s]; best depth seen within the budget is D[f][kdone]
  size_t judged = 0, trade = 0; int shown = 0, maxgap = 0;
  for (size_t j = 0; j < nf; j++) { int s = 1; while (s <= kdone && D[j][s] == 255) s++; if (s > kdone) continue; judged++;
    int d0 = D[j][s], d1 = D[j][kdone]; if (d1 < d0) { trade++; if (d0 - d1 > maxgap) maxgap = d0 - d1;
      if (shown < SHOW) { int s1 = s; while (D[j][s1] > d1) s1++; printf("TRADEOFF %0*llx least size %d needs depth %d; depth %d needs size %d\n", R / 4, (unsigned long long)F[j], s, d0, d1, s1); shown++; } } }
  printf("N = %d, sizes complete up to %d: functions judged %zu | with a size-depth tradeoff (within the budget) %zu | largest depth gain seen %d\n", N, kdone, judged, trade, maxgap);
  return 0;
}
