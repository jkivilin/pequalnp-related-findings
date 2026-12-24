// SP465 template T14 for De Morgan formulas: does every function of N inputs (N = 3, 4) have ONE formula (AND / OR of fan-in 2; leaves x_i, NOT x_i) of least depth and least size?
// D[f][k] = least depth of a formula for f with at most k leaves (255 = none). Only Pareto points (sizes where the least depth drops) are combined; that is complete because any
// formula splits into two subformulas, each dominated by a Pareto point of its function with no more leaves and no more depth.
// usage: dpareto        (N at compile time)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
#ifndef N
#define N 4
#endif
#define R (1 << N)
#define NF (1u << R)
#define KM 40
static unsigned char D[NF][KM + 1];
static uint32_t *P[KM + 1]; static unsigned char *Pd[KM + 1]; static size_t np[KM + 1];
static inline void lower(unsigned char *p, int d) { unsigned char c = __atomic_load_n(p, __ATOMIC_RELAXED); while (d < c && !__atomic_compare_exchange_n(p, &c, (unsigned char)d, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) ; }
int main(void) {
  memset(D, 255, sizeof D); uint32_t ALL = NF - 1;
  P[1] = malloc(2 * N * 4); Pd[1] = malloc(2 * N); np[1] = 0;
  for (int i = 0; i < N; i++) { uint32_t v = 0; for (int t = 0; t < R; t++) if ((t >> i) & 1) v |= 1u << t; D[v][1] = 0; D[v ^ ALL][1] = 0; P[1][np[1]] = v; Pd[1][np[1]++] = 0; P[1][np[1]] = v ^ ALL; Pd[1][np[1]++] = 0; }
  for (int k = 2; k <= KM; k++) {
    for (uint32_t f = 0; f < NF; f++) D[f][k] = D[f][k - 1];
    for (int i = 1; i <= k / 2; i++) { int j = k - i; size_t na = np[i], nb = np[j]; const uint32_t *A = P[i], *B = P[j]; const unsigned char *Ad = Pd[i], *Bd = Pd[j];
      #pragma omp parallel for schedule(dynamic, 64)
      for (size_t x = 0; x < na; x++) for (size_t y = 0; y < nb; y++) { int d = 1 + (Ad[x] > Bd[y] ? Ad[x] : Bd[y]); lower(&D[A[x] & B[y]][k], d); lower(&D[A[x] | B[y]][k], d); } }
    size_t c = 0; for (uint32_t f = 0; f < NF; f++) if (D[f][k] < D[f][k - 1]) c++;
    P[k] = malloc((c + 1) * 4); Pd[k] = malloc(c + 1); np[k] = 0;
    for (uint32_t f = 0; f < NF; f++) if (D[f][k] < D[f][k - 1]) { P[k][np[k]] = f; Pd[k][np[k]++] = D[f][k]; }
    if (c) printf("size %d: %zu Pareto points\n", k, c);
  }
  size_t judged = 0, trade = 0; int maxgain = 0, maxextra = 0, shown = 0; size_t byextra[KM + 1] = {0};
  for (uint32_t f = 0; f < NF; f++) { int s = 1; while (s <= KM && D[f][s] == 255) s++; if (s > KM) continue; judged++; int d0 = D[f][s], d1 = D[f][KM];
    if (d1 < d0) { trade++; int s1 = s; while (D[f][s1] > d1) s1++; if (d0 - d1 > maxgain) maxgain = d0 - d1; if (s1 - s > maxextra) maxextra = s1 - s; byextra[s1 - s]++;
      if (shown < 6) { printf("TRADEOFF %0*x least size %d needs depth %d; depth %d needs size %d\n", R / 4, f, s, d0, d1, s1); shown++; } } }
  { const char *dump = getenv("DPARETO_DUMP"); if (dump) { FILE *fh = fopen(dump, "wb"); for (uint32_t f = 0; f < NF; f++) { int s = 1; while (s <= KM && D[f][s] == 255) s++; unsigned char b[2] = { (unsigned char)s, D[f][KM] }; fwrite(b, 1, 2, fh); } fclose(fh); } }
  int lastdrop = 0; for (int k = 2; k <= KM; k++) if (np[k]) lastdrop = k;
  printf("N = %d: functions with a formula %zu (of %u; the constants appear at size 2 as x AND NOT x, x OR NOT x) | with a size-depth tradeoff %zu | largest depth gain %d | largest number of extra leaves needed %d | last size with any depth drop %d (KM = %d)\n", N, judged, NF, trade, maxgain, maxextra, lastdrop, KM);
  printf("functions by number of extra leaves needed for least depth:"); for (int e = 1; e <= maxextra; e++) printf(" %d:%zu", e, byextra[e]); printf("\n");
  return 0;
}
