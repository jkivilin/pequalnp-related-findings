// SP465 T07s: De Morgan formula size (leaves; AND / OR of fan-in 2; literals x_i, NOT x_i; no constant leaves) of 5-input functions, by closure by size.
// The two constant functions appear at size 2 (x AND NOT x, x OR NOT x) and are counted there.
// A byte table over all 2^32 truth tables holds the least size found (0 = not reached yet). Levels are kept as sorted lists.
// usage: dmsize5 KMAX [msize5.txt]   prints the number of functions of each exact size up to KMAX; with the second argument, compares against monotone sizes.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
typedef uint32_t u32;
static unsigned char *T;
static u32 *lev[32]; static size_t nlev[32];
int main(int argc, char **argv) {
  int kmax = atoi(argv[1]);
  T = calloc(1ULL << 32, 1); if (!T) { perror("calloc"); return 1; }
  u32 var[5]; for (int i = 0; i < 5; i++) { u32 v = 0; for (int t = 0; t < 32; t++) if ((t >> i) & 1) v |= 1u << t; var[i] = v; }
  lev[1] = malloc(10 * 4); for (int i = 0; i < 5; i++) { lev[1][2 * i] = var[i]; lev[1][2 * i + 1] = ~var[i]; T[var[i]] = 1; T[(u32)~var[i]] = 1; } nlev[1] = 10;
  printf("size 1: 10\n"); fflush(stdout);
  for (int k = 2; k <= kmax; k++) {
    double ops = 0; for (int i = 1; i <= k / 2; i++) ops += (double)nlev[i] * nlev[k - i];
    fprintf(stderr, "level %d: %.3g pair operations\n", k, ops);
    for (int i = 1; i <= k / 2; i++) { const u32 *A = lev[i], *B = lev[k - i]; size_t na = nlev[i], nb = nlev[k - i];
      #pragma omp parallel for schedule(dynamic, 64)
      for (size_t x = 0; x < na; x++) { u32 a = A[x]; for (size_t y = 0; y < nb; y++) { u32 b = B[y], c = a & b, d = a | b;
        if (!T[c]) T[c] = 200;
        if (!T[d]) T[d] = 200; } } }      // racy writes of the same value: harmless
    size_t cnt = 0;
    #pragma omp parallel for reduction(+:cnt)
    for (uint64_t f = 0; f < (1ULL << 32); f++) if (T[f] == 200) cnt++;
    int keep = k < kmax;                                        // the last level needs no list
    if (keep) { lev[k] = malloc((cnt + 1) * 4); if (!lev[k]) { perror("malloc"); return 1; } }
    size_t j = 0; for (uint64_t f = 0; f < (1ULL << 32); f++) if (T[f] == 200) { T[f] = (unsigned char)k; if (keep) lev[k][j++] = (u32)f; }
    nlev[k] = cnt; printf("size %d: %zu\n", k, cnt); fflush(stdout);
  }
  if (argc > 2) { FILE *fh = fopen(argv[2], "r"); unsigned f; int m; long tot = 0, less = 0, und = 0, bad = 0;
    while (fscanf(fh, "%x %d", &f, &m) == 2) { tot++; int L = T[f];
      if (L == 0) { if (m > kmax + 1) und++; else if (m <= kmax) bad++; }   // not reached: L > kmax; L = m is proved when m = kmax + 1; m <= kmax would be a contradiction
      else if (L < m) { less++; printf("GAP %08x De Morgan %d monotone %d\n", f, L, m); } else if (L > m) bad++; }
    printf("monotone functions %ld | De Morgan size < monotone size: %ld | undecided (monotone size > KMAX + 1): %ld | inconsistent: %ld\n", tot, less, und, bad); }
  if (argc > 3) {                                               // control: functions not depending on x5 against the exact 4-input table (raw bytes, 0 for constants)
    FILE *fh = fopen(argv[3], "rb"); unsigned char g4[65536]; long ok = 0, bad = 0, beyond = 0;
    if (fread(g4, 1, 65536, fh) != 65536) { fprintf(stderr, "short read\n"); return 1; }
    for (u32 g = 1; g < 65535; g++) { u32 f = g | (g << 16); int L = T[f];
      if (g4[g] <= kmax) { if (L == g4[g]) ok++; else bad++; } else { if (L == 0) beyond++; else bad++; } }
    printf("control against the 4-input table: %ld agree, %ld beyond KMAX and unreached, %ld disagree\n", ok, beyond, bad); }
  return 0;
}
