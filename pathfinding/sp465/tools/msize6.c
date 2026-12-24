// SP465 T07s at 6 inputs: monotone formula size (leaves; AND / OR of fan-in 2; no constants) of monotone 6-input functions by closure by size, level by level,
// until a level would need more than OPSMAX pair operations. Prints level sizes and the sizes of the truth tables given on the command line (hex), if reached.
// usage: msize6 OPSMAX HEX...
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <omp.h>
typedef uint64_t u64;
#define HB 25
static u64 *K; static unsigned char *Vv; static const u64 HM = (1ULL << HB) - 1;
static inline u64 hmix(u64 x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
static inline int get(u64 k) { u64 i = hmix(k) & HM; for (;;) { u64 c = K[i]; if (c == k) return Vv[i]; if (c == 0) return 0; i = (i + 1) & HM; } }
static inline int put(u64 k, int v) { u64 i = hmix(k) & HM; for (;;) { u64 c = K[i]; if (c == k) return 0; if (c == 0) { K[i] = k; Vv[i] = (unsigned char)v; return 1; } i = (i + 1) & HM; } }
static u64 *lev[64]; static size_t nlev[64];
int main(int argc, char **argv) {
  double opsmax = atof(argv[1]);
  K = calloc(HM + 1, 8); Vv = calloc(HM + 1, 1);
  lev[1] = malloc(6 * 8); for (int i = 0; i < 6; i++) { u64 v = 0; for (int t = 0; t < 64; t++) if ((t >> i) & 1) v |= 1ULL << t; lev[1][i] = v; put(v, 1); } nlev[1] = 6;
  size_t total = 6; int k;
  for (k = 2; k < 64; k++) {
    double ops = 0; for (int i = 1; i <= k / 2; i++) ops += (double)nlev[i] * nlev[k - i];
    if (ops > opsmax) { printf("stop before level %d: %.3g pair operations\n", k, ops); break; }
    size_t cap = 1 << 16, n = 0; u64 *out = malloc(cap * 8);
    for (int i = 1; i <= k / 2; i++) { const u64 *A = lev[i], *B = lev[k - i]; size_t na = nlev[i], nb = nlev[k - i];
      #pragma omp parallel
      { size_t lc = 1 << 12, ln = 0; u64 *lo = malloc(lc * 8);
        #pragma omp for schedule(dynamic, 16) nowait
        for (size_t x = 0; x < na; x++) { u64 a = A[x]; for (size_t y = 0; y < nb; y++) { u64 c = a & B[y], d = a | B[y];
          if (!get(c)) { if (ln == lc) { lc *= 2; lo = realloc(lo, lc * 8); } lo[ln++] = c; }
          if (!get(d)) { if (ln == lc) { lc *= 2; lo = realloc(lo, lc * 8); } lo[ln++] = d; } } }
        #pragma omp critical
        { if (n + ln > cap) { while (n + ln > cap) cap *= 2; out = realloc(out, cap * 8); } for (size_t j = 0; j < ln; j++) out[n++] = lo[j]; }
        free(lo); } }
    size_t m = 0; for (size_t j = 0; j < n; j++) if (put(out[j], k)) out[m++] = out[j];        // the table is only read during the parallel part
    lev[k] = out; nlev[k] = m; total += m; printf("size %d: %zu new, %zu total\n", k, m, total); fflush(stdout);
    if (total >= 7828352) { printf("all non-constant monotone functions reached\n"); break; }
  }
  { const char *dump = getenv("MSIZE6_DUMP"); if (dump) { FILE *fh = fopen(dump, "w"); for (u64 i = 0; i <= HM; i++) if (K[i]) fprintf(fh, "%016llx %d\n", (unsigned long long)K[i], Vv[i]); fclose(fh); } }
  for (int a = 2; a < argc; a++) { u64 f = strtoull(argv[a], NULL, 16); int s = get(f); if (s) printf("%016llx monotone size %d\n", (unsigned long long)f, s); else printf("%016llx not reached (monotone size >= %d)\n", (unsigned long long)f, k); }
  return 0;
}
