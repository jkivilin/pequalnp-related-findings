// SP465 T07s at 6 inputs, partial: De Morgan formula size (leaves; AND / OR of fan-in 2; literals x_i, NOT x_i) of 6-input functions by closure by size up to KMAX,
// in a lock-free hash table; then every monotone function listed in FILE ("hex size" per line: monotone sizes) is compared: is it reached at a size below its monotone size?
// A monotone function with monotone size m <= KMAX + 1 that is not reached below m has De Morgan size exactly m. The all-zero table is skipped (it is the constant 0).
// usage: dmsize6 KMAX HASHBITS FILE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <omp.h>
typedef uint64_t u64;
static u64 *K; static unsigned char *Lv; static u64 HM;
static inline u64 hmix(u64 x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
static inline void add(u64 k, int lvl) { if (!k) return; u64 i = hmix(k) & HM; for (;;) { u64 c = __atomic_load_n(&K[i], __ATOMIC_RELAXED); if (c == k) return;
    if (c == 0) { u64 e = 0; if (__atomic_compare_exchange_n(&K[i], &e, k, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) { Lv[i] = (unsigned char)lvl; return; } if (e == k) return; }
    i = (i + 1) & HM; } }
static inline int get(u64 k) { u64 i = hmix(k) & HM; for (;;) { u64 c = K[i]; if (c == k) return Lv[i]; if (c == 0) return 0; i = (i + 1) & HM; } }
static u64 *lev[32]; static size_t nlev[32];
int main(int argc, char **argv) {
  int kmax = atoi(argv[1]); int hb = atoi(argv[2]); HM = (1ULL << hb) - 1;
  K = calloc(HM + 1, 8); Lv = calloc(HM + 1, 1); if (!K || !Lv) { perror("calloc"); return 1; }
  lev[1] = malloc(12 * 8); for (int i = 0; i < 6; i++) { u64 v = 0; for (int t = 0; t < 64; t++) if ((t >> i) & 1) v |= 1ULL << t; lev[1][2 * i] = v; lev[1][2 * i + 1] = ~v; add(v, 1); add(~v, 1); } nlev[1] = 12;
  printf("size 1: 12\n"); size_t total = 12; int kdone = 1;
  for (int k = 2; k <= kmax; k++) {
    for (int i = 1; i <= k / 2; i++) { const u64 *A = lev[i], *B = lev[k - i]; size_t na = nlev[i], nb = nlev[k - i];
      #pragma omp parallel for schedule(dynamic, 16)
      for (size_t x = 0; x < na; x++) { u64 a = A[x]; for (size_t y = 0; y < nb; y++) { add(a & B[y], k); add(a | B[y], k); } } }
    // a key first inserted in this level has level k; a key present before keeps its level (add returns early)
    size_t cnt = 0;
    #pragma omp parallel for reduction(+:cnt)
    for (u64 i = 0; i <= HM; i++) if (K[i] && Lv[i] == k) cnt++;
    total += cnt; printf("size %d: %zu (all-zero table not counted)   table load %.2f\n", k, cnt, (double)total / (double)(HM + 1)); fflush(stdout); kdone = k;
    if (k < kmax) { if ((double)total * 8 > 0.6 * (double)(HM + 1)) { printf("stop: the next level would overfill the table\n"); break; }
      lev[k] = malloc((cnt + 1) * 8); if (!lev[k]) { perror("malloc"); return 1; } size_t j = 0; for (u64 i = 0; i <= HM; i++) if (K[i] && Lv[i] == k) lev[k][j++] = K[i]; nlev[k] = cnt; }
  }
  // monotone targets in their own table: key, monotone size, De Morgan size found (0 = not reached)
  int mb = 24; u64 MM = (1ULL << mb) - 1; u64 *MK = calloc(MM + 1, 8); unsigned char *Ms = calloc(MM + 1, 1), *ML = calloc(MM + 1, 1);
  FILE *fh = fopen(argv[3], "r"); unsigned long long f; int m; long tot = 0;
  while (fscanf(fh, "%llx %d", &f, &m) == 2) { tot++; u64 i = hmix(f) & MM; while (MK[i]) i = (i + 1) & MM; MK[i] = f; Ms[i] = (unsigned char)m; ML[i] = (unsigned char)get(f); }
  // one more level, targets only: nothing is stored except "this monotone function is reached at size kdone + 1"
  int kt = kdone + 1;
  { size_t cnt = 0; for (u64 i = 0; i <= HM; i++) if (K[i] && Lv[i] == kdone) cnt++; lev[kdone] = malloc((cnt + 1) * 8); size_t j = 0; for (u64 i = 0; i <= HM; i++) if (K[i] && Lv[i] == kdone) lev[kdone][j++] = K[i]; nlev[kdone] = cnt; }
  for (int i = 1; i <= kt / 2; i++) { const u64 *A = lev[i], *B = lev[kt - i]; size_t na = nlev[i], nb = nlev[kt - i];
    #pragma omp parallel for schedule(dynamic, 16)
    for (size_t x = 0; x < na; x++) { u64 a = A[x]; for (size_t y = 0; y < nb; y++) { for (int op = 0; op < 2; op++) { u64 c = op ? (a | B[y]) : (a & B[y]);
      u64 q = hmix(c) & MM; for (;;) { u64 e = MK[q]; if (e == c) { if (!ML[q]) ML[q] = (unsigned char)kt; break; } if (!e) break; q = (q + 1) & MM; } } } } }
  long dec = 0, less = 0, und = 0, bad = 0;
  for (u64 i = 0; i <= MM; i++) if (MK[i]) { int L = ML[i]; m = Ms[i];
    if (L) { if (L < m) { less++; if (less <= 20) printf("GAP %016llx De Morgan %d monotone %d\n", (unsigned long long)MK[i], L, m); } else if (L > m) bad++; else dec++; }
    else { if (m <= kt) bad++; else if (m == kt + 1) dec++; else und++; } }
  printf("sizes complete up to %d, targets checked at size %d | monotone functions %ld | De Morgan size = monotone size proved: %ld | De Morgan size smaller: %ld | undecided (monotone size > %d): %ld | inconsistent: %ld\n", kdone, kt, tot, dec, less, kt + 1, und, bad);
  return 0;
}
