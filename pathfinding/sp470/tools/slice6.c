// SP470 S2 / S3: monotone formula depth (AND / OR of fan-in 2, variable leaves) of every slice function of 6 inputs, by closure over depth levels 0..4 in a hash table.
// A k-slice function is 0 below weight k, 1 above, arbitrary on weight k. Every monotone 6-input function has monotone depth at most 5 (sp466), so "not reached by depth 4" means depth 5.
// Also prints the monotone depth of the triangle function on the 6 edges of K4 and of its slices.
// usage: slice6
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
#define HB 24
static u64 *K; static unsigned char *Dp; static const u64 HM = (1ULL << HB) - 1; static size_t nkeys;
static inline u64 hmix(u64 x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
// keys are stored as f + 1 so that the all-zero table can be a key; the all-ones table would overflow and is handled separately
static int get(u64 f) { if (f == ~0ULL) return 0; u64 k = f + 1, i = hmix(k) & HM; for (;;) { if (K[i] == k) return Dp[i]; if (!K[i]) return -1; i = (i + 1) & HM; } }
static int put(u64 f, int d) { if (f == ~0ULL) return 0; u64 k = f + 1, i = hmix(k) & HM; for (;;) { if (K[i] == k) return 0; if (!K[i]) { K[i] = k; Dp[i] = (unsigned char)d; nkeys++; return 1; } i = (i + 1) & HM; } }
static int mdepth(u64 f) { int d = get(f); return d < 0 ? 5 : d; }
int main(void) {
  K = calloc(HM + 1, 8); Dp = calloc(HM + 1, 1);
  u64 *L = malloc(8 * 8); size_t n = 0; u64 var[6];
  // depth 0: the six variables and the two constants (constants as leaves change no depth of a non-constant function; they are included so that slices at k = 0 and k = 7 are defined)
  for (int i = 0; i < 6; i++) { u64 v = 0; for (int t = 0; t < 64; t++) if ((t >> i) & 1) v |= 1ULL << t; var[i] = v; put(v, 0); L[n++] = v; }
  put(0, 0); L[n++] = 0; L[n++] = ~0ULL;
  printf("monotone depth <= 0: %zu functions\n", n);
  for (int d = 1; d <= 4; d++) { size_t cap = 1 << 20, m = 0; u64 *N = malloc(cap * 8);
    for (size_t a = 0; a < n; a++) for (size_t b = a; b < n; b++) for (int op = 0; op < 2; op++) { u64 c = op ? (L[a] | L[b]) : (L[a] & L[b]);
      if (put(c, d)) { if (m == cap) { cap *= 2; N = realloc(N, cap * 8); } N[m++] = c; } }
    L = realloc(L, (n + m) * 8); for (size_t j = 0; j < m; j++) L[n + j] = N[j]; n += m; free(N);
    printf("monotone depth <= %d: %zu functions\n", d, n); fflush(stdout); }
  int w[64]; for (int t = 0; t < 64; t++) w[t] = __builtin_popcount(t);
  for (int k = 0; k <= 6; k++) { int pos[20], np = 0; u64 base = 0; for (int t = 0; t < 64; t++) { if (w[t] > k) base |= 1ULL << t; if (w[t] == k) pos[np++] = t; }
    size_t hist[6] = {0};
    for (u64 a = 0; a < (1ULL << np); a++) { u64 f = base; for (int j = 0; j < np; j++) if ((a >> j) & 1) f |= 1ULL << pos[j]; hist[mdepth(f)]++; }
    printf("k = %d: %llu slice functions; by monotone depth 0..5:", k, 1ULL << np); for (int d = 0; d <= 5; d++) printf(" %zu", hist[d]); printf("\n"); }
  // triangle on K4: edges 01,02,03,12,13,23 as inputs 0..5; triangles {01,02,12}, {01,03,13}, {02,03,23}, {12,13,23}
  int tri[4] = { 1 | 2 | 8, 1 | 4 | 16, 2 | 4 | 32, 8 | 16 | 32 }; u64 T = 0; for (int t = 0; t < 64; t++) for (int q = 0; q < 4; q++) if ((t & tri[q]) == tri[q]) T |= 1ULL << t;
  printf("triangle on K4: truth table %016llx monotone depth %d\n", (unsigned long long)T, mdepth(T));
  for (int k = 0; k <= 6; k++) { u64 f = 0; for (int t = 0; t < 64; t++) if (w[t] > k || (w[t] == k && ((T >> t) & 1))) f |= 1ULL << t; printf("  slice k = %d: truth table %016llx monotone depth %d\n", k, (unsigned long long)f, mdepth(f)); }
  return 0;
}
