/* Project 279: local search for m alternating forms on F_2^N with no common isotropic K-space.
   Usage: anneal N m K iters seed.  State: B(e_i, e_j) in F_2^m for i < j.
   Objective: sum over isotropic (K-1)-spaces U of the number of v outside U perpendicular to U
   (= a fixed multiple of the number of isotropic K-spaces). Moves: flip one bit of one B(e_i, e_j);
   accept if not worse, or with small probability. Prints improvements; on objective 0 prints the forms. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int N, m, K; static uint32_t size, words;
static uint8_t Bm[16][16]; static uint64_t *perp;
static uint64_t rng = 88172645463325252ULL;
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static void build(void) {
  memset(perp, 0, (size_t)size * words * 8);
  for (uint32_t v = 1; v < size; v++) {
    uint8_t row[16];
    for (int j = 0; j < N; j++) { uint8_t s = 0; for (int i = 0; i < N; i++) if ((v >> i) & 1) s ^= Bm[i][j]; row[j] = s; }
    uint8_t val = 0; uint32_t w = 0; uint64_t *p = perp + (size_t)v * words;
    for (uint32_t g = 1; g < size; g++) {          /* Gray code walk over w */
      int b = __builtin_ctz(g); w ^= 1u << b; val ^= row[b];
      if (val == 0) p[w >> 6] |= 1ULL << (w & 63);
    }
  }
}
static uint64_t total;
static void rec(uint32_t *span, uint32_t ns, uint64_t *cand, int dim, uint32_t last) {
  if (dim == K - 1) { uint64_t c = 0; for (uint32_t j = 0; j < words; j++) c += __builtin_popcountll(cand[j]); total += c; return; }
  uint64_t *nc = malloc(words * 8); uint32_t nspan[64];
  for (uint32_t v = last + 1; v < size; v++) {
    if (!((cand[v >> 6] >> (v & 63)) & 1)) continue;
    int ok = 1; for (uint32_t i = 1; i < ns; i++) if ((span[i] ^ v) < v) { ok = 0; break; }
    if (!ok) continue;
    for (uint32_t i = 0; i < ns; i++) { nspan[i] = span[i]; nspan[ns + i] = span[i] ^ v; }
    const uint64_t *p = perp + (size_t)v * words;
    for (uint32_t j = 0; j < words; j++) nc[j] = cand[j] & p[j];
    for (uint32_t i = 0; i < 2 * ns; i++) nc[nspan[i] >> 6] &= ~(1ULL << (nspan[i] & 63));
    rec(nspan, 2 * ns, nc, dim + 1, v);
  }
  free(nc);
}
static uint64_t objective(void) {
  build(); total = 0;
  uint64_t *cand = malloc(words * 8); for (uint32_t j = 0; j < words; j++) cand[j] = ~0ULL;
  cand[0] &= ~1ULL; if (size & 63) cand[words - 1] &= (1ULL << (size & 63)) - 1;
  uint32_t span0[1] = {0}; rec(span0, 1, cand, 0, 0); free(cand); return total;
}
int main(int argc, char **argv) {
  N = atoi(argv[1]); m = atoi(argv[2]); K = atoi(argv[3]); long iters = atol(argv[4]); rng ^= (uint64_t)atol(argv[5]) * 0x9E3779B97F4A7C15ULL;
  size = 1u << N; words = (size + 63) / 64; perp = malloc((size_t)size * words * 8);
  for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) { Bm[i][j] = rnd() & ((1 << m) - 1); Bm[j][i] = Bm[i][j]; }
  uint64_t cur = objective(), bestv = cur; printf("start %llu\n", (unsigned long long)cur); fflush(stdout);
  for (long it = 0; it < iters && cur > 0; it++) {
    int i = rnd() % N, j = rnd() % N; if (i == j) continue; uint8_t bit = 1 << (rnd() % m);
    Bm[i][j] ^= bit; Bm[j][i] ^= bit;
    uint64_t nv = objective();
    if (nv <= cur || (rnd() % 1000) < 15) { cur = nv; if (cur < bestv) { bestv = cur; printf("it %ld best %llu\n", it, (unsigned long long)bestv); fflush(stdout); } }
    else { Bm[i][j] ^= bit; Bm[j][i] ^= bit; }
  }
  printf("final %llu best %llu\n", (unsigned long long)cur, (unsigned long long)bestv);
  if (cur == 0) { printf("FORMS N=%d m=%d K=%d:", N, m, K); for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) printf(" %d", Bm[i][j]); printf("\n"); }
  return 0;
}
