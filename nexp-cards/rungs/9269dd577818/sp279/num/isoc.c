/* Project 279: largest common isotropic dimension of a quadratic map G : F_2^N -> F_2^m given as a table.
   Usage: isoc CAP < tables   where the input is a sequence of records: "N label" then 2^N integers.
   Output per record: "label maxdim" with the search stopped once CAP is reached.
   Depth-first search over subspaces; candidates kept as bit sets. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int N, cap, best; static uint32_t size, words;
static uint32_t *G; static uint64_t *perp;   /* perp[v] = bit set of w with B(v,w) = 0 */
static void rec(uint32_t *span, uint32_t ns, uint64_t *cand, int dim) {
  if (dim > best) best = dim;
  if (best >= cap) return;
  uint64_t *nc = malloc(words * 8); uint32_t *nspan = malloc(2 * ns * 4);
  for (uint32_t wi = 0; wi < words; wi++) {
    while (cand[wi]) {
      int b = __builtin_ctzll(cand[wi]); uint32_t v = wi * 64 + b; cand[wi] &= cand[wi] - 1;
      for (uint32_t i = 0; i < ns; i++) { nspan[i] = span[i]; nspan[ns + i] = span[i] ^ v; }
      for (uint32_t j = 0; j < words; j++) nc[j] = cand[j] & perp[(size_t)v * words + j];
      for (uint32_t i = 0; i < 2 * ns; i++) nc[nspan[i] >> 6] &= ~(1ULL << (nspan[i] & 63));
      rec(nspan, 2 * ns, nc, dim + 1);
      if (best >= cap) { free(nc); free(nspan); return; }
    }
  }
  free(nc); free(nspan);
}
int main(int argc, char **argv) {
  cap = atoi(argv[1]); char label[256];
  while (scanf("%d %255s", &N, label) == 2) {
    size = 1u << N; words = (size + 63) / 64;
    G = malloc(size * 4); perp = calloc((size_t)size * words, 8);
    for (uint32_t i = 0; i < size; i++) if (scanf("%u", &G[i]) != 1) return 1;
    for (uint32_t v = 1; v < size; v++) for (uint32_t w = 1; w < size; w++)
      if ((G[v ^ w] ^ G[v] ^ G[w] ^ G[0]) == 0) perp[(size_t)v * words + (w >> 6)] |= 1ULL << (w & 63);
    uint64_t *cand = malloc(words * 8); for (uint32_t j = 0; j < words; j++) cand[j] = ~0ULL;
    cand[0] &= ~1ULL; if (size & 63) cand[words - 1] &= (1ULL << (size & 63)) - 1;
    uint32_t span0[1] = {0}; best = 0; rec(span0, 1, cand, 0);
    printf("%s %d\n", label, best); fflush(stdout);
    free(G); free(perp); free(cand);
  }
  return 0;
}
