/* SP465 engine E-PC1 (fast): least number of leaves and least depth of a decision tree, with ordinary or parity queries, for the
   falsified-clause search problem of a small CNF. Same recursion as the reference tools/pdt.py. Own code.
   N (number of variables) is a compile-time constant: build one binary per N with  nice gcc -O2 -DN=8 -o bin/pdt8 tools/pdt.c
   Input (stdin): the dump written by "pdt2.py FORMULA dump": first line "n C", then C lines, each the set of assignments falsifying one
   clause as a hexadecimal number of 2^N bits (bit t = assignment t).
   Usage: pdtN MODE TABLE_LOG2 < dump      MODE: parity | ordinary     TABLE_LOG2: log2 of the hash-table capacity (sized up front; the
   program aborts cleanly when the table is 90 per cent full; it never grows).
   A state is the set of assignments still possible (an affine subspace, or a subcube in ordinary mode), a bitmask of 2^N bits. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#ifndef N
#error "compile with -DN=<number of variables>"
#endif
#define P (1u << N)
#define W ((P + 63) / 64)
typedef struct { uint64_t w[W]; } mask;
typedef struct { mask key; uint32_t leaves; uint8_t depth; uint8_t used; } entry;
static entry *tab; static uint64_t cap, fill; static mask *fals; static int nfals; static mask *H; static int nH;
static inline int is_zero(const mask *a) { for (unsigned i = 0; i < W; i++) if (a->w[i]) return 0; return 1; }
static inline int eq(const mask *a, const mask *b) { for (unsigned i = 0; i < W; i++) if (a->w[i] != b->w[i]) return 0; return 1; }
static inline uint64_t hash(const mask *a) { uint64_t h = 0x9E3779B97F4A7C15ull;
  for (unsigned i = 0; i < W; i++) { h ^= a->w[i]; h *= 0xBF58476D1CE4E5B9ull; h ^= h >> 29; } return h; }
static void solve(const mask *A, uint32_t *leaves, uint8_t *depth) {
  uint64_t i = hash(A) & (cap - 1);
  while (tab[i].used) { if (eq(&tab[i].key, A)) { *leaves = tab[i].leaves; *depth = tab[i].depth; return; } i = (i + 1) & (cap - 1); }
  uint32_t bs = 0xFFFFFFFFu; uint8_t bd = 255;
  for (int c = 0; c < nfals; c++) { int inside = 1;
    for (unsigned k = 0; k < W; k++) if (A->w[k] & ~fals[c].w[k]) { inside = 0; break; }
    if (inside) { bs = 1; bd = 0; break; } }
  if (bs != 1) {
    for (int h = 0; h < nH; h++) { mask a0, a1; int z0 = 1, z1 = 1;
      for (unsigned k = 0; k < W; k++) { a0.w[k] = A->w[k] & H[h].w[k]; a1.w[k] = A->w[k] & ~H[h].w[k]; if (a0.w[k]) z0 = 0; if (a1.w[k]) z1 = 0; }
      if (z0 || z1) continue;
      uint32_t s0, s1; uint8_t d0, d1; solve(&a0, &s0, &d0); solve(&a1, &s1, &d1);
      if (s0 + s1 < bs) bs = s0 + s1;
      uint8_t d = (d0 > d1 ? d0 : d1) + 1; if (d < bd) bd = d; } }
  /* the table may have changed during the recursion: find the slot again */
  i = hash(A) & (cap - 1); while (tab[i].used) i = (i + 1) & (cap - 1);
  if (fill * 10 >= cap * 9) { fprintf(stderr, "ABORT: hash table 90 per cent full (%llu entries); rerun with a larger TABLE_LOG2\n", (unsigned long long)fill); exit(3); }
  tab[i].key = *A; tab[i].leaves = bs; tab[i].depth = bd; tab[i].used = 1; fill++;
  *leaves = bs; *depth = bd; }
int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: %s parity|ordinary TABLE_LOG2 < dump\n", argv[0]); return 2; }
  int parity = !strcmp(argv[1], "parity"); int lg = atoi(argv[2]); cap = 1ull << lg;
  int n, C; if (scanf("%d %d", &n, &C) != 2 || n != N) { fprintf(stderr, "dump is for n = %d, binary is for N = %d\n", n, N); return 2; }
  fals = calloc(C, sizeof(mask)); nfals = C; char *buf = malloc(P / 4 + 16);
  for (int c = 0; c < C; c++) { if (scanf("%s", buf) != 1) return 2; int len = strlen(buf);
    for (int j = 0; j < len; j++) { char ch = buf[len - 1 - j]; uint64_t v = ch <= '9' ? ch - '0' : (ch | 32) - 'a' + 10; fals[c].w[(j * 4) / 64] |= v << ((j * 4) % 64); } }
  nH = parity ? (int)P - 1 : N; H = calloc(nH, sizeof(mask));
  for (int h = 0; h < nH; h++) { unsigned form = parity ? (unsigned)h + 1 : 1u << h;
    for (unsigned t = 0; t < P; t++) if (!(__builtin_popcount(t & form) & 1)) H[h].w[t / 64] |= 1ull << (t % 64); }
  tab = calloc(cap, sizeof(entry)); if (!tab) { fprintf(stderr, "cannot allocate the table\n"); return 2; }
  mask full; memset(&full, 0, sizeof full); for (unsigned t = 0; t < P; t++) full.w[t / 64] |= 1ull << (t % 64);
  for (unsigned t = 0; t < P; t++) { int ok = 0; for (int c = 0; c < C && !ok; c++) if (fals[c].w[t / 64] >> (t % 64) & 1) ok = 1;
    if (!ok) { fprintf(stderr, "formula is satisfiable\n"); return 2; } }
  uint32_t s; uint8_t d; solve(&full, &s, &d);
  printf("{\"n\": %d, \"mode\": \"%s\", \"clauses\": %d, \"leaves\": %u, \"depth\": %u, \"states\": %llu, \"engine\": \"pdt.c\"}\n", N, argv[1], C, s, d, (unsigned long long)fill);
  return 0; }
