# Adaptive random access to words (working note)

Written 2026-12-12 19:45. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = enumerated here; **simulated** = a scaled Monte
Carlo run; **light** = read through, found consistent (all in `adapt.py`, under fate);
"mine" marks my own remarks. Conditional on NEXP ⊆ P/poly through the splicing
argument of project 185, which is reused and not re-derived.

## Verdicts

| item | verdict |
|---|---|
| (B1) the code: syndromes, weight ≥ 3J/8, any 0.8J columns span | **correct** (proved; exact at Q = 8, 16 and N = 16) |
| (B2) **safe omitted cells** | **correct** (proved; simulated at scaled parameters). In fact some labeling makes every light region succeed, so at least 0.98J pairs are good |
| (B3) **the entropy costs** | **correct** (proved; recomputed). The constants are enormous but finite: for n = 2²⁰, M = n², d = 1 the subset-index term needs a + g(a) above about 42,000 and C above about 2,700 |
| (B4) the programming | **correct** (proved; exact on small cases) |
| (B5) size order; transposed multipoint evaluation | **no circularity** (proved); the O(N·b⁴) cost is **light** |
| (B6) the single-bit case | **the present accounting cannot work for one-bit cells** (mine): naming r omitted positions among N costs log₂ C(N, r) ≥ r bits for r ≤ N/2, which is at least the r bits saved |

## 1. (B1) The code

- Any r columns of the r × N Vandermonde matrix on distinct points are independent, so r
  omitted cells are determined by the syndrome and the other cells. ✓ (Script R2:
  GF(16), r = 3, all 560 column sets; unique recovery in every trial.)
- A nonzero P of degree < Q/4 is nonzero at more than 3Q/4 points u, and for each of them
  Tr(v·P(u)) = 1 for half the v: weight > 3J/8. A set of ≥ 0.8J columns misses fewer than
  0.2J < 3J/8 positions, so no nonzero row combination vanishes on it: full row rank. ✓
  (Script R1: least weight 28 of 64 and 104 of 256; 300 random column sets at Q = 8.)

## 2. (B2) Safe omitted cells

- A path with at most d·(2JN) payload reads has at most 0.02J regions with more than
  100dN reads; any other region has ≥ N/2 cells read ≤ 200d times.
- With independent uniform labels on the segments, a cell with ≤ 200d reads has all of
  them in segments of its own label with probability ≥ (2J)^(−200d) = p. Expected usable
  low-read cells in a light region ≥ pN/2.
- Indicators of cells with disjoint segment sets are independent; a cell meets ≤ 200d
  segments of m reads each, so it is dependent on ≤ 200d·m others. Variance ≤ N(1 + 200dm).
  Chebyshev with deviation pN/4: failure ≤ 16/(p²N) + 3200d·m/(p²N) ≤ 16/(p²N) + 3200d/J². ✓
- The expected number of failing light regions is 2J times that, which is below 1 for
  large n, so some labeling has none. Then every pair without a heavy region is
  good: at least 0.98J ≥ 0.95J. ✓
- Usable means: an omitted cell is read only in segments labeled by its own region.
  So inside a segment the omitted cells that are read lie in one region, which is
  what the splice needs. ✓
- Script R4 (scaled: 6 regions of 200,000 cells, low-read = at most 2 reads, p = 1/36,
  m = 17, about 70,000 segments, a skewed read sequence with runs, 30 labelings):
  usable low-read cells per region average far above p·(low-read cells), because
  most low-read cells are unread; the variance is 4·10⁴ against the bound 7·10⁶;
  never below half the expectation. This run is far from the real parameters
  (p = (2J)^(−200d)) and only illustrates the mechanism.

## 3. (B3) Entropy

- Blanks: per pair, one region free and all but r cells of the other: 2^(J(2N−r)b). ✓
- Record: (2N − r)·b bits for an unselected pair, 2(N − r)·b for a selected one: a saving of r·b
  per selected pair, k·r·b in all with k = ⌈0.95J⌉. ✓
- Subset indices: 2k·⌈r·log₂(eN/r)⌉ with eN/r ≈ 4e/p, so about 1.9·J·r·(200d·log₂(2J) + 3.4). This is below
  0.04·J·r·b once b = log₂ N > 47.5·(200d·log₂(2J) + 4.4), a condition on a. ✓
- Other overhead: J bits for the mask and one label and one record of s + n² bits per
  segment; segments ≤ 2dJN/m + 1 ≈ 2dJ³/p². Below 0.04·J·r·b = 0.01·J·p·N·b when
  s + n² < L·p³/(c·d·J³·polylog), that is, L/n^C with C about (3 + 600d)·log_n(2J). ✓
- So some record has more than 2^(0.87·J·r·b) ≥ 2^J·2^(0.8·J·r·b) blanks. Within a record a blank is
  determined by its vector of common syndromes on the selected pairs; a ball of
  pair-distance 0.8J has at most 2^J·2^(0.8J·r·b) vectors. So two blanks of the record differ
  in more than 0.8J pairs. ✓
- Script R5, the sizes these conditions mean:

| n, M, d | log₂(1/p) | b = log₂ N must exceed | so a + g(a) above | C above |
|---|---|---|---|---|
| 2²⁰, n², 1 | 17,800 | 845,711 | 42,000 | 2,700 |
| 2²⁰, n², 3 | 53,400 | 2,536,711 | 127,000 | 8,000 |
| 2⁴⁰, n³, 1 | 49,800 | 2,365,711 | 59,000 | 3,800 |

  All finite and in the right order (C after M's exponent and d; a last), as claimed.

## 4. (B4) Programming

- Unchanged pairs: same syndrome and same unomitted contents give the same omitted
  cells, so the two blanks agree there.
- Changed pair j: keep the second region from the first blank; take the first region
  from the first or the second blank. Its syndrome is then that blank's, so the raw
  bit c_j is 1 exactly when the second blank is used. Any c supported on the changed
  pairs is realised, and with more than 0.8J changed pairs z = G·c takes every value. ✓
  (Script R3: 12 pairs of blanks over GF(16), every subset of the changed pairs.)
- Splice: both runs have the same cuts, labels and records. A segment labeled by the
  first region of a changed pair is taken from the run of the blank used there;
  every other segment from the first run. Omitted cells are read only in segments
  of their own label, and unomitted cells are common, so the induction of 185
  applies. Each written bit is a mux by one raw bit c_j; c is a linear function of z
  on the chosen support, so tapes stay affine in the seed bits and the hashing lemma
  applies. The circuit has the c_j as gates, so it does not need the right inverse. ✓

## 5. (B5) Order and cost

Verifier and EXP subroutines → e → M's exponent B → d → C → a. The number of segments is
n^(O(B·d)), independent of a, so the fragment hardware fits for large a. The payload is
2J·N·b ≈ 2L/log⁷ L bits and the syndrome circuits O(N·b⁴) gates per region, about 2L/log³ L
description bits in all, inside the budget (light check). ✓

## 6. (B6) Single bits (mine)

- With b-bit cells the saving per omitted cell is b bits and the cost of naming it is
  about log₂(1/p) = 200d·log₂(2J) bits; the argument works because b can be made much larger.
- With one-bit cells, omitting r positions saves r bits, and naming an arbitrary
  r-subset of N positions costs log₂ C(N, r) ≥ r bits for every r ≤ N/2. So "omit and index"
  can never gain, whatever p is. Omitting more than half would help in principle,
  but only a p fraction of cells is usable.
- A single-bit version therefore needs omitted positions that the decoder can
  recompute without being told, for instance fixed in advance (which is the
  non-adaptive case) or derived from the recorded transcript alone. The obstacle is
  that which cells are read depends on the omitted contents themselves.

## Script

`adapt.py`: R1 code; R2 syndromes; R3 programming; R4 labeling simulation; R5 arithmetic.
`lemma_core.py`: field arithmetic (from project 174).
