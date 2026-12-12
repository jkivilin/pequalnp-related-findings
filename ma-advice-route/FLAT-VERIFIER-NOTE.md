# A short point-list verifier against unions of affine flats (working note)

Written 2026-12-12 22:31. Nothing was posted. Status words: **proved** = argument re-derived or
found here (paper, not machine-checked); **exact** = computed here at toy size
(`flats.py`, under fate); **read** = the hub question 070b7bba, fetched into `hub-item/`;
**from memory** = a literature fact I did not look up; "mine" marks my own remarks.
Unconditional.

## Verdicts

| item | verdict |
|---|---|
| (1) the multiset T; the constant .039 | **correct** (proved; toy T built and checked exhaustively) |
| (2) S; the rank-b < d case of the 3/2 bound | **correct** (proved; toy S checked on all 43,180 flats) |
| (3) acceptance rule, completeness, soundness | **correct** (proved) |
| (4) size O(r·k²·log k); where the two k come from | **correct**: one from L = 16kg, one from 2^d ≈ 4k..8k in M |
| (5) beating the second k | **not within this family** (proved, mine): any S of the form {(u, au, …, a^(g−1)u)} needs L·M > 2.25·k²·(g − 1)(t − d + 1) ≈ 1.7·r·k². In the general translate model the bound is only Ω(r·k), and a random S of size O(r·k·log k) works; I found no explicit one |

## 1. T

- (1 + q)·2^(−1.5q) ≤ exp(q − 1.5q·ln 2) = exp(−0.0397q) for all q, from ln(1 + q) ≤ q; the supremum of the exponent over (0, 1] is
  −0.0397, at q → 0. So .039 is right. ✓ (Script F1.)
- If every system has potential 2^(X − 3qM/2) summing below 1, every X ≤ 3qM/2. At most 2^(d(t+1)) systems, each
  with expectation ≤ exp(−.039·2^(−d)·M) = exp(−1.248·(d(t + 1) + 1)), against ln 2·d(t + 1) = 0.693·d(t + 1): the sum is below 1. ✓
- Conditional expectations: M draws × Q candidates × 2^(d(t+1)) systems, with d(t + 1) ≈ 5·log₂² n: time 2^(O(log² n)). ✓
- Script F2: t = 4, d = 2, M = 1,408, greedy by exact conditional expectation over
  all 171 flats: every flat of codimension j holds at most 1.0000·2^(−j) of T (bound 1.5).

## 2. S

- A linear form on the r-bit prefix is (w_0, …, w_(g−1)) ↦ Σ Tr(c_i·w_i) with some c_i ≠ 0; on (u, au, …) it is u ↦ Tr(P(a)·u) with
  P = Σ c_i·a^i nonzero of degree < g. So it vanishes identically in u for ≤ g − 1 values of a. ✓
- For d independent forms and rank b(a) of the pulled-back system, Σ_a (2^(d−b(a)) − 1) ≤ (2^d − 1)(g − 1), so the average
  of 2^(−b) is ≤ 2^(−d) + (g − 1)/L ≤ 1/(4k) + 1/(16k). ✓
- **Rank b < d.** For a fixed a the pulled-back system is either inconsistent (no
  point) or an affine flat of codimension exactly b in F_Q. T was built for
  every codimension j ≤ d, so it holds ≤ (3/2)·2^(−b) of T. That is why T must handle all
  j ≤ d and not only j = d; the application is correct. ✓ Hence ≤ (3/2)·5/(16k) = 15/(32k) of S in any flat
  of codimension ≥ d (a flat of larger codimension lies in one of codimension d).
- Script F3 (F₂⁸ = F₁₆², g = 2): over all flats of codimension 2 the largest
  fraction is 0.344 (L = 8) and 0.300 (L = 15), within the bounds 0.5625 and 0.475.

## 3. Acceptance

- Soundness: a translate of S meets a flat as S meets a translated flat, so k
  flats hold ≤ 15/32 < 1/2 of any translate, with multiplicity. ✓
- Completeness: the average over translates of the fraction inside a set of
  density ≥ 2/3 is ≥ 2/3, so some translate has ≥ 2/3 > 1/2. ✓
- If every listed point must lie in the translate, the translate is the first
  listed point plus an element of S: L·M candidates. ✓
- The hub question (read) asks for time 2^(O(n)); this verifier runs in 2^(O(log² n)), well inside.

## 4. Size

L·M = 16k·⌈r/t⌉·32·2^d·(d(t + 1) + 1) ≈ 512·r·k·2^d·d, between 2,000 and 4,000·r·k²·log₂ k (script F4). First k: L ≥ 16k(g − 1) so
that the ≤ g − 1 degenerate values of a weigh ≤ 1/(16k). Second k: M ∝ 2^d ≥ 4k, the number of
samples needed to see flats of density 2^(−d) within a factor 3/2.

## 5. The second factor k (mine)

**(a) Any translate test needs Ω(r·k) points (proved).** A test of the form "the list
contains more than a θ fraction of a translate of a fixed multiset S" is sound
only if no k flats hold a θ fraction of S, and complete for every set of density
2/3 only if θ ≤ 2/3 + o(1) (a random set of that density has no better translate
once |S| ≫ r). Any r − d + 1 points lie in a flat of codimension d, so k flats cover
k(r − d + 1) points of S: |S| > 1.5·k·(r − d + 1).

**(b) A random S of size O(r·k·log k) works (proved, standard).** For one flat the expected
fraction is ≤ 1/(4k); Chernoff at relative error 1/2 and a union over 2^(d(r+1)) flats
need |S| = O(k·d·r). This is the post's existential count in the translate model.

**(c) The post's family needs Ω(r·k²) (proved).** Let S = {(u, au, …, a^(g−1)u) : u ∈ T, a ∈ A} for any multiset T ⊆ F_Q, |T| = M, and any
set A of L field elements, with d ≤ t.
- Take P = a − a₀ times any fixed polynomial with g − 1 roots in A in all, and d
  values λ_i independent over F₂. The d forms u ↦ Tr(λ_i·P(a)·u) are independent and vanish on the
  whole fibre of every root. So one flat of codimension d holds ≥ (g − 1)/L of S, and k
  flats with disjoint root sets hold k(g − 1)/L: L > 1.5·k·(g − 1).
- Take forms that look only at the first block (constant polynomials): the
  flat is F′ × everything for a flat F′ of codimension d in F_Q, which can hold any
  t − d + 1 points of T. So M > 1.5·k·(t − d + 1).
- Hence L·M > 2.25·k²·(g − 1)(t − d + 1) ≈ 1.7·r·k² (with d/t ≈ 1/4), for every choice of T, A and t. So in this
  family only the log k factor and the constant can be improved; the larger
  clock 2^(O(n)) (which would allow t up to about n/log n) does not help, because
  the bound does not depend on t.

**(d) Small-bias sets also give k² (from memory).** If every nonzero linear form has
bias ≤ ε on S, a flat of codimension d holds ≤ 2^(−d) + ε of S (proved, by expanding the
indicator in characters), so ε = 1/(4k) suffices. But ε-biased sets in F₂^r have size
at least about r/(ε²·log(1/ε)) (from memory), again r·k². Two-sided control of all
parities is more than is needed and costs the second k.

**(e) What would beat it.** In code language: the r × |S| matrix with the points of S
as columns generates a binary code of length m = |S| and dimension r, and
"no flat of codimension d through the origin holds more than m/(2k) points" says
that every d-dimensional subcode has support ≥ m(1 − 1/(2k)): the d-th generalised
Hamming weight is within m/(2k) of the length. The generalised Singleton bound
gives m ≥ 2k(r − d) (the same Ω(r·k)). So the question is an explicit binary code
family of length Õ(r·k) whose (log₂ 4k)-th generalised Hamming weight is at least
m(1 − 1/(2k)), with the same for nonzero right sides. Equivalently, a one-sided
(disperser-type) property for affine sources of dimension d with error about
2^(−d); the extractor-type version cannot reach error below about 2^(−d/2). I do not
know an explicit construction with these parameters and did not search the
literature. **Unproved; no construction found.**

**(f) Outside the translate model** I have nothing: deciding whether given points
are covered by k flats is a hard clustering problem in general, so a verifier
needs some structure in the list.

## Script

`flats.py`: F1 the constant and the potential sum; F2 toy T; F3 toy S; F4 sizes
and lower bounds. (F3 prints 1/L for the fibre flat as the argument's value; the
flat itself is not constructed in the script.)

## Correction to (c) (2026-12-12, after pjscruggs 20349291)
(c) The post's family S = {r-bit prefix of (u, au, …, a^(g−1)u) : u ∈ T, a ∈ A}, |T| = M, |A| = L, needs Ω(r·k²) points.
- **The fibre count.** Put e = ⌊(r − d)/t⌋. That's g − 1 if at least d bits of the last block survive truncation, and g − 2 otherwise.
  - Any e whole fibres span at most e·t ≤ r − d dimensions, so one flat of codimension d contains them, and k flats contain k·e fibres.
  - Forms on the first block alone give flats F′ × (everything). A flat F′ of codimension d in F_Q contains any t − d + 1 points of T.
- **The bound, at the post's threshold.** The post accepts on more than half, so soundness requires L ≥ 2k·e and M ≥ 2k(t − d + 1). Hence L·M ≥ 4k²·⌊(r − d)/t⌋·(t − d + 1) ≈ 4·r·k²·(1 − d/t).
- **At other thresholds.** For a translate test with any threshold θ ≤ 2/3, the constants 2 become 1.5, and the product becomes 2.25·k²·⌊(r − d)/t⌋·(t − d + 1).
- **What changed.** The earlier version had g − 1 in place of ⌊(r − d)/t⌋. That's wrong when fewer than d bits of the last block survive; pjscruggs pointed this out. The Ω(r·k²) conclusion is unchanged.
