# A continuous moment bound and its projection version (working note)

Written 2026-12-12 23:00. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here on small supports;
**estimate** = numerical evaluation of the asymptotic numbers (`moments.py`, under
fate). The section mean lemma is the one checked in project 189 A. The Lean proof
mentioned in the post was not seen. "mine" marks my own remarks. Unconditional.

## Verdicts

| item | verdict |
|---|---|
| the downset D and M(p) ≤ Σ_(S∈D) p^|S| | **correct** (proved; exact) |
| the Gram pairing, |S| + |T| ≥ h | **correct** (proved; exact, with an explicit perfect matching) |
| **the real-parameter estimate**: downset weight ≤ N^(log₂(1+z)) for real z ≥ 1 | **correct** (proved; 12,000 cases) |
| monotonicity and the claim log₂ M(pq) ≤ c + q^α(k·log₂(1 + p) + c·log₂(1/p) − c) | **correct** (proved; exact on 220 supports) |
| the example: fraction ≤ 2^(−(a−g−C−o(1))n), every fixed C < 2 at a = 4, g = 2 | **correct asymptotically**; the o(n) term decays like (log n)^(−0.44), so it takes effect extremely late (estimate) |
| **the Markov step** and the projection bound | **correct** (proved; exact on 660 projections) |
| the final count 2^((C+β−1+o(1))n) against 2^(3n) | **correct asymptotically** (same remark) |

## 1. The basic bound

- **Downset.** If a mask depends on earlier ones, multiplying the dependence by a
  further variable gives a dependence of the larger mask on earlier masks
  (degrees do not increase beyond it). So the kept masks form a downset, and
  the number of kept masks of size ≤ j is H_j, which bounds the number of points of
  weight ≤ j. Hence M(p) ≤ Σ_(S∈D) p^|S|. ✓
- **Pairing.** The evaluation matrix on D × W is invertible, so its Gram matrix is;
  the Gram entry at (S, T) is Σ_W x^(S∪T), zero when |S ∪ T| < h. A nonzero determinant gives a
  permutation with all entries nonzero, so |S| + |σ(S)| ≥ h and Σ p^|S| ≤ p^h·Σ_T p^(−|T|). ✓
- **Real z ≥ 1.** Split a downset on a coordinate: the masks without it (A of
  them) and those with it, stripped (B of them, a subset of the first, so
  A ≥ B); both are downsets. A^a + z·B^a ≤ (A + B)^a with a = log₂(1 + z) ≥ 1: with t = A/B ≥ 1, (t + 1)^a − t^a is increasing
  (convexity) and equals z at t = 1. ✓ This is the mirror image of the step in
  project 206, where a < 1 and the difference decreases; both directions are
  right for their range.
- So log₂ M(p) − c ≤ k·log₂(1 + p) + c·log₂(1/p) − c. A subcube attains it. ✓
- **Scaling.** (log₂ M(p) − c)·p^(−α) is nondecreasing (derivative test: p·M′ ≥ M·(log₂ M − c)/2 from the section mean lemma
  and Jensen for x·log x). So log₂ M(pq) − c ≤ q^α·(log₂ M(p) − c) ≤ q^α·(bracket); the last step is valid
  whatever the sign. ✓
- Script M1–M3: random downsets with six real z ≥ 1; 220 supports (R = 5..8,
  heights computed directly): downset property, invertible Gram matrix
  supported on |S ∪ T| ≥ h with a perfect matching, the chain of inequalities
  (equality occurs), monotonicity, and the claim on a 6 × 6 grid of (p, q).

## 2. The example

p = n^(1−g), q = (log₂ n)^(−2): the bracket is ≤ 1.44n + C(g − 1)·n·log₂ n, and q^α = (log₂ n)^(−1.44), so q^α·bracket = O(n·(log n)^(−0.44)) = o(n).
(pq)^(−t) = 2^((g−1+o(1))n) and C(R, t) = 2^((a−1+o(1))n). ✓ So the fraction is ≤ 2^(−(a−g−C−o(1))n): for R = n⁴, |W| ≤ 2^(n²) this excludes covering the
ball for every fixed C < 2, which meets the flat examples above 2.
- Estimate (script M5, a = 4, g = 2): the bound beats the ball count for
  C = 1.75 only from about n = 2¹⁶⁰, and for C = 1.99 not yet at n = 2¹⁶⁰. The
  statement is asymptotic and correct; the convergence is very slow (mine).

## 3. The projection version

- Consistency: at m = R it is the claim (A·c + λ·h is the right side rewritten); at m = 0 it
  reads λ·k ≤ A·c + λ·h, true since λ ≤ 1 ≤ A.
- supp g has height ≥ H = h − l + j and expected size ≤ U = |W|·2^(j−l). The unprojected bound is
  2^(A·k_G − (A−λ)·H′) for a support of size 2^(k_G) and height H′ ≥ H, and A ≥ λ, so H may be used in place
  of H′. With |supp g| ≤ 16U: ≤ 16^A·2^(A(k+j−l−H) + λH) = 16^A·2^(Ac + λH). For H < 0 the trivial bound 16U = 16·2^(c+H) is
  smaller still. ✓
- **Markov.** The bound is convex in the size (exponent A > 1), so one cannot
  average it; hence the truncation. Pr[size > 16U] ≤ 1/16 and Pr[g(y) = 1] ≥ 3/16 for an assigned y, so
  Pr[g(y) = 1 and size ≤ 16U] ≥ 1/8. ✓ Then Σ_(bin j) (pq)^|y| ≤ 8·16^A·2^(Ac + λH), and K_y^λ ≤ 2^((l−j)λ) turns H into h. Summing: factor 8(l + 1)·16^A. ✓
- **Combined kernels.** For b copies, W^b has height ≥ b·h (a monomial of degree < bh has
  degree < h in some block), size and fibre counts multiply, and A, λ depend only on
  p, q. The single-instance argument, Markov step included, is applied to the
  product with kernel length b·l; the factor 8(bl + 1)·16^A disappears under b-th roots. ✓
- Script M4: 660 random affine surjections on the 220 supports, 36 pairs
  (p, q): never violated, equality occurs.

## 4. The application

A fibre of degree ≤ J has ≥ 2^(h−J) points, so the number of such ball fibres is ≤ 2^(Ac + λJ)·(pq)^(−t). With
p = n^(1−β), q = (log₂ n)^(−2): A = 1 + o(1), λ·J = o(n), (pq)^(−t) = 2^((β−1+o(1))n): count 2^((C+β−1+o(1))n), below 2^(3n) iff β < 4 − C. ✓ Estimate: at C = 2.5, β = 1.4
(limit 2.9n) the bound is still 3.05n at n = 2²⁵⁰ against a ball of 3.04n, so
again the statement is asymptotic with very slow convergence.

## Script

`moments.py`: M1 downsets; M2 pairing and chain; M3 the claim; M4 projections;
M5 numbers. (The first run overflowed a float in one M5 line at n = 2⁶⁴⁰; I
replaced that size by 2²⁵⁰ and reran.)
