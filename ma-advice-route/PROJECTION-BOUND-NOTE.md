# A projection bound with no prefactor (working note)

Written 2026-12-12 21:37. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here at toy size (`proj.py`, under
fate); **estimate** = numerical evaluation of the asymptotic numbers; **read** = the hub
item, fetched into `hub-item/`; "mine" marks my own remarks, and section 4 is
exploratory and **unproved**. The bound rests on the weight bound of 20346547, checked
in project 189 A. Unconditional.

## Verdicts

| item | verdict |
|---|---|
| (1) the single-copy step, loss 16(ℓ + 1)/3 | **correct** (proved; pieces exact) |
| (2) **the tensorization** | **correct** (proved): both sides are exact b-th powers and the loss is 16(bℓ + 1)/3 |
| the inequality Σ_y K_y^u·p^|y| ≤ |W|·2^(−h(1−u)) | **correct**; holds in all 23,000 toy cases, with equality attained |
| (3) the application, 2.95n against 3n | **correct asymptotically** (estimate: it starts to work between n = 2²⁰ and 2⁴⁰) |
| what it answers | the hub question b4c00c8a **as asked** (read), with ε = 4/5, at surplus ⌊7n/4⌋ |
| (4) two incompatible projections | **nothing found** (mine, unproved) |

## 1. Single copy

- **Degree.** f(y, L(v)) has degree ≤ R − h in (y, v); summing over v keeps only monomials with all j
  bits of v, so deg g ≤ R − h − j = m − H with H = h − ℓ + j. ✓ (Script P1, 300 cases.)
- **Weight.** Each L(v) is uniform, so E|supp g| ≤ 2^j·|W|·2^(−ℓ). ✓
- **Weight bound on g.** For 0 ≤ H ≤ m: Σ g(y)·p^|y| ≤ |supp g|·2^(−H(1−u)); trivial for H ≤ 0; g = 0 for H > m. ✓
- **Bins.** For occupied y take the first j with μ = 2^(j−ℓ)·K_y ≥ 1/4 (it exists, μ ≥ 1 at j = ℓ). For
  j = 0, Pr[g(y) = 1] = μ ≥ 1/4. For j ≥ 1, μ < 1/2, and with X the hit count, 1_(X=1) ≥ X − X(X − 1) and
  E[X(X − 1)] ≤ μ² by pairwise independence, so Pr[g(y) = 1] ≥ μ − μ² ≥ 3/16. ✓ (Script P2: exact
  over all affine maps for all 255 fibres in F₂³ and samples in F₂⁴; minimum 0.205.)
- **Sum.** In bin j, K_y^u ≤ 2^(u(ℓ−j)), so the bin contributes at most
  (16/3)·|W|·2^(u(ℓ−j) + j − ℓ − H(1−u)) = (16/3)·|W|·2^(−h(1−u)): the exponents cancel exactly. ℓ + 1 bins. ✓

## 2. Tensorization

- W^b is the support of Π f(x_i) on bR bits, of degree ≤ b(R − h) = bR − bh. So R, h, m, ℓ all scale by b. ✓
- For the blockwise projection the fibre counts are products, K_(y_1..y_b) = Π K_(y_i), and p^|y|
  is multiplicative, so the left side is exactly (Σ_y K_y^u·p^|y|)^b; the right side is (|W|·2^(−h(1−u)))^b; u
  depends only on p. ✓
- The single-copy bound is applied to the product instance as it stands (the
  product fibres are binned afresh into bℓ + 1 bins), so the loss is 16(bℓ + 1)/3, whose
  b-th root tends to 1. ✓ No step uses a product of the single-copy bins.
- Consistency: at m = R it is the weight bound; at m = 0 it reads |W| ≥ 2^h. Script P3: random
  polynomials and XORs of flats on 6 to 9 bits, random affine surjections onto 0
  to R bits, ten values of p: never violated, largest ratio 1.000000.

## 3. The application

- Kernel of dimension h, quotient coordinates from images of unit vectors: weight
  ≤ t points in those coordinates are images of ball points, so K_y > 0 there. The
  quotient ball has 2^((3+o(1))n) points. ✓
- With p = n^(−6/5): u = n^(−0.866) and u·h = n^(1.134), which is not small, but it appears on both
  sides and cancels: a ball fibre with K_y ≥ 2^(h−J) contributes ≥ 2^(u·h − u·J)·p^t = 2^(u·h − o(n) − 1.2n), against the
  total 2^(7n/4 + u·h). So at most 2^((2.95+o(1))n) such fibres. ✓ u·J = n^(0.934) = o(n). ✓
- A nonempty fibre with fewer than 2^(h−J) points carries a nonzero polynomial on h
  bits of degree > J. ✓
- Estimate (script P4): the count beats the ball at n = 2⁴⁰ (3.11n against 3.17n) but
  not at n = 2²⁰ (3.35n against 3.29n).
- **What it answers (read).** The hub question asks whether every h-dimensional
  subspace has some coset of restricted degree ≥ n^(1+ε). This gives more: for every
  such subspace, all but a 2^(−(0.05−o(1))n) fraction of the cosets indexed by the quotient ball,
  with ε = 4/5. It does not touch the sparse-ball conjecture's own gap (surplus
  between 1.61n and 2n).
- (mine) Counting alone (Σ K_y ≤ |W|) gives degree > J only for J < 3n − c, so the superlinear
  range is where the bound is needed. The same choice of p = n^(−β) works whenever
  ε < (3 − c/n)/(2 ln 2), about 0.90 at c = 7n/4.

## 4. Two incompatible projections (mine; exploratory, unproved)

- The joint map x ↦ (π₁x, π₂x) is itself a projection, with kernel U₁ ∩ U₂, and the theorem
  already covers it when the two quotient coordinate systems are jointly
  independent. It then bounds Σ K_(y₁,y₂)^u·p^(|y₁|+|y₂|). The occupied pairs guaranteed by the ball are only
  the diagonal ones (π₁x, π₂x), at twice the weight, so I see no gain in the count.
- The coarse bound does not follow from the fine one or conversely: K^u is
  subadditive, which goes the right way, but the weights p^|y| go the other way.
- A fibre of U₁ ∩ U₂ lies in one fibre of each, and degree can only drop on
  restriction; so high degree on most U₁-cosets and most U₂-cosets says nothing
  by itself about a common refinement. A statement coupling the two would need
  a new inequality; I did not find one, and tried no numerics.

## Script

`proj.py`: P1 degree of g; P2 the 3/16 bound; P3 the inequality; P4 the numbers.
