# A coset-degree necessary condition for the sparse polynomial test case (working note)

Written 2026-12-12 18:50. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = computed here by enumeration (`coset.py`, under
fate); "mine" marks my own remarks. Unconditional. The hub task page d4c291310ac9
could not be read (the server answered "unknown-task"); the two hub notes by
pjscruggs in `hub-events/` were read. The post's statement is checked as written.

## Verdicts

| item | verdict |
|---|---|
| (B1) the projection step | **correct** (proved; the two facts it uses are exact) |
| (B2) the weighted pairing, the greedy downset, H_t(T) ≤ 2^(t−j)·\|T\|^(log₂ 3) | **correct** (proved; exact on small cases, including the whole chain on 60 polynomials) |
| (B3) the arithmetic, log₂\|T\| ≥ (5/log₂ 3 − o(1))·n | **correct**; the convergence is slow (3.09n at n = 2¹⁰, 3.13n at n = 2⁸⁰) |
| the degree consequence, some coset of degree ≥ (5/log₂ 3 − 1 − o(1))·n | **correct** (proved) |
| (B4) pushing the bound across directions | **no improvement found** (mine). Two relations between directions are recorded; within this method the constant is optimal in t and j and does not depend on the dimension of U |

## 1. (B1) Projection

- Choose R − h unit vectors whose images are a basis of the quotient. A quotient point of
  weight ≤ t in that basis is the image of a tape of weight ≤ t, where f = 1, so its coset is
  not identically zero.
- A nonzero function of degree d on an h-dimensional coset has weight ≥ 2^(h−d). So a nonzero
  coset outside T has ≥ 2^(h−j+1) ones, and there are at most 2^(k−h+j−1) = 2^(n+j−1) of them. ✓ (Script
  P5: least weights 16, 8, 4, 2, 1 for degrees 0..4 on 4 bits, all functions.)
- The weight ≤ t points are independent for degree ≤ t (triangular), and removing a point
  lowers the rank by at most 1. So H_t(T) ≥ Σ_(i≤t) C(R−h, i) − 2^(n+j−1). ✓ (Script P5.)
- The binomial sum is ≥ ((R−h)/t)^t = 2^(3n + n·log log n/log n − o(…)), and 2^(n+j−1) = 2^(3n − n/√log n − 1), so the difference is
  2^((3−o(1))n). ✓

## 2. (B2) The pairing

- Write f = Σ_B f_B(y)·z^B. A linear change of coordinates keeps the degree, so deg f_B ≤ R − h − |B|.
  (Script P4: checked for random directions.)
- g = Σ_(|B|≥j) u^(e_B)·f_B over F₂(u), distinct exponents: g(y) ≠ 0 exactly when some f_B(y) ≠ 0 with |B| ≥ j,
  that is, when d_y ≥ j. So supp g = T and deg g ≤ R − h − j. ✓ (P4: T equals the union of the supports.)
- For deg p ≤ t and deg q ≤ j − t − 1 the product p·q·g has degree ≤ R − h − 1, fewer than the number of
  variables, so it sums to 0 over the cube. Hence the two evaluation spaces on T are
  orthogonal for the form Σ_(y∈T) g(y)·p(y)·q(y), which is nondegenerate, and
  H_t(T) + H_(j−t−1)(T) ≤ |T|. Ranks of 0/1 matrices do not change under extension of scalars. ✓
  (Script P3: 2,033 cases over F₂, equality in 401.)
- **Greedy basis.** Order monomials by degree, then by mask. If m depends on earlier
  monomials on T, so does m·m′ for disjoint m′: products with overlap have lower degree,
  and disjoint products keep the order. So the basis D is a downset, |D| = |T|, and
  H_s(T) = #{S ∈ D : |S| ≤ s}. ✓ (Script P2: 120 point sets, every s.)
- So H_t(T) ≤ #{S ∈ D : |S| ≥ j − t} ≤ 2^(t−j)·Σ_(S∈D) 2^(|S|) ≤ 2^(t−j)·|T|^p with p = log₂ 3. The last step: split on a
  coordinate into sections of sizes a ≥ b (the upper section is contained in the
  lower one), and a^p + 2b^p ≤ (a+b)^p because the difference is concave in b and vanishes at
  b = 0 and b = a. ✓ (Script P1: the inequality for a < 400; 300 downsets, equality for cubes.)
- Script P4, the chain as a whole: 60 polynomials of degree ≤ 5 on 9 bits, random
  4-dimensional directions, all thresholds j and all t < j: 556 cases, all satisfy
  H_t(T) ≤ #{S ∈ D : |S| ≥ j − t} ≤ 2^(t−j)·|T|^p.

## 3. (B3) Arithmetic

2^((3−o(1))n) ≤ 2^(t−j)·|T|^p gives log₂|T| ≥ (3n + j − t − o(n))/p = (5 − o(1))·n/log₂ 3 = (3.1546 − o(1))·n. ✓
Then 2^k ≥ |T|·2^(h − max d) gives max d ≥ log₂|T| − n ≥ (2.1546 − o(1))·n. ✓
Script P6 with the stated t and j: the bound is 3.093n, 3.118n, 3.123n, 3.126n at
n = 2¹⁰, 2²⁰, 2⁴⁰, 2⁸⁰: the o(1) terms are of order 1/√log n and log log n/log n.

## 4. (B4) Across directions (mine)

- **Nested directions.** If U ⊂ U′ with one more dimension, the degree on a coset of U′ is at
  least the degree on each of its two halves. So T_U (threshold j) maps into T_U′ (same
  threshold) with fibres of size ≤ 2: |T_U′| ≥ |T_U|/2. Correct but it only transports the
  bound.
- **Other dimensions.** Run the same argument for a direction of dimension h + s. The
  count of cosets outside T allows the threshold j + s; but deg g is still bounded
  through deg f ≤ R − h, so the second space has degree j − t − 1 as before. The conclusion
  is the same number, log₂|T| ≥ (5/log₂ 3 − o(1))·n, now for the threshold j + s (and j − |s| for
  smaller directions). I first thought larger directions gave a contradiction; that
  was my error in the degree of g. So the constant does not depend on the dimension.
- **Parameters.** With radius t′ = τ·n/log n ≤ t and the best j for it, the method gives
  (6τ − 1)·n/log₂ 3, maximal at τ = 1. So t and j as chosen are optimal for this argument.
- **Verdict.** I found no way to combine different directions that beats 5/log₂ 3. What
  would be needed is a second inequality tying the weights (not just the degrees) of
  the cosets in T_U for different U; the pairing sees only the support T.
- The hub note on nonlinear images (event 860502, read) is a different restriction:
  it bounds the degree-t rank of an image by 2^(S + n + o(n)) and is stated sharp for S below
  2n. It does not use directions, and I see no direct link.

## Script

`coset.py`: P1 inequalities; P2 greedy basis; P3 pairing; P4 whole chain; P5 projection
facts; P6 arithmetic.
