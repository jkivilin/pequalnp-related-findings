# Degree d versus d + 1 for inspecting a circuit description (working note)

Written 2026-12-12 21:21. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here over small fields; **numeric** =
singular values in floating point compared with exact counts (`deg.py`, under fate);
**light** = read through, found consistent; "mine" marks my own remarks. Unconditional.

## Verdicts

| item | verdict |
|---|---|
| (1) the slice, coordinate degree ≤ d + 1, the parity search | **correct** (proved; search exact on all 65,534 odd error sets up to 16 addresses); gate count **light** |
| (2) **the mixed difference**: A_j, K ≠ 0, degree < 2^(2d+1) | **correct** (recomputed; formal check d = 2..6; exact over GF(2⁸), d = 2..5, with random twists) |
| (2) the Cauchy–Schwarz chain with mixed direction sources | **correct** (proved; numeric at d = 2, 3 over GF(2¹⁰)) |
| (3) **the transcript step** | **correct** (proved) |
| (3) **sub-rectangles from single-side replies** | **correct**: the full-split estimate applies as it is; see section 3 |
| (4) the parameters | **correct**, with one small remark on H |

## 1. Slice and upper bound

- z^(2^(d+1) − 1) is the product of z^(2^c), c = 0..d, each linear over GF(2) in the bits of z, so every
  coordinate, and every f_z(x), has degree ≤ d + 1 in the description bits. ✓
- The violated check gives q + 1 addresses on which the errors of every slice member
  have odd parity (the f_z values XOR to 0, the T values to 1). The error parity on
  any subset is a polynomial of degree ≤ d + 1 in z. Halving keeps an odd part; after
  ⌈log₂(q + 1)⌉ probes one address is left, and one table query exposes it. ✓ (Script D5.)
- Gates (light): the column circuit at q = s^(1/4), padded to R = s^(3/4) rows, and d field
  multiplications at O(R·polylog R) each: o(s).

## 2. Twisted characters

- **Mixed difference.** The d-th difference of the product of d + 1 additive factors is the
  sum over assignments of z, h_1, …, h_d to the factors in which every direction occurs.
  Either one factor (index j) keeps z and the directions fill the others
  bijectively, or z is absent and the term is constant in z. So the z-dependent part
  under the trace is Σ_j A_j·z^(2^j) with A_j = α·Σ_π Π_i h_i^(2^π(i)), π a bijection onto {0..d} \ {j}, as in the post. ✓
- **Twist.** The d-th difference of a polynomial of degree ≤ d is constant in the
  basepoint. ✓
- **K.** Tr(A_j·z^(2^j)) = Tr(A_j^(2^(d−j))·z^(2^d)), so the z-average is 0 unless K = Σ_j A_j^(2^(d−j)) = 0. In the j-th group the
  exponents of the h_i are 2^(π(i)+d−j): logs [d − j, 2d − j] without d. These sets differ for
  different j, and different π give different monomials, so the (d + 1)·d! monomials are
  distinct with coefficients α^(2^(d−j)) ≠ 0. Total degree < 2^(2d+1); each individual exponent is ≤ 2^(2d), far
  below 2^R, so K is also nonzero as a function. ✓ (Script D1, d = 2..6.)
- **Exact (D2).** GF(2⁸), d = 2..5, 60 random (α, twist of degree ≤ d, directions) each, a
  third with a repeated direction: the mean sign of the d-th difference is exactly
  0 whenever K ≠ 0 and ±1 whenever K = 0. (At d = 5 the exponents exceed the field size, so
  K = 0 is frequent there; the dichotomy is still exact.)
- **Chain.** M = Σσ⁴ = E_(u,v)[m(u, v)] with m(u, v) the z-mean of the sign of the second difference, u, v
  uniform on the two split subspaces. M ≥ 0, and by Jensen M² ≤ E_(u,v)[m²] = E_(u,v,h)[z-mean of the third
  difference] with h uniform on the whole field; this step never uses the
  distribution of (u, v). Repeating d − 2 times gives M^(2^(d−2)) ≤ the mean sign of the d-th
  difference with the first two directions in the subspaces and the rest in the
  field. ✓ The mixed sources are harmless.
- **Root bound.** The mean is at most Pr[K = 0] ≤ 2^(2d+1)/2^(R/3) on the product set (two subspaces of
  size ≥ 2^(R/3), then copies of the field). So M ≤ 2^((2d+1−R/3)/2^(d−2)) = 2^(−H/3 + o(1)). ✓
- **Numeric (D3).** GF(2¹⁰), random affine splits and twists: at d = 2, M equals the
  exact count (0.075..0.079); at d = 3, M² ≈ 0.004 ≤ 0.065 ≤ Pr[K = 0] ≈ 0.071. The root bound
  itself is above 1 at this size, so only the chain and the inequality mean ≤ Pr[K = 0] are exercised.

## 3. The transcript step

- With T fed as table replies, a leaf is a fixed sequence of probe answers. It fixes
  the list of ℓ ≤ q addresses, the polynomial probes p_1.. with required bits, and the
  single-side questions with required answers.
- **Sub-rectangles (the point to look at hard).** The single-side answers on a path cut
  out a set X′ × Y′ in the cell's split; these are arbitrary subsets, not subspaces. This
  is harmless because the fourth-moment estimate is never applied to the
  sub-rectangle. It is a property of the sign matrix G of the twisted character on the
  **whole** split. The object that changes is the cell: S′ = S ∩ (X′ × Y′), taken as a matrix on the whole
  split with zeros outside. Zeroing rows and columns does not raise the rank, and
  the mass does not grow. The correlation bound needs only that: with Π the
  projection onto the column space of S′ (dimension ≤ L),
  |⟨S′, G⟩| = |⟨S′, ΠG⟩| ≤ ‖S′‖·(Σ_(i≤L) σ_i²)^(1/2) ≤ √μ·(L·M)^(1/4). ✓ (Script D4: 300 random low-rank cells cut to random sub-rectangles.)
  What would not work is restricting G itself to a sub-rectangle and asking for its
  fourth moment there; the proof does not do that.
- **Polynomial probes.** The indicator of the required answers is Π(1 ± (−1)^(p_i))/2: a combination of
  signs (−1)^(P), P a sum of some p_i (degree ≤ d), with absolute coefficients summing to 1. Each
  is absorbed into the character as a twist. ✓
- **Count.** On S ∩ leaf no member agrees with T on the list, so the mean of Π(1 + χ_i) vanishes there: the mass of
  S ∩ leaf is at most (2^ℓ − 1)·√μ·(L·M)^(1/4), every nonempty XOR having α ≠ 0. There are at most 2^b leaves (all
  probe kinds share the budget b) and the leaves partition the cell:
  μ ≤ 2^(b+q)·√μ·(L·M)^(1/4), so μ ≤ 2^(2b+2q)·√(L·M) ≤ 2^(2b + 2q + H/8 − H/6 + o(1)) = 2^(2b + 2q − H/24 + o(1)). ✓
- (mine) Using Σ_leaf √μ_leaf ≤ √(2^b·μ) would improve 2b to b; not needed.

## 4. Parameters

- 2b + 2q − H/24 ≤ −0.0217·H + 2·s^(1/4), negative since H = Θ(√s). ✓ (Script D5.)
- Remark (mine): H = R/2^(d−2) is 4√s only when log₂ s is divisible by 4; in general it lies between
  4√s and 8√s. No effect on the statement.
- Cubic case: d = 2, H = R, no Cauchy–Schwarz step; b = qk ≤ R/96 gives 2b ≤ R/48 < R/24. ✓

## Script

`deg.py`: D1 the monomials of K; D2 the trace dichotomy with twists; D3 the chain in
random splits; D4 sub-rectangles; D5 the parity search and the exponent.
