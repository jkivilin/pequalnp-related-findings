# Quadratic payloads with arbitrary h (working note)

Written 2026-12-12 17:18. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = computed here by enumeration (`quad.py`, under
fate); "mine" marks my own remarks. The statement is unconditional; no hypothesis is used.
It relies on the lemma of 20343309, which I checked in project 174.

## Verdicts

| item | verdict |
|---|---|
| (a) collision bound | **correct** (proved; exact on 200 quadratic maps) |
| (b) first triangular argument: E 2^(−rank) ≤ (3/4)^w | **correct** (proved; exact on 400 abstract instances, the bound is attained) |
| (c) second triangular argument: the pick algorithm | **correct** (proved; exact on 600 spaces of matrices, every compression checked against all matrices of the space) |
| (d) does the compression step hide a search problem? | **no** (proved). It is a constructive dichotomy decided by linear algebra; no maximum-rank or minimum-rank oracle is needed |
| (e) the finish: ℓ ≤ 192d⁷, k > 100000·d¹⁵ | **correct**; with the post's own choices the dimension to avoid is about 16,400·d¹⁵, so 100000 has room |
| (f) scope | deterministic polynomial time, independent of the tape width; quadratic in the tape, linear in the hidden bits |

## 1. (a) Collision bound

If a word has probability p > 2^(−d) at u, two independent outputs agree with probability
≥ p² > 2^(−2d). With tapes y and y + x: F_u(y + x) − F_u(y) = B_u(x, y) + F_u(x) + F_u(0), affine in y with
linear part B_u(x, ·), so it vanishes with probability ≤ 2^(−rank B_u(x, ·)). Averaging over x gives
the claim. ✓ Script Q1 (exact rationals): p² ≤ collision probability ≤ E_x 2^(−rank) on 200 maps.

## 2. (b) The first triangular argument

- Write x = x₀ + Σ c_i·x_i with x₀ uniform and c_i uniform bits; x is uniform. Let
  N[a, b] = λ_a·B_u(x, y_b). Its rank is at most rank B_u(x, ·).
- By the triangular zeros the term c_i·λ_a·B_u(x_i, y_b) vanishes unless i ≥ max(a, b). So c_i changes
  only the leading block [1..i]², and its (i, i) entry by f_i(u).
- Trailing blocks T_j = N[j..t, j..t]: T_j depends only on c_j, …, c_t ("earlier bits have no
  effect"); within T_j the bit c_j touches only the entry (j, j) ("toggles only the new
  diagonal"), because every other entry of T_j has max(a, b) > j.
- Given c_(j+1), …, c_t: rank T_j ≥ rank T_(j+1) for both values; and if f_j(u) = 1, bordering a maximal
  nonsingular minor of T_(j+1) by row and column j gives a determinant that is c_j plus a
  constant, nonzero for one value. So E over c_j of 2^(−rank T_j) ≤ (1/2 + 1/4)·2^(−rank T_(j+1)) at an
  active step and ≤ 2^(−rank T_(j+1)) otherwise. Induction and averaging over x₀ give (3/4)^w. ✓
- Script Q2: 400 random instances with t ≤ 9 in the abstract form N(c) = N₀ + Σ c_i·E_i, all c
  enumerated, exact rationals: the bound holds, with equality in some cases.
- Consequence: a relevant u has (3/4)^w > 2^(−2d), so w < 4.82·d ≤ 8d. ✓
- With more than 8d² triples the Vandermonde step of 20343309 (one form per index,
  sparsity 8d, at most 8d·dim U ≤ 8d² equations) gives an index i with γ_i ≠ 0 and
  f_i(u) = 0 for all relevant u; f_i itself is the binary form. ✓

## 3. (c) The second triangular argument

- **New triple from a high-rank matrix.** With y ∈ Y and B_u(·, y) of rank > R = dt modulo W: the
  span of all B_u′(x_i, y) has dimension ≤ dt, so some x has B_u(x, y) outside it and outside
  W; a functional λ killing W and that span with λ·B_u(x, y) = 1 exists. The new zeros hold:
  λ kills B(x_i, y_b) ∈ W and B(x_i, y); old λ_a kill B(x_i, y) because y ∈ Y; no condition involves
  the new x at an old index. f_new(u) = 1, so the form is nonzero. ✓
- **The pick algorithm.** X is the common kernel of the picked matrices, Z the sum of their
  images. Each picked matrix has rank ≤ R, so each pick costs ≤ R in codimension and in
  dimension.
  - Stuck after at most 2R picks: every basis matrix, hence every matrix, maps X into Z,
    with codim X ≤ 2R² and dim Z ≤ 2R².
  - 2R + 1 picks: with x_p ∈ X and μ_p killing Z at the time of pick p, and μ_p·A_p·x_p = 1:
    μ_p·A_s·x_q = 0 unless s ≥ max(p, q). This is the triangular pattern with every diagonal
    active. Choosing the coefficients from the last pick backwards, each choice can
    raise the rank of the trailing block by one, so some combination has rank 2R + 1 > R.
  - Deterministic; at most 2R + 1 rounds of linear algebra. ✓
- Script Q3: 600 spaces (5 to 10 rows and columns, R = 1, 2, dimension ≤ 5; generic, planted
  jointly compressible, and "each member low rank but unrelated"). Outcomes: 389 direct
  high-rank returns, 42 high-rank combinations after 2R + 1 picks, 169 compressions. Every
  returned matrix has rank > R; every compression holds for all 2^dim matrices of the
  space and is within 2R².

## 4. (d) Is a search problem hidden?

No. The step never looks for a matrix of *low* rank (that would be MinRank) nor for one of
*maximum* rank. It asks for either some matrix of rank above R or a joint compression
valid for the whole space, and the greedy procedure always ends in one of the two.
"Stuck" is a linear condition on the basis matrices, so it is decided exactly. The two
outcomes are not exclusive (a space may be compressible and also contain a matrix of
rank > R), and the procedure may return either; both are fine for the argument, because
a high-rank matrix yields a new triple and the number of triples is capped at 8d² before
the Vandermonde step restricts U. The only place where hardness of MinRank type could
have entered is "find the parameters u that are relevant"; the argument avoids that by
only ever shrinking a subspace U that contains them.

## 5. (e) The finish

- Counts (script Q5): t ≤ 8d², R = dt; codim L ≤ dt² + d·2R² = 64d⁵ + 128d⁷ ≤ 192d⁷, and the same for
  dim V. ✓
- B_u(L, L) ⊆ V for basis parameters, hence for all u ∈ U by linearity. A quadratic map whose
  polar form on L lies in V is affine modulo V on every coset of L (script Q4, 200 cases,
  all cosets). Its linear part is Λ_u(·) + B_u(c, ·): linear in u ⊗ (1, c), parameter dimension
  d(1 + ℓ). The offset F_u(c) uses at most d(1 + ℓ + ℓ²) monomials. ✓
- Space to avoid: h·d(1 + ℓ) from the lemma with D = h, plus the offsets, plus V. With
  ℓ = 128d⁷ + 64d⁵ this is about 16,400·d¹⁵ (Q5: 20,739·d¹⁵ at d = 2, 16,386·d¹⁵ at d = 100). So
  k > 100000·d¹⁵ suffices; the exponent 15 comes from ℓ² in the offsets.
- For u ∈ U and any coset: a linear part of rank ≤ h puts the whole image modulo V inside
  the avoided space, so the word is impossible; a linear part of rank ≥ d gives it
  probability ≤ 2^(−d). Averaging over cosets: ≤ 2^(−d) for every u ∈ U. Parameters outside U were
  removed because no word has probability above 2^(−d) there. Union over the 2^h hidden
  assignments: ≤ 1/2. ✓ No union over cosets is needed, as the post says.

## 6. (f) Scope and comparison (mine)

- Polynomial in k, d and the tape width; the bound on k does not involve the tape width.
- My left-kernel regime of note 174 needs k·N_e > h·N_(e+2) for quadratic entries, i.e. k above
  about h·w²/2 at e = 0 for tape width w. This post replaces w² by a polynomial in d, which
  is the right dependence; the price is the exponent 15.
- The method is specific to degree 2: it uses the polar form to make differences affine.
  For degree 3 the same idea would need trilinear forms and I do not see the analogue of
  the triangular test immediately.
- As in 174, none of this touches samplers without a displayed low-degree, low-dimensional
  cut.

## Script

`quad.py`: Q1 collision bound; Q2 first triangular argument; Q3 pick algorithm; Q4 affine
modulo V; Q5 counts.
