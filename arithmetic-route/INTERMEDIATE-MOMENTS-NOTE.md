# Intermediate moments reduce the logarithmic loss (working note)

Written 2026-12-12 14:50. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **paper** = statement read in the fetched paper;
**numerical** = floating point (`moments156.py`, `slice1.py`, under fate); "mine" marks my
own remarks; "from memory" marks facts not looked up; **unsure** = not settled. No hardness
hypothesis is used. Fetched: `paper-1902.02406/` (Eskenazis–Ivanisvili, Theorem 32 and the
proof of their Theorem 8 read).

## Verdicts

| item | verdict |
|---|---|
| the claim: for 2 < p < 4, m ≥ A_p·h^(1+β), d ≤ b_p·m/h^β: Σ (1 + fanout)·E_X(\|e\|² + \|e\|^p) ≥ c_p | **correct as far as I can check** (each step re-derived; the two analytic inputs are standard and were checked numerically, not re-proved in full) |
| parameters: p = 8/3 gives θ = π/3, β = 1/3 | correct |
| the pair-form inequality and the sector | correct (numerical: the bound (2 − t)/(2√(t−1)) is attained to 5 digits and never exceeded) |
| Theorem 32 and the exponent 1 + β | correct (paper): \|P′(w)\| ≤ K·D^(θ_ext/π)·sup\|P\|, with exterior angle 2π − 2θ; the same use is made in the paper's proof of its Theorem 8 |
| BAB row sums 2/3 and the factor 8 | correct (exact count) |
| U/V split and 1/192 | correct |
| ‖Q‖₄² ≤ 6^h·‖Q‖₂² on trits | correct (the one-coordinate inequality holds with room; for real G the sup bound is √2, not √3) |
| Hölder interpolation, exponents (4−p)/2 and (p−2)/2 | correct |
| (c) the L² + L¹ slice comparison at D ≤ c·ℓ | **unsure**. For arbitrary functions of degree D it is false outright when D ≥ ℓ/2 (proved: a difference of two characters vanishes on the slice) and my small-case search gives constants growing along D = (ℓ−1)/2 (5.0, 6.6, 10.0 for ℓ = 3, 5, 7). For c < 1/2 I have neither a bound nor a counterexample; section 3 says what the obstacle is |

## 1. The steps

- **Parameters** (script N1). cot θ = (2 − r)/(2√(r−1)) is the same as cos θ = 2/r − 1. β = 0.72, 0.41,
  1/3, 0.22, 0.09 for p = 2.1, 2.5, 8/3, 3, 3.5. As p → 2 the range tends to d ≤ m/h (post
  20339866); as p → 4 to linear degree (post 20339618).
- **Pair form** (script N2; 200,000 complex pairs for each of five t). Re ≥ 0 always; the
  largest |Im|/Re found equals the claimed constant to five digits. This is the classical
  estimate behind analyticity of symmetric Markov semigroups on L^t (from memory).
- **Sector contraction** (proved from the pair form; script N3). ⟨ΔR, J_t(R)⟩ is a sum over
  coordinates of averages of pair forms, because each resampling is symmetric; so it lies
  in the sector of half-angle π/2 − θ, and the t-th power norm decreases along every ray
  with |arg w| ≤ θ. The equation index only adds a counting measure. Numerical on Z_3^3:
  no increase inside the sector in 4,000 trials for each p; outside it increases by
  factors up to 2.2 were found, so the angle matters. The contraction passes to the
  infimal sum by applying it to each part of a decomposition. ✓
- **Bernstein step** (paper + proved). Δ has eigenvalue j on characters of support j, so
  z ↦ ⟨z^Δ R, φ⟩ is a polynomial of degree ≤ D, bounded by ‖R‖_* on the image of the sector,
  whose boundary has exterior angle 2π − 2θ at 1. Theorem 32 gives the derivative at 1,
  which is ⟨ΔR, φ⟩. The dual of the infimal sum is the intersection with the maximum of the
  two dual norms. Only R needs low degree. ✓ Numerical (script N6, Z_3^5): the largest
  ‖ΔR‖_r/‖R‖_r found is about D, below D^(1+β); too small a case to see the exponent.
- **Slice step** (proved; script N4). From a point outside the source slice a resampling
  stays outside with probability 2/3; BAB is symmetric with row sums 2/3, so its norm is
  ≤ 2/3 on every L^q and on the infimal sum. With BR = BAB·R + BAS·R + BΔR/ℓ and ℓ ≥ 6K·D^(1+β):
  ‖BR‖_* ≤ 3‖SR‖_* + ‖R‖_*/2, hence ‖R‖_* ≤ 8‖SR‖_*. ✓
- **Residuals** (proved). On the source slice a residual is linear in the errors plus
  products; the linear part has squared L² norm ≤ C·W, the products have r-th power norm
  ≤ C·W because |e₁e₂|^r ≤ (|e₁|^p + |e₂|^p)/2. On each target point some residual is ≥ 1/64
  (rounding); the sign of one such residual per target point is a functional with both
  dual norms ≤ 1 and pairing ≥ (1/3)(1/64). So 1/192 ≤ 8C(√W + W^(1/r)). ✓
- **Restriction** (proved). The deletion probability is at most [e(L_p + 1)b_p]^(h+1) by the
  computation of 20339866 with ℓ ≤ L_p·h^(1+β) + 1 and d ≤ b_p·m/h^β. With wire weight ≤ 3s ≤ 3·2^(h−1)
  and b_p small the weighted truncation loss is ≤ e^(−Mh). ✓
- **Fourth moments** (script N5). E(a + G)⁴ ≤ (a² + 6·E G²)² on 100,000 random cases; random
  functions of degree ≤ 3 on Z_3^5 have ‖Q‖₄²/‖Q‖₂² ≤ 2.2, far below 6^h. The full-product norm
  of a truncation equals its slice norm because 2h < ℓ. ✓
- **Interpolation** (proved). Where |Q − f| > 2|q − f| one has |Q − f| ≤ 2|Q − q|, and
  E|g|^p ≤ (E g²)^((4−p)/2)·(E g⁴)^((p−2)/2). With M large the product is small. ✓
I did not re-prove the pair-form inequality or Szegő's theorem; everything else is checked.

## 2. What it adds to the map

| amplitudes | error measure | degree range |
|---|---|---|
| unbounded | second moments, no weights | d ≤ m/(100·log₂(10¹⁰ s)) |
| unbounded | second and p-th moments, fanout weights | d ≤ b_p·m/(log s)^β, β = 1 − (2/π)·arccos(4/p − 1) |
| unbounded | second and fourth moments, fanout weights | d linear (20339618) |

The constants b_p, A_p, c_p are not explicit: they contain Szegő's constant for the sector.

## 3. (c) The endpoint r = 1 (mine)

- **Why the method stops.** On L¹ the semigroup contracts only for real w ≥ 0; the image
  domain is the segment [0, 1] with exterior angle 2π, and Theorem 32 gives D². Then
  ℓ ≥ 6K·D² free trits are needed, which is the range of 20339866.
- **For arbitrary low-degree R the comparison has a hard limit at D = ℓ/2** (proved). Two
  frequencies that differ by the all-ones vector give characters that agree on a slice up
  to a constant phase, and their supports can both be ≤ D exactly when D ≥ ℓ/2. The
  difference vanishes on the slice and not off it (script: maximum 10⁻¹⁵ on the slice for
  ℓ = 4, 6, 7).
- **Below ℓ/2** (numerical, a lower bound from local search, so noisy). The largest
  ‖R‖₁/‖SR‖₁ found: 5.0 at (ℓ, D) = (3, 1), 6.6 at (5, 2), 10.0 at (7, 3); and 4.5 at (6, 2),
  about 3.3–3.9 at D = 1 for ℓ = 5..7 (3 is perfect balance). So the constant grows near
  D = ℓ/2 and is moderate for small D/ℓ in these sizes. The sizes are too small to decide
  whether it stays bounded for fixed c < 1/2.
- **What is exact.** The L² part is exact for 2D < ℓ (slice norm = full norm, 20339866), and
  for nonnegative R of degree < ℓ the L¹ mass of each slice is exactly one third. The
  difficulty is only the sign pattern of R together with the fact that the two parts U, V
  of an optimal decomposition are not themselves of low degree.
- **A route that gives something** (proved, but not new). By duality the L¹ comparison
  with constant C holds if every sign pattern on the complement can be matched, on all
  frequencies of support ≤ D, by a function on the slice bounded by C. Averages over
  shifts of j coordinates with the extrapolation weights of 20339778 give such a function
  with C < 5 when ℓ ≥ 1 + 3D². This is again the √ℓ range.
- **For circuit residuals specifically** I have no additional leverage: the only special
  facts used so far are the split into a small L² part and a small L¹ part on the source
  slice and a residual ≥ 1/64 at every target point.

## Scripts

`moments156.py`: N1–N6. `slice1.py`: the slice ratio on small cases and the vanishing
example.
