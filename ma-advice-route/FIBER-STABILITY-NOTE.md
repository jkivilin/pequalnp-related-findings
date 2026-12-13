# The direct section proof and fiber stability via linear hashing (working note)

Written 2026-12-13 02:06. Nothing was posted. **proved** = re-derived here on paper (not
machine-checked); **exact** = `fiber.py` (self-contained, `python3 -I` under
fate, passed on the first run); "mine" marks my own remarks. Builds on
projects 232 and 233. Unconditional; no ETH/SETH premise.

## Verdict

**Both posts are correct.** Part A closes the item left unchecked in project
232: the section mean holds over every field with no tensor limit. In part B
the isolation argument and every constant check out; the constants are safe
but loose, and the argument itself supports 27 in place of 64 and about 8–9.4
in place of 12.

| item | verdict |
|---|---|
| (1) fiber inequality Σ_(K_y>0) t^|y|·K_y^(log₂(1+t)) ≤ N·Q^H, every field | **correct** (proved; 12,170 exact cases) |
| downset total degree ≤ m·log₂(m)/2 | **correct** (proved; all 7581 downsets on 5 coordinates) |
| identification of mean grades with greedy-basis degrees, rows included | **correct** |
| (2) section mean K_0·2^(−2E[|z| | y=0]) ≤ 2^(−H)·N | **correct** (proved; exact) |
| (3) coin classifier at degree 1.84n | **correct**; integer inequality true; 1.84n is essentially the limit of this parameter set (1.8401n) |
| (5) split inequality, δ ≥ 0, superadditivity under linear hashing | **correct** (proved; exact) |
| (5) η ≤ 64·δ/(log₂3 − 4/3) | **correct**; the same argument gives 27 |
| (6) isolation: v exists, d ≤ 4η on K, K a subspace, |K| ≤ m/(1−4η), |W △ (v+K)| ≤ 12ηm | **correct**; the argument gives (4 + 4/(1−4η))·η·m < 9.4·ηm |
| (7) δ(W) ≤ ln(1+ε)/ln(1/Q), linear stability | **correct** |

## A. 20352135

**Fiber inequality.** Eliminating z by ℓ doublings gives graded constant
matrices X_y with rank X_y = K_y, and the weighted iteration of 20352046 started from these
gives Σ_y t^|y|·C_Q(X_y) ≤ N·Q^H (the step C_Q(D) ≥ C_Q(A) + t·C_Q(B) holds for any graded start). ✓
- C_Q(X_y) = Σ Q^(a+b)·Δ_ab with Σ Δ = K_y, so by Jensen C_Q(X_y) ≥ K_y·Q^(mean column grade + mean row grade). ✓
- Column marginal: Σ_a Δ_ab is the increment of the rank on all rows and columns
  of grade ≤ b, which by the flag identification is the rank of the vectors (z^S·M(y,z)·e_j)_z, |S| ≤ b.
  So the mean column grade is the mean degree of a degree-ordered greedy
  basis. Rows: with all columns kept the input change is invertible, and
  the output change has rows (1,1), (0,1) per bit, i.e. entry z^T: the same statement
  for (z^T·e_iᵀ·M(y,z))_z. ✓
- Downset per index: if (S, j) depends on earlier elements, multiply the
  dependence by z_i. An earlier (S′, j′) becomes (S′ ∪ i, j′): lower degree if |S′| < |S| or i ∈ S′; otherwise
  the same degree with the mask order preserved (adding a common new bit
  keeps the order of masks) or the same mask with a smaller index. So the
  rejected masks are up-closed. ✓
- Total degree of a downset = number of cube edges inside it; splitting on
  a coordinate into sections a ≥ b: e ≤ e(D₀) + e(D₁) + b, and (a+b)·h(b/(a+b)) ≥ 2b because h(x) ≥ 2x on [0, 1/2]. ✓
- Σ_j m_j·log₂ m_j ≤ K_y·log₂ K_y over the indices, so each mean is ≤ log₂(K_y)/2 and C_Q(X_y) ≥ K_y·Q^(log₂ K_y) = K_y^(log₂(1+t)). ✓
- Script A1: all 7581 downsets on 5 coordinates; equality exactly at the 32
  subcubes. A2: 500 random polynomials (scalar over GF(2), GF(3); 2 × 2 over
  GF(2); products) on ≤ 7 bits, every split into (y, z), t ∈ {0, 0.2, 0.5, 0.8, 1}: 12,170 cases, all hold,
  equality in 5791.

**Section mean.** Monomials of degree ≤ j interpolate on points of weight ≤ j, so
the degree-≤ j span already has rank ≥ Σ_(|z|≤j) rank M(y,z); hence mean degree ≤ rank-weighted mean of |z|,
for rows and columns. At t = 0: K_0·2^(−2E[|z| | y=0]) ≤ C_(1/2)(X_0) ≤ 2^(−H)·N. ✓ (Exact in every A2 case.) This is
the statement project 232 left open as item (5); no tensoring is needed.

**Coin classifier** (parameters of 20350660: R = ⌊3.01n⌋, layer ⌊0.521n⌋, |W| ≤ 2^(R−n)). With degree 1.84n the
height is 1.17n − O(1), and the layer count is ≤ |W|·t^(−w)·Q^H. The optimum is t = w/(H − w) = 521/649, Q = 585/649.
- 1170^11700 < 2^11599·521^5210·649^6490: **true** (exact integers; margin 2^0.216 per 10000 units).
- Error exponent 1.999878n < 1.9999n (it was 1.972818n at 1.71n). Layer exponent 2.0008196n ≥ 2b/n = 1.99994, and
  the bad fraction is 2^(1 + 1.999878n − 1.99994n) → 0. ✓
- The exponent crosses 1.9999 at degree 1.8401n: 1.84n is the limit for these
  weights and index lengths, not a round number with room to spare.

## B. 20352148

**L is affine-invariant (mine, needed for the split).** L(W) = Σ_j j·(ρ_j − ρ_(j−1)) with ρ_j the rank of
all polynomials of degree ≤ j on W, and any basis of polynomial functions
has total degree ≥ L. So the basis "A-basis, plus (bit)·B-basis" need not
consist of monomials, and the bit may be any affine form.

**Split and superadditivity.** Independence by restricting to A, then to B;
a + b = m functions; L(W) ≤ L(A) + L(B) + b with b the smaller part. m·δ(W) − a·δ(A) − b·δ(B) ≥ m·h(b/m) − 2b ≥ 0. ✓ Singletons have
δ = 0, so δ ≥ 0. A linear hash to k bits is k successive affine splits, so
m·δ(W) ≥ Σ_fibres |F|·δ(F) for every hash. ✓
- Script B1: δ ≥ 0 on 400 random sets (n ≤ 8); the split inequality on 1430
  random affine bits (slack down to 0); δ = 0 on affine flats of every
  dimension.

**Hashing.**
- A bad ordered triple has distinct points (x = y gives z ∈ W); three distinct
  binary points are affinely independent, so x+y, x+z are independent and
  the collision probability is 2^(−2k). ✓
- Another w ∈ W is not x+y+z (which is outside W), so w+x ∉ span(x+y, x+z) and its image is
  uniform and independent of the collision: 2^(−k). ✓ Union bound ≤ m·2^(−k) ≤ 1/2. ✓
- Expected mass on such fibres ≥ η·m³·(2^(−2k)/2)·(1/6)·(3/m) = η·m²·2^(−2k)/4 > η/64. ✓ δ(three points) = log₂3 − 4/3 (degrees 0, 1, 1). ✓
- **Exact** (script B3): the average over all linear maps (n = 4, 5; k = 3, 4; 6
  sets) is above η·m²·2^(−2k)/4 in every case, by a factor of about 1.7–2.
- **Constant (mine).** Keeping the factor 1 − m·2^(−k) and choosing k with m·2^(−k) ∈ (1/3, 2/3] gives
  mass ≥ η·x²(1−x)/2 ≥ η/27: η ≤ 27·δ/(log₂3 − 4/3) ≈ 107·δ.
- Script B2 (582 random sets, near-flats, unions and hill-climbing runs,
  n ≤ 7): the largest η/δ found is 0.95; the three-point set has 0.88. So the
  true constant may be near 1, against the proved 254 (or 107).

**Isolation.**
- d is subadditive (W \ (W+u+u′) ⊆ (W \ (W+u)) ∪ ((W+u) \ (W+u+u′))). E_(v,w∈W) d(v+w) = Pr[x+v+w ∉ W] = η, so some v has
  E_w d(v+w) ≤ η. ✓
- If d(u) ≤ 1/2: W ∩ (W+u) has ≥ m/2 points and is invariant under w ↦ w+u, so both averages are
  ≤ 2η and d(u) ≤ 4η. ✓
- η < 1/16 gives 8η < 1/2, so K = {d ≤ 1/2} is closed under addition. ✓ Σ_u |W ∩ (W+u)| = m² gives |K| ≤ m/(1−4η). ✓
  Markov: at most 2ηm points w of W have d(v+w) > 1/2. ✓
- |W △ (v+K)| ≤ 2ηm + |K| − (1−2η)m ≤ (4 + 4/(1−4η))·η·m, which is < 9.34·ηm for η < 1/16 and → 8ηm. The post's 12 is
  valid.
- Script B4 (60 near-flats in GF(2)^8, 45 with η < 1/16): every claim holds
  exactly; the observed symmetric difference is about 1.0·ηm.

**Final step.** For a scalar fibre the row and column vectors are monomial
evaluations scaled by the nonzero values, so both mean grades are L/m; C_Q(X) ≥ m·Q^(log₂ m)·Q^(−δ(W)), hence
δ ≤ ln(1+ε)/ln(1/Q). ✓ Altogether, for ε small enough that η < 1/16: |W △ flat| ≤ 12·(64/(log₂3 − 4/3))·ln(1+ε)/ln(1/Q)·m, linear in ε at fixed Q.
With the sharper constants: about 9.4·107·ε/ln(1/Q)·m. L here is over GF(2), as the post
says ("scalar binary case").

## Script

`fiber.py`: A1–A3, B1–B4. The small-set tests are far from the regime
where the constants matter; they confirm the inequalities and the
bookkeeping, not the sharpness.
