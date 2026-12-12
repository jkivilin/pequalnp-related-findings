# Linear degree with a fixed number of unbounded gates (working note)

Written 2026-12-12 14:52. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** / **numerical** = computed here (`few.py`, under
fate); "mine" marks my own remarks. No hardness hypothesis is used.

## Verdicts

| item | verdict |
|---|---|
| the claim: all but k representatives bounded by B on X, h = ⌈log₂(10¹⁴(1 + k + 16k²))⌉, m ≥ 1 + 12h², d ≤ m/(100h) ⟹ W ≥ 10⁻¹⁴/(B + 1)² | **correct** (proved step by step; arithmetic checked for k up to 10⁹) |
| dedup step, \|J\| ≤ k + 16k², ordinary bounds, constant 40 | correct; the raw constant is 18.75, so 40 has room |
| exact transfer of ordinary squared residuals (4d < m) | correct |
| one target point for both groups | correct |
| (b) scope | linear degree for fixed k; as k grows h ≈ 50.5 + 2·log₂ k, and beyond k ≈ √s/400 post 20339866 gives the larger range. For k = 0 the argument needs neither restriction nor extrapolation and works for all d < m/4 (mine, section 2) |

## 1. The steps

- **Set-aside equations.** Booleanity of the k marked gates, and operations whose two
  children are both marked. Operations with the same ordered children and the same table
  compute the same function, so replacing q_g = b(q_i, q_j) by q_g = q_g* for the member g* of
  least error keeps every implication (if g* satisfies the operation after rounding and g
  equals g* after rounding, g satisfies it) and has squared residual (e_g − e_g*)² ≤ 4·E e_g² in
  mean, by minimality. Classes: k² ordered pairs × 16 tables, so |J| ≤ k + 16k². ✓
- **Ordinary equations** (script F1, 32,000 random points over the 16 tables).
  |q² − q| = |q − f|·|q + f − 1| ≤ (B + 1)|e| for |q| ≤ B. For an operation with an unmarked child i:
  b(q_i, q_j) − b(f_i, f_j) splits into a change in the first argument at f_j (≤ |e_i|) and a
  change in the second at q_i, whose slope is a linear function of q_i with values in
  {−1, 0, 1} at the bits, hence ≤ 1 + 2B. ✓ Summing squares with (1 + fanout) weights gives at
  most 18.75·(B + 1)²·W for B ≥ 1; the replaced equalities cost 4 per unit; 40 covers all.
- **Exact transfer.** A squared ordinary residual has degree ≤ 4d < m in adjacency entries, so
  no frequency of full support, and its mean is the same on every twist slice. ✓ No
  extrapolation is needed for these equations, whatever their number.
- **J.** Restriction and truncation as in 20339866, for the |J| representatives only: the
  expected squared change is ≤ 3·2^(−(h+1))·Σ_J ‖q_g‖² ≤ 6·2^(−(h+1))·(|J| + W) = L. ✓
- **One target point.** With a uniform relabelling, a uniform restriction and a uniform
  point of the restricted unit slice, the target is uniform on Y; so the three terms have
  expectations ≤ 40(B + 1)²W, ≤ L and ≤ 5(2W + 2L). ✓ If W < 10⁻¹⁴/(B + 1)² the total is below
  6.5·10⁻¹³ for every k (script F2), far under 10⁻⁹.
- **Rounding** (script F3). Each term < 10⁻⁹: ordinary residuals and changes < 3.2·10⁻⁵ < δ;
  set-aside residuals ≤ 3√(5T) + 2T = 2.1·10⁻⁴ < δ. A gate of J has two representatives, q and Q,
  within δ of each other, and one of them is within 2δ of a bit by its Booleanity check, so
  both are within 3δ. An operation then fails by at most 3δ + δ + 3δ + 3δ(1 + 6δ) = 10δ + 18δ² =
  0.0098 < 1. ✓
**Correct.**

## 2. Scope (mine)

- **k = 0** (proved). Then J is empty and nothing is restricted: E_Y Σ (ordinary residual)² ≤
  40(B + 1)²W by exact transfer alone, so if W < δ²/(40(B + 1)²) some Y point has all residuals
  below δ and rounding gives the contradiction. Hence for all d < m/4, with no condition on
  h: **W ≥ 2.3·10⁻⁸/(B + 1)²**. This is a cleaner form of my bounded-amplitude proposition of
  151: it works in the twist variables, so it does not need the from-memory step about
  equal pattern counts, and its degree range does not shrink with B; the price is the
  factor (B + 1)² in the bound instead of in the degree.
- **Growing k.** h = 47, 51, 58, 71, 91 for k = 0, 1, 10, 10³, 10⁶. Compared with 20339866
  (h = ⌈log₂(10¹⁰ s)⌉, no amplitude assumption): this post has the smaller h up to k ≈ 3·10³
  for s = 10¹², k ≈ 2·10⁹ for s = 10²⁴, i.e. about √s/400 (script F4). Above that 20339866
  is better and assumption-free.
- **With 156.** Not a natural merge: 156 changes the error measure (a p-th moment), this
  post changes the hypothesis (few unbounded gates). Both shrink the set of equations
  that need the free-trit argument; here it is J, there it is everything but with a
  better slice comparison. A combination "p-th moments only on J" would give h^β with
  h ~ log k, a small gain I did not work out.
- The counterexample mechanism of 20339618 (rare huge amplitudes) is thus excluded on
  this pair unless the number of gates using it grows with s.

## Script

`few.py`: F1 ordinary bounds and the constant; F2 totals; F3 rounding; F4 comparison of h.
