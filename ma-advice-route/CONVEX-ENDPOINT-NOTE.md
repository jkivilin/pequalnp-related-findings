# A convex-weight rank inequality and the exact-correction endpoint (working note)

Written 2026-12-13 02:00. Nothing was posted. **proved** = re-derived here on paper (not
machine-checked); **exact** = `convex.py` (self-contained, `python3 -I` under
fate) with exact fractions, over GF(2), GF(3), GF(5), GF(10007); "mine" marks my
own remarks. Builds on project 232 (the prefix inequality). Unconditional.
Hub items ca00b7e6a3a4 and d4c291310ac9 fetched to `hub-items/`.

## Verdict

**Both parts are correct.** There is no contradiction with the C = 2
construction of 20349749 (project 213): the two results live on disjoint
sets of n, separated by whether n/log₂ n is an integer.

| check | verdict |
|---|---|
| (1) convexity of g, mixed differences, edges | **correct** (proved; identity exact) |
| (2) B-term weight 2g(k+1) − g(k) = E φ(1 + Bin(k, 1/2)); the induction with a shifting φ | **correct** (proved; exact, 2000 pairs) |
| (3) terminal bound; constant shift | **correct** |
| (a) Σ φ(|z|)·rank M(z) ≤ E φ(Bin(H, 1/2))·Σ rank M(z) | **correct**; holds in 6000 exact cases, equality in 2828 |
| (4) the binomial sum and the layer fraction | **correct** (exact for 2s ≤ H ≤ 60; endpoint computed) |
| endpoint for m = 3..6 | fraction ≤ 0.779, 0.882, 0.939, 0.969: **below 1 for every m ≥ 3** |
| (5) "depends on rounding" | a sharpness statement, consistent with 213, which had already found the construction failing at n = 256 |

## 1. The inequality

g(k) = E φ(Bin(k, 1/2)), Ψ_φ(X) = Σ g(p+q)·Δ^X_pq on thresholds 0 ≤ p, q ≤ ℓ, written as Σ c_ab·r_X(a,b) by summation by parts.
- g(k) − 2g(k+1) + g(k+2) = (1/4)·E[φ(X) − 2φ(X+1) + φ(X+2)], X ~ Bin(k, 1/2) (from g(k+1) = E[φ(X) + φ(X+1)]/2 and g(k+2) = E[φ(X) + 2φ(X+1) + φ(X+2)]/4). So c_ab ≥ 0 inside. On the edge a = ℓ or b = ℓ it is g(k) − g(k+1) ≥ 0
  (monotone), at the corner g(2ℓ) ≥ 0 (nonnegative). ✓
- With c ≥ 0 the prefix inequality gives Ψ_φ(D) − Ψ_φ(A) ≥ Σ Δ^B_pq·(2g(p+q+1) − g(p+q)), and 2g(k+1) − g(k) = E φ(1 + X): Ψ_φ(D) ≥ Ψ_φ(A) + Ψ_(φ(1+·))(B). B's grades
  before a step are ≤ ℓ − 1, so the shifted thresholds stay in the square. ✓
- Induction over the doublings, with the statement quantified over all
  decreasing convex nonnegative φ (the shift φ(1 + ·) is again one): the potential
  of the k-fold doubled matrix at y is ≥ Σ_z φ(|z|)·rank M(y, z). It closes. ✓
- Terminal matrix: Δ ≥ 0 supported on p + q ≥ H, g nonincreasing: Ψ ≤ g(H)·Σ rank M(z). ✓
- A constant added to φ adds the same multiple of Σ rank to both sides. ✓
- φ(w) = t^w recovers the weighted inequality of 20352046.
- Script: V1 the two identities (200 random sequences, k ≤ 12); V2 the step
  on 2000 random graded rectangular pairs; V3 the inequality on 1200
  matrices (ℓ ≤ 5) × 5 weights ((s+1−w)₊, 3^(−w), 1/(1+w), random convex, random convex with negative
  values).
- (mine) The non-convex indicator [w ≤ s] also satisfied the inequality in all 1200
  cases. So these small tests do not show that convexity is needed; if
  the indicator version were true it would remove the factor (1 − ρ)^(−2) below.
  I have no proof or counterexample.

## 2. The application

- φ(w) = (s + 1 − w)₊ ≥ [w ≤ s], so |W_(≤s)| ≤ |W|·2^(−H)·Σ_(i≤s)(s+1−i)·C(H, i). C(H, i−1)/C(H, i) = i/(H−i+1) ≤ ρ for i ≤ s, and Σ (m+1)·ρ^m = (1 − ρ)^(−2). ✓
  (Exact for all 2s ≤ H ≤ 60.)
- Layer fraction ≤ 2^(n²−H)·C(H, s)/C(R, s)·(1 − ρ)^(−2), with C(H,s)/C(R,s) = Π (H−i)/(R−i) ≤ (H/R)^s, 2^(n²−H) = 2^(2n), and (H/R)^s = (1 − 2/n)^s·n^(−2s). ✓
- n^(−2s) = 2^(−2n) exactly when s·log₂ n = n. For n = 2^(2^m), log₂ n = 2^m divides n. ✓ Then the
  fraction is ≤ (1 − 2/n)^s·(1 − ρ)^(−2) ≈ 1 − 2/log₂ n. ✓

| m | n | s | bound (1 − 2/n)^s·(1 − ρ)^(−2) | sharper exact value 2^(2n)·Σ(s+1−i)·C(H,i)/C(R,s) |
|---|---|---|---|---|
| 3 | 2^8 | 32 | 0.7788 | 0.7729 |
| 4 | 2^16 | 4096 | 0.8825 | 0.8808 |
| 5 | 2^32 | 2^27 | 0.9394 | — |
| 6 | 2^64 | 2^58 | 0.9692 | — |

  So "sufficiently large m" can be read as m ≥ 3 (I did not compute m ≤ 2). The
  bound tends to 1 from below: the uncovered part of the layer is only
  about a fraction 2/log₂ n. This is a failure to cover, not a small density.
- For comparison, the same formula at n = 64, 1024, 4096 (s = ⌊n/log₂ n⌋, n/log₂ n not an integer)
  gives 2^(+7.5), 2^(+7.7), 2^(+7.8): no obstruction, because s·log₂ n < n leaves slack 2^(2(n − s·log₂ n)).

## 3. What "depends on rounding" means

- Both hub conventions (the layer ⌊n/⌈log₂ n⌉⌋ of ca00b7e6a3a4, the radius ⌊n/log₂ n⌋ of d4c291310ac9) equal n/log₂ n at n = 2^(2^m). ✓
- 20349749 needs 2n − 2t·log₂ n ≥ 1, i.e. n/log₂ n not an integer (up to the O(1) exceptions
  noted in project 213), and then covers the whole ball with support ≤ 2^(n²) at
  degree correction exactly 2n. Project 213's exact computation showed
  the construction fitting at n = 64, 128, 512, 1024 and **failing at n = 256**, with
  the remark that n/log₂ n is an integer there.
- The new result says that at n = 2^(2^m) no polynomial with that correction and
  support ≤ 2^(n²) covers even the single layer. So at the exact endpoint the
  answer alternates with the rounding of n/log₂ n: a sharpness statement on both
  sides, no contradiction.
- For ca00b7e6a3a4 (accepted, with a fixed positive gap below 2n): its
  conclusion extends to d = 2n on the subsequence n = 2^(2^m), and fails at d = 2n on
  the 20349749 subsequence.

## Script note

`convex.py` passed on its second run. The first stopped in V3 on a bug of
mine in the test: the "negative values" sequence subtracted a different
random number from each term, so it was not a constant shift and not
convex decreasing. The printed failing case was exactly such a sequence
(−20/3, −3, −1, −1); it was not a counterexample to the post.
