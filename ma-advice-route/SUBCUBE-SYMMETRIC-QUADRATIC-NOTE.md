# Symmetric polynomials and the quadratic case of the subcube inequality (working note)

Written 2026-12-12 20:38. Nothing was posted. Status words: **exact** = decided with exact rational
arithmetic; **screened** = computed in floating point with every near-equality
re-examined exactly (`symm.py`, `quad2.py` Z4, under fate); **proved** = short argument
given here; **read** = the hub statement (event 867341, in `hub-events/`); "mine" marks
my own remarks. This is a computational test, not a proof of the inequality.

## The statement tested (read)

For integers 0 ≤ h ≤ R, W the nonempty support of a multilinear polynomial over F₂ in R
variables of degree ≤ R − h, and 0 < p < 1: Σ_(x∈W) p^|x| ≤ |W|·((1 + p)/2)^h. I test it with h = R − d for
the exact degree d, which is the strongest form.

## Answer

**No counterexample.** Periodic accepted layers do not beat the coordinate subcube,
near p = 0 or anywhere else on the grid.

| test | result |
|---|---|
| all 65,536 layer patterns of period 16 (every symmetric polynomial of degree ≤ 15), R = 1..64, 60 values of p from 2⁻³⁰ to 31/32 | 233 million (f, R, p) cases: 0 violations (screened) |
| the same patterns at R = 100, 150, 200 | 11 million cases: 0 violations |
| period 32 and 64 (degree up to 63): 150,000 random and structured patterns (single residues, intervals, arithmetic progressions, layer 0 plus a few layers), eight values of R up to 200 | 67 million cases: 0 violations |
| patterns containing layer 0, R = 1..40: is \|W\| ≥ 2^(R−d)? | always (1.3 million cases, exact); equality in 90,159, and then R·[1 ∈ W] ≤ R − d |

Exact equalities occur only in the expected degenerate cases (the whole cube with
d = 0; h = 0 with W = {0}; and limits at the grid's smallest p are not equalities).
The ratio LHS/RHS comes arbitrarily close to 1 as p → 0 whenever 0 ∈ W and |W| = 2^h, for
example the even-weight code; so "largest ratio below 1" is not informative and I
report none.

## Setup used (proved)

- e_k(x) = C(|x|, k) mod 2, so a symmetric f is determined by its values on the layers, and
  the layer pattern of Σ_(k≤d) a_k·e_k has period 2^m for 2^m > d. Conversely every 2^m-periodic
  pattern comes from a unique coefficient vector a₀..a_(2^m − 1) (the binomial transform
  mod 2 is triangular). So enumerating patterns of period 2^m enumerates exactly the
  symmetric polynomials of degree < 2^m.
- On R variables e_k vanishes for k > R, so the degree is max{k ≤ R : a_k = 1}; the script uses
  that.

## Near p = 0 (proved)

- If 0 ∉ W the left side tends to 0 and the right side to |W|/2^h > 0.
- If 0 ∈ W the left side tends to 1 and the right side to |W|/2^h ≥ 1, since a nonzero
  polynomial of degree d has at least 2^(R−d) ones. So a violation near 0 needs
  |W| = 2^h exactly, i.e. W an affine flat through 0, and for a linear subspace of
  dimension h the weight enumerator is at most (1 + p)^h (project on an information
  set; weights only decrease). So no polynomial of any kind, symmetric or not, can
  beat the subcube in the limit p → 0. ✓
- The same holds at the other end: near p = 1 the inequality holds to first order by the
  mean-weight lemma of 20346547 (mean weight on W ≥ h/2); when the mean weight is exactly
  h/2, second-order terms decide. The p → 0 statement holds for each fixed f in an
  f-dependent neighbourhood, not uniformly.
- So a counterexample, if any, is not near p = 0 for its own f, and agrees with the
  mean-weight lemma to first order at p = 1. For symmetric f none shows up.

## A remark on the suggested route (exact; mine)

The hub statement suggests proving that under the p^|x| tilt the mean weight is at
least h·p/(1 + p). **That is false already in degree 1.** For the even-weight code (h = R − 1)
the tilted mean is about R(R − 1)·p² for small p, below (R − 1)·p/(1 + p). Script Z4: at R = 10,
p = 1/10 the tilted mean is 0.670 against the required 0.818, while the inequality
itself holds. The function log Σ p^|x| − h·log((1 + p)/2) has the same value at p = 0 and p = 1 there and
dips in between, so it is not monotone. A proof has to go another way.

## Not done

- No proof for symmetric polynomials. I looked for one through Lucas's theorem and
  did not find a short argument.
- Degrees above 63, and periods 32 and 64 beyond the sampled patterns, are untested.

## Script

`symm.py`: Y1 exhaustive period 16; Y2 sampled periods 32 and 64; Y3 the p → 0 conditions.

# Side project 195, part B: the subcube bound for all binary quadratics (proof in 20347236)

Written 2026-12-12 20:38. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = decided with exact rationals; **screened** =
floating point with near-equalities re-examined exactly (`quad2.py`, under fate);
**read** = hub event 867560 (`hub-events/`). Unconditional.

## Verdicts

| item | verdict |
|---|---|
| the reformulation 1 − B(t) ≤ y·(1 − s) | **correct** (proved) |
| Walsh spectrum: affine 2r-space, magnitudes 2^(−r); negative signs ≤ (4^r + 2^r)/2 | **correct** (proved; exact on 200 random quadratics) |
| case s ≤ 0 | **correct** (proved) |
| case s = 2^(−r), y ≤ 2 | **correct** (proved) |
| case r = 2, y > 2 | **correct** (proved): the inequality is t < 2/3, and t < √(8/3) − 1 = 0.633 |
| case r ≥ 3, y > 2 | **correct** (proved): t < 0.512, (1 − t)² > 0.230 > 2/9, Pr[f = 0] > 0.132 > 1/8 |
| equality only for a coordinate subcube with two coordinates fixed to 0 | **correct** (proved; exact for R ≤ 6) |
| the theorem | **correct**. Exhaustive for R = 2..6 (all 4,194,303 polynomials at R = 6): 0 violations, and exactly C(R, 2) equality cases |

## The proof, step by step

- With t = (1 − p)/(1 + p), independent bits equal to 1 with probability p/(1 + p) = (1 − t)/2 give
  Pr[x] = p^|x|/(1 + p)^R, and 2/(1 + p) = 1 + t. So the claim is Pr_t[f = 1] ≤ (1 + t)²·Pr_0[f = 1], that is
  1 − B(t) ≤ y(1 − s), or equivalently s − B(t) ≤ (y − 1)(1 − s). ✓
- B(t) = Σ_α f̂(α)·t^|α|, so s − B(t) = −Σ_(α≠0) f̂(α)·t^|α| ≤ 2^(−r)·Σ over negative nonzero α of t^|α|. Projecting the affine
  support bijectively on 2r coordinates only lowers weights, so the sum over all
  nonzero masks is at most y^r − 1, plus t if the zero mask is not in the support (some
  nonzero mask then projects to zero). ✓
- **s ≤ 0, y < 2:** 2^(−r)(y^r − 1 + t) ≤ (y − 1)(1 − 2^(−r)) + 2^(−r)·t < y − 1 ≤ (y − 1)(1 − s), using Σ_(i<r) y^i ≤ 2^r − 1 and t < y − 1. For
  y ≥ 2 the right side y(1 − s) ≥ 2 > 1 − B(t). ✓
- **s = 2^(−r), y ≤ 2:** the zero mask is in the support, so s − B ≤ 2^(−r)(y^r − 1) ≤ (y − 1)(1 − 2^(−r)) = (y − 1)(1 − s). Strict for r ≥ 2
  because at most (4^r + 2^r)/2 < 4^r − 1 coefficients are negative. For r = 1 the bound holds
  for every y, with equality exactly when the three nonzero masks are negative and
  keep their weights: f̂ = (1 − χ_a − χ_b − χ_(a+b))/2 with unit a, b, the coordinate subcube. ✓
- **s > 0, y > 2:** only y < 2/(1 − s) matters.
  - r = 2 (s = 1/4, y < 8/3): at most 10 negative coefficients; the worst case puts them
    on the four masks of projected weight 1 and the six of weight 2: 4(s − B) ≤ 4t + 6t²,
    and 4t + 6t² < 3(y − 1) = 6t + 3t² iff t < 2/3. ✓
  - r ≥ 3 (y < 16/7): a nonsingular principal 2r × 2r block of the alternating polar
    matrix has nonzero Pfaffian, hence a perfect matching of present monomials: at
    least three disjoint ones. Making each coordinate free with probability 1 − t
    (else 0) and then uniform reproduces the tilted measure; if some matched pair
    is free the restriction has degree exactly 2 and is 0 on at least a quarter of
    its points. So Pr[f = 0] ≥ (1 − (1 − (1 − t)²)³)/4 > 1/8 ≥ s, and 1 − B = 2(1 − Pr[f = 0]) < 2(1 − s) < y(1 − s). ✓
- Rank 0 (affine f): the whole cube and hyperplanes satisfy the strict inequality
  directly ((1 ± t^|a|)/2 ≤ (1 + t)/2 < (1 + t)²/2). ✓

## Checks

- Script Z1 (screened, then exact): every polynomial of degree ≤ 2 on R = 2..6 variables,
  35 values of p. No violation. Polynomials with equality at some p: 1, 3, 6, 10, 15
  for R = 2..6, each the indicator of a coordinate subcube with two coordinates
  fixed to 0, which matches the equality claim.
- Script Z2 (exact): 300 random polynomials each at R = 8, 10, 12: no violation.
- Script Z3: spectrum structure and sign counts on 200 random quadratics; the
  numerical constants of the two last cases.

## Script

`quad2.py`: Z1 exhaustive; Z2 sampled; Z3 proof steps; Z4 (used in part A).
