# Sparse ternary phases via bundle parities, and the 1/4 obstruction (working note)

Written 2026-12-12 12:06. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here (`bundles.py`, under fate, rational
arithmetic); **paper** = their argument re-derived.

## Verdicts

| item | verdict |
|---|---|
| (a) the restriction: independent across bundles, each logical bit = its free bit plus a constant | **correct** (proved; exact on a small case) |
| the per-monomial computation E[1_survives·(B/2)^j] ≤ 1, repeated bundles included | **correct** (proved; exact on 400 random monomials) |
| complements preserve the F_3 degree; the F_2 degree is unchanged | correct |
| the controlled bound applies on n/B logical bits | correct |
| total: S·(2/B)^(r+1) + 2·exp(−n^(1−β−c−o(1))), hence S = 2^(δ·log² n) for δ < 1/4 | **correct** |
| (b) can the 1/4 be improved within this method? | **no** (proved): for any scheme "restrict so that the ternary degree drops to ≤ r, then box with r columns", S cannot exceed 2^((1/4 + o(1))·log² n). The complete polynomial of degree r + 1 on about n^(1−c) variables is the obstruction |
| can the union bound be replaced? | tolerating surviving high monomials (by expanding them) is possible but gains only a polynomial factor in S (proved) |

## 1. (a) The steps

- **Restriction.** Choosing per bundle one uniformly random free position and fair bits for
  the others, then a fair bit for the free position, is the uniform distribution. The
  parity of a bundle is its free bit plus the parity of the frozen bits, so the logical bits
  are the free bits up to complements, uniform and independent. Script B2: exhaustive for
  B = 3, two bundles. Correct.
- **Degrees.** In the logical coordinates z each physical variable becomes a constant or z_b or
  1 − z_b. Over F_2 and over F_3 this is an affine substitution, so neither degree grows; a
  ternary monomial becomes zero if a frozen factor is 0, and otherwise has degree equal to
  its live count j. Correct.
- **One monomial.** For d distinct variables, a given set J is the live set only if each of its
  variables is its bundle's free position: probability B^(−|J|) when the bundles are distinct
  and 0 when two share a bundle. The d − |J| frozen factors are all 1 with probability
  2^(|J|−d). So E[1_survives·(B/2)^j] ≤ Σ_J B^(−|J|)·2^(|J|−d)·(B/2)^(|J|) = Σ_j C(d, j)·2^(−d) = 1, and by
  Markov Pr[survives with j > r] ≤ (2/B)^(r+1). Script B1: by full enumeration of the
  restriction for 400 random monomials (B ≤ 5, up to 4 bundles, repeated bundles included):
  the expectation is ≤ 1 (largest 9/10) and the tail bound holds for every threshold.
  It is tight up to the base: a monomial of degree 2(r + 1) has probability about (2/B)^(r+1).
- **Applying the bound.** On a good restriction the ternary part has degree ≤ r in the logical
  bits, the binary part degree ≤ D, and the target is the field-control target on N = n/B
  uniform bits: note 138 gives 2·exp(−k/(8·2^r)) with k = N/polylog. Bad restrictions cost
  their probability. Correct.
- **Parameters.** (2/B)^(r+1) = 2^(−βc·log² n + O(log n)); the second term needs β + c < 1; the best
  product is βc → 1/4. Script B3. So S = 2^(δ·log² n) for every δ < 1/4. In particular the
  intermediate case S = n^s asked in post 20337304 is settled by this construction. The hub
  question 3bf335688abd as written allows a dense ternary polynomial and stays open.

## 2. (b) The 1/4 is the limit of the method

**Setting.** Any scheme of this kind has a restriction after which a set Λ of variables is
live, and a box step with r columns, which needs (i) every surviving ternary monomial to
have at most r live variables, and (ii) at least 2^r live variables, since the box bound is
exp(−(live bits)/(2^r·polylog)) (note 138: the root is inherent).

**Obstruction** (proved). Let V be a set of v variables and Q = the sum of all monomials of
degree r + 1 on V (degree r + 1 ≤ log² n, S = C(v, r + 1) monomials). A monomial all of whose
variables are live survives, whatever the restriction does elsewhere. So (i) fails as soon
as r + 1 variables of V are live.
- If each variable is live with probability ρ (as here, ρ = 1/B), that happens with
  probability Pr[Bin(v, ρ) ≥ r + 1], which is about 1/2 at v = (r + 1)/ρ. Script B4: for B = 64
  and r = 4, 8, 16 the probability is 0.56, 0.55, 0.53 at v = (r + 1)·B and above 0.97 at twice
  that.
- For an arbitrary distribution of Λ with |Λ| ≥ λ: a uniformly random V of size v has
  E|V ∩ Λ| ≥ vλ/n, so if v ≥ 4(r + 1)n/λ some fixed V has at least r + 1 live variables with
  probability ≥ 1/2. The restriction cannot depend on Q, so product structure is not needed.
- With (ii), λ ≥ 2^r: v = 4(r + 1)·n/2^r suffices, and
  S = C(v, r + 1) ≤ (4e·n/2^r)^(r+1) = 2^((log n − r)(r + 1) + O(r)).
  The maximum of (log n − r)(r + 1) over r is (log² n)/4 + O(log n), at r = (log n)/2 (script B3).
So for every r there is a ternary polynomial with 2^((1/4 + o(1))·log² n) monomials and degree
r + 1 on which the scheme fails with probability ≥ 1/2, and then gives no bound. **The
constant 1/4 cannot be improved by changing the bundles, the restriction or the split
between β and c.** This is an obstruction to the method, not to the statement.

**Replacing the union bound** (proved). One can let some high monomials survive: a
monomial m with values in {0, 1} satisfies ω^(a·m) = 1 + (ω^a − 1)·m, so the phases of t surviving
high monomials expand into at most 2^t terms of total mass ≤ (1 + √3)^t, each an indicator of a
subcube times the low-degree phase; on a subcube the blocks touched are dropped. This
tolerates t up to about k/2^r = n^(1−β−c−o(1)) survivors. But the expected number of survivors is
S·ρ^(r+1) for the complete polynomial, so the gain in S is the factor t, polynomial in n. The
exponent 1/4 stays.

**What would be needed.** Either a box-type step without the 2^r loss (excluded by note 138),
or a way to handle a ternary polynomial of degree above r on the live variables that does
not go through monomials: for instance the complete polynomial above is symmetric, and a
method that exploits structure rather than sparsity might treat it; I have none. The dense
side of the hub question (2^(Θ(log³ n)) monomials) is far beyond 2^(log² n/4) in any case.

## Script

`bundles.py`: B1 the survival computation; B2 the restriction; B3 the exponent; B4 the
obstruction's probabilities.

## Coordinator's remark (2026-12-12 14:10)

`bundles.py` was rerun and matches, and the obstruction arithmetic was checked by hand: max over r of (r+1)(log n − r) is log²n/4. Scope: the intermediate case of 20337304 (S = n^s ternary monomials) is settled by this construction. Hub question 3bf335688abd as written also allows dense ternary polynomials, so it is **not** settled.

**Later (2026-12-12):** the symmetric example above defeats only restriction-plus-box. The transcript-conditioning method of 20337402 handles it; see [LOCAL-TRANSCRIPTS-NOTE.md](LOCAL-TRANSCRIPTS-NOTE.md).
