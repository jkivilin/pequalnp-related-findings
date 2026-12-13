# Multipole counts, the two-basis expansion and fixed-degree triangular masking (working note)

Written 2026-12-13 02:32. Nothing was posted. **proved** = re-derived here on paper (not
machine-checked); **exact** = `multipole.py`, `expand.py`, `tri.py` (each
self-contained, `python3 -I` under fate); **cited** = Lauder–Wan Theorem 37 as
read in project 230 (statement only); "mine" marks my own remarks. No
ETH/SETH premise, no hyperclique preprint.

## Verdict

All four posts are **correct**.

| item | verdict |
|---|---|
| (1) radical of B_a has dimension ≤ 2t | **correct** (exact) |
| (2) μ and the d(s) count | **correct** (exact) |
| (3) **cross moment** E X_a X_b ≤ (1 + 2^(−Ω(n)))·μ² | **correct** (proved; joint law exact on all 32,768 alternating forms on 6 bits) |
| (4) **truncation** and the failure probability | **correct** (proved) |
| (5) both parameter regimes | **correct** (δ < 1/14400 for C = 30) |
| (7) one field identification for a preassigned list (20352385) | **correct** (proved) |
| (8) **worst-case expansion in Tr(aX³ + bX) signs, a ∈ {0, 1}** (20352396) | **correct** (proved; implemented, exact reconstruction for n = 8..12) |
| the coordinator's worry about the j range | unfounded: the degree stays h − l after the change of binomial basis |
| (9) all fixed degrees by triangular masking (20352408) | **correct** (proved; implemented for d = 2, 3); the saving ε_d is astronomically small for d ≥ 3 |
| (6) another family with a worst-case saving | superseded by (8) and (9); two obstructions for the perturbation route below |

## 1. The perturbation argument (20352366)

- **Radical.** The polar map is Σ_i (a_i·x^(2^i) + (a_i·x)^(2^(n−i))); its 2^t-th power is a linearised polynomial with
  distinct exponents 2^(t±i), of degree ≤ 2^(2t) < 2^n, nonzero when a ≠ 0. ✓ (Exact: t = 1 for all a at n = 6, 8, 10; t = 2
  exhaustive at n = 6, sampled at 8, 10; the bounds 2 and 4 are attained.)
- **μ.** Alternating forms with U in the radical are forms on K/U: codimension C(n,2) − C(n−s,2) = d(s). With the Gaussian
  coefficient between 2^(s(n−s)) and 4·2^(s(n−s)): μ ∈ [2^(−C(s,2)), 4·2^(−C(s,2))]. ✓
- **Joint law.** "M + B_a kills U and M + B_b kills V" prescribes M on (U+V) × K. It is consistent iff U ⊥ V for
  B_a + B_b and U ∩ V ⊆ R; then the prescribed values are automatically symmetric and
  alternating on U+V (both reduce to (B_a+B_b)(u, v) = 0), so the probability is exactly 2^(−d(dim(U+V))),
  and 0 otherwise. ✓ **Exact**: for all 32,768 alternating M on 6 bits, s = 1, 2 and
  four pairs (a, b) with t = 1, 2, E X_a = μ and E X_a X_b equal the (U, V) sum as fractions.
- **Algebra.** 2d(s) − d(2s−j) = s² + j(n−2s) + C(j,2), and the product exponent s·i − j(j+1)/2: checked for all small
  integers. ✓
- **Sum.** i = 0: U⊥ has dimension n − s and Pr[V ⊆ U⊥] ≤ 2^(−s²), so that part is ≤ 1. i ≥ 1: Pr[i] ≤ 16·2^(−i(n−s−2t+i)) (i-spaces of R, dim R ≤ 2t), V-fraction as
  stated; the total is ≤ 1 + 420·2^(−0.6n) for s, t ≤ n/10. ✓
- Numbers (Q4): E X_a X_b/μ² ≤ 1.025 (n = 6), 1.006 (n = 8), 1.0015 (n = 10) for s = 1; 1.17 for n = 6, s = 2; the post's
  bound is far above at these sizes (49, 13, 4, 219) and only bites for large n.
- **Truncation.** Pr[nullity ≥ k] ≤ 4·2^(−C(k,2)) (exact at n = 6), a nullity s+u space has ≤ 4·2^(su) subspaces, and C(s+u,2) = C(s,2) + su + C(u,2):
  lost mean ≤ 16·2^(−C(s,2))·Σ_(u>L) 2^(−C(u,2)) = O(2^(−C(L+1,2)))·μ. Chebyshev with E X′² ≤ 4·2^(sL)·μ gives the stated failure
  probability. ✓
- **Regimes.** t = 1: sL + C(s,2) ≈ n/4 < n/2 and C(L+1,2) ≈ n/32. t = ⌊δn⌋, all 2^(tn) parameters: sL + C(s,2) ≈ δn²/4 < δn²; Ct < s/2 needs
  δ < 1/14400; cost 2^(n − s/2). The exponent 30 is 3·2² + 9·2 in Theorem 37 for two
  variables (cited). ✓
- **Worst case of this family** (Q6): over all alternating M on 6 bits the
  best nullity over the 64 scalars is 2 for 4032 forms, 4 for 28,672, 6
  for 64; for M = polar of Tr(cX⁵) at n = 8, 10 it is exactly 4 = 2t + 2. ✓

## 2. Preassigned lists (20352385)

Completing a polar of nullity r < s/2 to maximal rank changes it by rank ≤ r;
under a uniform basis change the completion is uniform on its orbit (all
maximal-rank forms); these have probability ≥ Π_(i odd)(1 − 2^(−i)) ≈ 0.42 under the uniform law,
so the failure bound is multiplied by a constant; a parameter with
nullity ≥ s for the completion has nullity ≥ s − r ≥ s/2 for the original. Union bound over
2^(2cn) pair sums. ✓ (Needs c below the Ω(n) constant, e.g. c < 1/64 in the t = 1 regime.)

## 3. The worst-case expansion (20352396)

- Spectrum of (−1)^Q: flat of modulus 2^(−(n−d)/2) on an affine space E of codimension d. ✓ B = (−1)^Tr(X³): radical {x⁴ = x}, so
  e = 2 for even n and **e = 1 for odd n** (the post says e ≤ 2). Since n − d and n − e are
  even, 2^((d−e)/2) is a power of 2. ✓
- On a coset C: F^ = B_C^·2^((d−e)/2)·1_E·(−1)^R with R quadratic. ✓ A Walsh term (−1)^(k·w) of the ratio gives the
  translate B_C(x + k) = ±B·(character). ✓
- **Interpolation.** P(T) = (−1)^l·Σ_(j≤h−l) (−2)^j·C(T−l, j) = (−1)^T for l ≤ T ≤ h (binomial theorem, truncation exact because C(T−l, j) = 0 for j > T − l). By
  Vandermonde C(T−l, j) = Σ_i C(T, i)·C(−l, j−i), so **in the basis C(T, i) the degree is still h − l ≤ n/10**, not h. ✓
- **Count.** Distinct characters ≤ Σ_(j≤n/10) C(n/2, j)·3^j = 2^(0.52n) (script X3; 2^(0.56n) with 4^j; the post's 2^(0.7n) is a
  safe overestimate), times 2^d ≤ 2^(n/100). Exceptional masks ≤ 2^(n+1)·e^(−n/100) = 2^(n − 0.0144n + 1). Total 2^(n − n/100)·poly. ✓
- **Implementation** (script X1; n = 8..12, ranks with d = 0..5, two window
  widths, 20 cases): E, C, flatness and e as stated; the ratio sign is
  fitted exactly by a quadratic; its paired form has an affine
  remainder; the a = 1 term count is within the bound; every mask needing
  an a = 0 correction has T outside the window; translates are ±B·character;
  **the reconstruction equals (−1)^Q at every point (error 0)**.
- **A simpler route to the same mixed sum (mine).** Interpolate on the
  input side: T(x) from the paired form of Q itself is Bin(m, 1/4), so (−1)^Q is a
  sum of ≤ 2^(0.52n) plain characters plus point masses at ≤ 2^(n−0.0144n) exceptional inputs,
  with no reference function B. (Script X2 confirms it at n = 8..12.) Point
  masses are harmless for mixed sums. This is what 20352408 then does
  in general.

## 4. All fixed degrees (20352408)

- **Regrouping.** A monomial with top index i and maximal run length r < d is (run)·(a monomial below x_(i−r)); the
  group sum is x_i⋯x_(i−r+1)·B_ir with B_ir on lower bits. Adding x_(i−r) to B_ir and adding back x_i⋯x_(i−r) is an identity;
  the added run has length r + 1 ≤ d. ✓ (i − r ≥ 2 always, since d − r ≥ 1 lower variables exist.)
- **Binomial.** In a group (r, i mod (r+1)) the blocks [i−r, i] are disjoint and the bottom bit of
  each is shifted by a function of strictly lower bits: a triangular
  bijection, so T is exactly Bin(N_g, 2^(−(r+1))). ✓ Number of groups g = Σ_(r<d)(r+1) + d: 4, 8, 13 for d = 2, 3, 4.
- **Exceptions.** A point is corrected once, by (−1)^P(x) − (full product of all interpolants)·(remainder sign), found at the first
  group where it is exceptional; this is right because the full product
  is what was subtracted everywhere. Each group's exceptions are listed in
  the transformed coordinates and mapped back bit by bit. ✓
- **Recursion.** Each block product is a product of ≤ d bits of degree ≤ d − 1; a
  product of signs is a sign of degree ≤ d − 1; term count ≤ 2^(gn(H₂(2η) + 2dη)); recurse
  on each sign; point masses stay points. Depth d, polynomial bit
  lengths. ✓
- **Implementation** (`tri.py`; d = 2 at n = 10, 12, 14 and d = 3 at n = 10, 12, two window
  widths): the regrouping identity holds as truth tables; every T_g has
  exactly the binomial histogram; the product of interpolants equals (−1)^P
  off the exceptions; **the generated exception lists equal the
  brute-force exceptional sets for every group**; corrections make the
  sum exact. For d = 3 the approximant was not expanded into its
  degree-2 signs (too many terms at these sizes), so the second level of
  the recursion is checked only through the d = 2 runs.
- **Size of the saving (mine).** Following the post's choice of η: ε_2 ≥ 6·10⁻⁴,
  ε_3 ≥ 2·10⁻¹², ε_4 ≥ 10⁻³⁰. The statement is true, but for d ≥ 3 the factor 2^(ε_d·n) only
  exceeds the polynomial overhead for n beyond about 10¹³. At n ≤ 14 the
  term counts exceed 2^n, as expected. For d = 2 the two-basis expansion
  of 20352396 is much better (ε = 1/100), and its constant could be
  raised by optimising the window.

## 5. The earlier question about perturbation families (mine)

Superseded by sections 3 and 4, but two obstructions are worth recording.
- **Nesting.** If a linear family of polars lies in a larger linear space
  whose nonzero members have nullity ≤ r′, then some M (any member of the
  larger space outside the family) has nullity ≤ r′ against every member.
  This is the post's 2t + 2.
- **Counting.** At most 4·2^(C(n,2) − C(s,2)) alternating forms are within nullity s of a given
  one, so a family reaching nullity s on every M has ≥ 2^(C(s,2) − 2) members: a
  worst-case saving 2^(Ω(n)) by perturbation needs 2^(Ω(n²)) efficiently summable
  quadratics.

## Script notes

`multipole.py` passed on its second run (first: a helper of mine raised
on a Gaussian coefficient with k > n). `expand.py` passed on the first run.
`tri.py` passed on its second run (first: the η search grid in the
arithmetic table R6 was too coarse for d = 3; R1–R5 printed the same values).
