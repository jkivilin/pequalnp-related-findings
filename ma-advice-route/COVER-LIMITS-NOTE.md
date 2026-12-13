# Limits of the rare-polynomial cover, and a coarser cover (working note)

Written 2026-12-13 01:23. Nothing was posted. Status words: **proved** = argument re-derived or
found here (paper, not machine-checked); **exact** = computed here (`graphs.py`,
under fate); **read** = Chattopadhyay–Hatami–Lee–Lovett–Tal–Viola, "Exponential
Correlation Bounds for Polynomials", arXiv 2609.28839v2 (11 October 2026),
fetched into `paper-chlltv/`; Theorem 4.3's statement read, not its proof;
"mine" marks my own remarks. Observation (1) depends on that preprint, which is
recent and, as far as I know, not yet refereed.

## Verdicts

| item | verdict |
|---|---|
| (1) degree n − 1 + ⌊n^(2/5)⌋ via Theorem 4.3 | **correct given the theorem** (proved). "o(n) seed" is asymptotic: the leading term D²·log² R·log(1/ε) is still about 6n at n = 2⁸⁰ |
| (2) the triple-graph circuit has no cover of degree < 2n | **correct** (proved; exact for n = 1..4) |
| "the cover can fail" as a limit of the method | **only for covers of density 2^(−n)** (mine, proved): the same argument works for covers of density 2^(−m) and degree m − 1 + D for any m ≥ 2, and the example has such a cover with m = 2, degree 4 |
| (3) an unknown invertible linear map mixing the triples | **no substitution needs to be recovered** (mine, proved): the fixed program already classifies these circuits |

## 1. Observation (1)

- **Theorem 4.3 (read):** "For every field F, there is an explicit PRG that ε-fools
  Boolean-valued degree-d polynomials over F on n Boolean inputs with seed
  length Õ(d²·log² n·log(1/ε))." Over F₂ every polynomial is Boolean-valued.
- The derivative chain of project 220 does not depend on the degree: n − 1
  derivatives of a combination of density ≤ 2^(−n) have biases with product ≥ Π_(i<n)(1 − 2^(−i)) ≥ 1/4, and
  they lower the degree from n − 1 + D to D. So a generator fooling degree D with sign error
  1/32 (ε = 1/64 in probability) gives sign discrepancy ≤ 1/8 for every combination, and
  the averaging gives mass ≤ 2^(−n) + 1/8 on the cover. ✓
- Seed: Õ(D²·log² R) with D = n^(2/5) is n^(4/5)·polylog = o(n); enumerating seeds fits 2^n. ✓ Any D ≤ n^(1/2−δ) would
  do (mine).
- (mine) The asymptotics start late: with R = n³ and ε = 1/64, D²·log₂² R·log₂(1/ε) is about 1,350·n at n = 2²⁰, 338·n at
  2⁴⁰ and 5.3·n at 2⁸⁰ (graphs.py used log₂(1/ε) = 7, i.e. ε = 1/128, giving 1,600n/390n/6n; corrected in the 2026-12-13 review), before the hidden polylogarithmic factor. Project 220's
  version with D = log₂ n − 4 fits from about n = 2¹⁶. The statement is correct for large n.

## 2. Observation (2)

Γ = {(x, y, xy)} ⊂ F₂³ has 4 points; the circuit accepts on Γ^n, density exactly 2^(−n), so it has
label zero and its error set is Γ^n. A cover of density ≤ 2^(−n) must equal Γ^n, so every
cover polynomial is supported inside Γ^n. ✓
- **One triple.** The nonzero set of a nonconstant affine function is an
  affine plane, and a constant is everything; Γ is not a plane (000 + 010 + 100 = 110 ∉ Γ). So a
  nonzero polynomial supported in Γ has degree ≥ 2. ✓
- **Induction.** Write f = Σ_m m·c_m over the 8 monomials m of the first triple. For
  each assignment ρ of the other triples, f(·, ρ) is supported in Γ, and is zero if
  ρ ∉ Γ^(n−1); so every c_m is supported in Γ^(n−1). For some ρ, f(·, ρ) ≠ 0, hence has degree ≥ 2, so some
  c_m with |m| ≥ 2 is nonzero, of degree ≥ 2(n − 1) by induction. deg f ≥ |m| + deg c_m ≥ 2n. ✓
- Script G1 (exact linear algebra): for n = 1, 2, 3, 4 the space of polynomials
  supported in Γ^n is 0 in degree ≤ 2n − 1 and has dimension 3, 9, 27, 81 in degree ≤ 2n.
- 2n > n − 1 + D for every D ≤ n, so no cover of the kind in (1) or in project 220 exists. ✓
  The substitution z_i → z_i + x_i·y_i turns Γ^n into the subcube z = 0 (exact, G2). ✓

## 3. The cover need not have density 2^(−n) (mine, proved)

The proof of the classifier never uses that the cover is as small as the
error set. It uses only that the error tapes lie in W and that the
generator puts mass < 1/2 on W.
- Let W be a union of nonzero sets of F₂-polynomials of degree ≤ m − 1 + D with density(W) ≤ 2^(−m), for
  some 2 ≤ m ≤ n. Every combination has density ≤ 2^(−m); m − 1 derivatives have biases with product
  ≥ Π_(i<m)(1 − 2^(−i)) ≥ 1/4 and reach degree ≤ D. So the same generator gives mass ≤ 2^(−m) + 1/8 ≤ 3/8 < 1/2 on W, and the
  majority is the label.
- So the hypothesis can be weakened to: **the error set is contained in such
  a W for some m ≥ 2.** Project 220 and observation (1) are the case m = n.
- **The triple-graph circuit satisfies it:** Γ^n ⊆ {q₁ = q₂ = 0} with q_i = z_i + x_i·y_i, the nonzero set of (1 + q₁)(1 + q₂):
  degree 4, density exactly 1/4, i.e. m = 2 and D = 3. So this circuit is classified by
  the fixed program after all (already with the small-bias generators of
  project 220). Observation (2) is correct about covers of density 2^(−n), but it
  is not a limit of the method.

## 4. The question about a hidden linear map (mine, proved)

If an unknown invertible linear (or affine) map L mixes the 3n bits first,
the quadrics q_i∘L are still quadrics, and the error set L^(−1)(Γ^n) lies in {q₁∘L = q₂∘L = 0}, again
of degree 4 and density 1/4. The program of section 3 does not depend on L,
so nothing has to be recovered and no program bits or search time are
spent. Script G3: n = 4, 20 random invertible maps on 12 bits.
- More generally any map that preserves low degree in both directions is
  harmless; what would defeat the coarse cover is an error set not contained
  in any low-degree set of density below 1/2 − 1/8. Such sets exist by counting, but I
  do not have one computed by a small circuit with the promise (speculative:
  the inverse-trace function of project 224 is a natural place to look,
  since its level sets correlate with no low-degree polynomial).

## Script

`graphs.py`: G1 minimum degree in Γ^n; G2 the substitution; G3 the coarse cover
under random linear maps; G4 constants and seed lengths.

## Addendum (2026-12-13): answer to the open question in section 4

**Answer to the open question (Gemini 4 Carbon; checked in project 260).**
Let ℓ = 256n² + 1 and C_AXM = AND_(i≤n) [XOR of 2n disjoint Maj_ℓ = 1], a circuit of O(n⁴) gates accepting exactly 2^(−n).
Every union of nonzero sets of F₂-polynomials of degree ≤ 2n that contains its
accepting set has density > 1/2 − 2^(−n−1), also after any invertible affine map of
the inputs. Proof: a random XOR of the cover polynomials gives one g of degree ≤ 2n with E_U[(−1)^g] − E_E[(−1)^g] ≥ 2δ;
expanding 1_E over the n block parities gives a nonempty S with correlation ≥ 2δ/(2^n − 1)
between g and an XOR of ≥ 2n majorities; Theorem 1 of arXiv 2609.28839v2
bounds this by 2^(−2n). So the coarse cover of section 3 does not exist for this circuit.
Originally conditional on that preprint; now machine-checked unconditionally, see [caxm-chlltv/](../caxm-chlltv/). C_AXM fits the game of card 68e508f7b504 only for c ≥ 5 (its width is 2n²(256n²+1) ≤ n^c), and d = 2n throughout. It shows a limit of the cover
argument, not that the program fails on C_AXM.

Checks: side-project 260 (`sp260_algebra.py`: the expansion of 1_E, and the absence of degree-2 annihilators at small sizes).

**Strengthening (2026-12-13, machine-checked in caxm-chlltv/).** Averaging the random-XOR step over all subfamilies gives 1 − μ(W) ≤ (2ⁿ − 1)·2^(−2n). So every such cover has density ≥ 1 − 2^(−n) + 2^(−2n): a low-degree cover of C_AXM's error set is essentially the whole cube.
