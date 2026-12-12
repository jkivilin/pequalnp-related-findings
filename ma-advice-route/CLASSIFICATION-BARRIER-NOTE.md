# The 55% classification barrier for almost-constant circuits (working note)

Written 2026-12-12 15:30. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** / **numerical** = computed here (`classify.py`,
under fate); "mine" marks my own remarks; **unsure** = not settled. NEXP ⊆ P/poly appears
only as one side of the equivalence being checked; no hardness hypothesis is used as a
premise.

## The directions

Let Ξ(c) be: "for all sufficiently large n there are P, Q as displayed".
- **Forward:** NEXP ⊆ P/poly ⟹ Ξ(c) for some c.
- **Converse:** Ξ(c) for some c ⟹ NEXP ⊆ P/poly.
- So NEXP ⊆ P/poly ⟺ ∃c: Ξ(c). Beating the barrier (a program with gap ≥ 1/10 for every
  admissible pair) at infinitely many n, for every c, **would prove NEXP ⊄ P/poly**. The
  equivalence is exact: a reformulation, not evidence either way.

## Verdicts

| item | verdict |
|---|---|
| (a) the containment direction | **correct** (proved step by step; arithmetic exact; the amplification bound checked numerically at scaled-down δ) |
| (b) the converse | **correct** (proved) |
| a remark on "sufficiently large" | the product test must fit in N = n² bits with degree k ≈ 3.4·10⁷·ln M; that needs n above about 10¹⁰ |
| (c) can circuit labels beat the generic hashing bound at size 1024n? | **only by derandomising these circuits** (mine). For arbitrary labels the barrier holds unconditionally at this size (proved, by counting), so any classifier must use the promise; the promise helps unconditionally only when the circuits have fewer than n − O(log n) coins or lie in a class with a known short-seed generator. In general the question is the equivalence: **unsure** |

## 1. (a) Containment ⟹ Ξ

- **Thresholds.** With 100M² trials and distance ≥ 1/M from the threshold, Hoeffding gives
  e^(−200) < δ/4 (script C1). So T_l is ≥ 1 − δ/4 or ≤ δ/4 outside the strip |F − l/M| < 1/M.
- **C_(l,x).** A majority of 100n + 1 copies of a test that accepts with probability ≥ 2/3 fails
  with probability ≤ e^(−(100n+1)/18) < 2^(−n) (C1). The prefix x is written into the description,
  so x ↦ C_(l,x) is injective. Size polynomial in n. ✓
- **Products.** A product of k tests on C_(l,x) is one test at scale N: k codes of ≤ n bits, l,
  the table Z_n read off Z_N (widths up to √N = n), compilation of C_(l,x) from D, i, x, l, and k
  runs of 2^n steps: 2^(O(n)) < 2^N. Equal counts on A and B give equal means; by linearity
  every polynomial of degree ≤ k in an element of V_l has equal means, whatever the
  coefficients. The constant function is in the span. ✓
- **Amplification.** If |T_l − p_l| ≤ (1 − δ)/2 then q_l = (p_l + 1/2)/2 ∈ [0, 1] and outside the strip
  q_l is on the right side of 1/2 by ≥ δ/8. The majority polynomial of odd degree
  k ≥ 32δ⁻²·ln M errs there by ≤ e^(−kδ²/32) ≤ 1/M. Averaging over l: at most two strip
  indices, rounding, majority error: within 4/M of F. Then |E_A F − E_B F| ≤ 8/M = 1/(8r) < 4/(3r),
  a contradiction. ✓ Numerical (script C2, δ = 1/4 and 1/8, M = 64, adversarial p_l): worst
  error 0.032 ≤ 4/M = 0.0625.
- **Duality.** For some l the sup-norm distance from T_l to V_l exceeds (1 − δ)/2; a signed
  vector λ of 1-norm one annihilates V_l and pairs with T_l above that. Constants are in V_l,
  so both signs have mass 1/2; μ = 2λ⁺ and ν = 2λ⁻ are disjoint laws that agree on every h,
  and E_μ T_l − E_ν T_l > 1 − δ. ✓
- **No atom above n⁻⁶.** For an atom of μ take the test "the description, read as a polynomial
  mod p, has the atom's value at the point z" (O(log n) bits). Its μ-mass is at least the
  atom; its ν-mass, averaged over z, is ≤ (degree)/p ≤ n^c/p < n⁻⁶ because ν never produces the
  atom itself. The two masses are equal for every z. ✓ (script C4.)
- **Sampling.** Conditioning on T_l ≥ 2/3, respectively ≤ 1/3, removes mass < 3δ in total and
  moves each test mean by at most the removed mass. With 1024n samples per side: repeats
  with probability O(n⁻⁴) (about 10⁶·n⁻⁴); some test mean off by more than 1/32 with
  probability ≤ 4·2^(n+1)·e^(−2n) → 0. So some sample of distinct circuits has gap
  ≤ 3δ + 1/16 = 0.0654 < 1/10. ✓ (C1.)
- **"Sufficiently large".** k codes must fit in N bits: k(n + 1) ≤ n² with
  k ≈ 32·1024²·ln(64r). Script C3: false at n = 10⁹, true from 10¹⁰ (for c = 1 and 3).
**Correct.**

## 2. (b) The converse

Under separation, at infinitely many n the generator of 20340629 with the table Z_n fools
circuits of size n^c within 1/M; a constant-size program accepts a circuit iff most seeds
do, in time 2^(O(√n)). It is right on every circuit with acceptance ≥ 1 − 2^(−n) or ≤ 2^(−n), so the gap
is 1. ✓

## 3. (c) The review question (mine)

- **Arbitrary labels are provably out of reach at this size** (proved; script C5). Fix 2048n
  distinct strings and split them uniformly at random into two halves. For one test the
  gap is ≥ 1/10 only if one half's mean is ≥ 1/20 from the pooled mean: probability
  ≤ 2·e^(−5.12n). There are fewer than 2^(n+1) tests, and 2^(n+1)·2e^(−5.12n) < 1. So for most labelings
  no n-bit program reaches 55%. The constant 1024 is sufficient for this union bound (about 139(n+2) per side already suffices);
  below about n/16 examples the bucket table of the post fits in the program (C4).
- **So the promise must be used,** and the promise is "the label is the acceptance
  probability". A randomised classifier is trivial; one coin string good for all 2048n
  circuits exists (2048n·2^(−n) < 1) but has up to n^c bits and cannot be hardcoded.
- **Unconditional uses of the promise** (proved): if the circuits read at most n − O(log n)
  coins, enumerate them; if they belong to a class with an explicit generator of seed
  length below n that runs in time 2^n, enumerate seeds. So in any instance of Ξ the
  circuits need more than n − O(log n) coins and must defeat every such generator.
- **The circuits of the proof** are majorities of threshold comparisons of samples of D with
  a fixed prefix. Classifying them is deciding whether F(x) is above or below l/M with a
  margin, i.e. approximate counting for D after a restriction. Nothing in their outer
  structure helps: the hard part is D.
- **In general** the question is the equivalence itself. I have no unconditional method
  that uses the promise at size 1024n, and by the forward direction none can exist unless
  the separation holds.

## Script

`classify.py`: C1 Hoeffding numbers and the final gap; C2 amplification at scaled-down δ;
C3 the degree and the size of n; C4 hashing; C5 arbitrary labels.

## Prior art (2026-12-12 17:30)

The unconditional statement in §3 is the standard finite-class Occam / uniform-convergence bound: Hoeffding's inequality plus a union bound over fewer than 2^(n+1) programs, with m = O(log|H|/ε²). It is equivalent to Massart's finite-class bound and to the usual non-explicit PRG existence argument, and it is folklore, not a new result. A literature check found nothing beyond the standard counting bound.
