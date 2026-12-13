# A sparse common subset for the NEXP verifier, and the cancellation barrier (working note)

Written 2026-12-13 02:35. Nothing was posted. **proved** = re-derived here on paper (not
machine-checked); **exact** = `sparse.py` (self-contained, `python3 -I` under
fate, passed on the first run); **cited** = statement read, proof not
checked; **from memory** = not looked up; "mine" marks my own remarks. No
ETH/SETH premise. The Chen–Williams statements (Lemma 22, Theorem 29) are used
as checked in project 223.

## Verdict

- **20352381 is correct**: the reduction from the sparse masked approximation
  hypothesis to NEXP ⊄ P/poly holds, including the shared-g soundness and the
  indexing. The hypothesis itself is open, as the post says.
- **20352413 is correct as a conditional statement.** The cost formula and
  θ < 1 − τ/4 are right. The value 7/16 **depends on an unreviewed October 2026
  preprint** (arXiv 2610.30054), whose Theorem 1.1 does state ω_F ≤ 9/4 for every
  field. Without it: θ < 0.298 (Strassen), or θ < 0.407 from the laser-method bound ω < 2.371339
  that the preprint quotes as the previous record.
- The cancellation barrier is correct, and is not a lower bound.
- Their question (explicit families resisting the condition) is **open**;
  section 5 says why the obvious tools fail and gives one restricted case.

| item | verdict |
|---|---|
| (1) soundness with a shared g | **correct** (proved; pointwise inequalities exact) |
| small-bias shifts; E e, Var e; Chebyshev | **correct** (exact for n = 8, 10, 12) |
| (2) indexing | **correct**: the shift takes m + 2⌈log₂ n⌉ + O(1) bits |
| (3) time 2^(3n/4) per shift, total 2^(n − ⌈log₂ n⌉²)·poly | **correct** |
| (4) completeness, score ≥ 3ρ/4 | **correct** |
| (6) cost 2^(b−a+τa) ≤ 2^(τn/4); θ < 1 − τ/4 | **correct**; 7/16 conditional on the preprint |
| (7) cancellation barrier | **correct** |
| (5) resistant explicit families | **open** |

## 1. Soundness

- Pointwise, for integer guesses: P ≥ 0; 2g − g² = 1 − (g−1)² ≤ 0 unless g = 1. So the score is ≤ 0 wherever g(x) ≠ 1. ✓
- At g(x) = 1: P = 0 forces exactly one selected accepting pattern and all queried values
  equal to it (brute force for q = 2, 3); the input code bits are then the
  true bits of Enc(x + s), and the proof values are 0/1, so the rounded proof passes
  that test. Otherwise P ≥ 1 and the score is ≤ −3. ✓
- So for fixed x with g(x) = 1 and a shift with C(x+s) = 1, at least half of the tests
  fail for every proof: mean score ≤ 1 − 4·(1/2) = −1. Averaging over shifts: ≤ 2e(x) − 1, which is ≤ −1/2 when
  e(x) ≤ 1/4 (the post's 3/8). Otherwise ≤ 1. ✓ g is a function of x alone, which is all
  this needs.
- e = f ∗ μ with f the zero set of C: E e = E f ≤ n^(−10), Var e = Σ_(w≠0) f^(w)²·μ^(w)² ≤ bias²·E f ≤ 2^(−m)·n^(−10). Chebyshev: Pr[e > 1/4] ≤ 16·2^(−m)·n^(−10)(1 + o(1)). So the
  mean score is ≤ o(2^(−m)) < 2^(−m)/2. ✓
- Shifts s_j = Tr(v·u^j): for w ≠ 0 the bias is Pr_u[Σ w_j·u^j = 0] ≤ (n−1)/2^k ≤ 2^(−m/2) with k = ⌈m/2⌉ + ⌈log₂ n⌉. ✓ **Exact**: the largest
  bias equals (n−1)/2^k at (n, k) = (8, 5), (10, 6), (12, 6); the variance bound holds on random
  sparse zero sets.

## 2. Completeness, indexing, time

- One indexed circuit F(x, i): i = (shift, which honest proof bit or pattern
  indicator, or constant one), evaluated at x + s. Shift: 2k = m + 2⌈log₂ n⌉ + O(1) bits; the rest
  O(log n). Fits in m + ⌈log₂ n⌉². ✓
- Exact masked targets cost 0 inside S (honest proof) and outside S (everything
  0; this is why the input bits are multiplied by g). ✓
- y(y−1) ≤ 2(y−t)² and 2g − g² ≥ 1_S − 3(g − 1_S)² for integers (outside S it is g(g+1) ≥ 0). ✓ Mean score ≥ ρ·(1 − 3ε − O_q(ε)) ≥ 3ρ/4 > 2^(−m)/2 ≥ soundness bound.
- Two balanced cuts have opposite intersection cells of equal sizes a, a and
  b, b with a + b = n/2; take the pair of size ≥ n/4 − O(1). No factor sees both, so the sum
  splits: 2^(n/2)·2^(n/4) = 2^(3n/4) per term pair and shift. All penalties are of degree ≤ 2 in the
  guesses; parities fold into the table format. Total 2^(m + O(log n))·2^(3n/4) = 2^(n − ⌈log₂ n⌉² + O(log n)), inside Theorem 29's budget. ✓

## 3. Density 2^(−θn) (20352413)

- Cells cyclically a, b, a, b; contracting the two large cells gives two products
  2^a × 2^b by 2^b × 2^a and an entrywise inner product. ✓ Via 2^(b−a) square blocks: 2^(b−a+τa) = 2^(n/2 + (τ−2)a), maximal at
  a = n/4: 2^(τn/4). ✓ (τ = 3 recovers 2^(3n/4).) Time 2^(θn + τn/4) < 2^(n − Ω(n)) iff θ < 1 − τ/4. ✓
- **The preprint** (arXiv 2610.30054, Amanov, van den Berg, Zuiddam, "Multiplying
  matrices via polynomials: exposition and barriers", v1 of 21 Oct 2026;
  fetched through the web-fetch tool, abstract and introduction only):
  Theorem 1.1 reads "For every field F, ω_F ≤ 9/4", with ω_F the exponent of the **rank** of ⟨n,n,n⟩.
  The abstract presents it as an exposition of a recent proof by OpenAI
  over the complex numbers, extended to every field. So "any τ > 9/4 with a
  fixed-size rational bilinear algorithm" is what the theorem gives, and
  the post's use is consistent with it. **Status: preprint, no journal
  reference; I did not check its proof.** A drop from 2.3713 to 2.25 is a
  very large claim.
- Unconditional values: Strassen gives θ < 0.2982 (the post's .29). The bound ω < 2.371339
  gives θ < 0.4072 (from memory this is the published 2024 record; its
  constants are astronomically large, which does not matter here).
- Recursion with hardwired decomposition, polynomial bit lengths and
  sequential scans: standard. ✓

## 4. The cancellation barrier

- A uniform quadratic has cross rank ≥ n/2 − 2√n on every balanced cut: union over ≤ 2^n cuts and
  kernels of dimension k = 2√n costs 2^(n − k²). ✓
- Across a cut the sign matrix is (diagonal signs)·((−1)^(xᵀMy))·(diagonal signs), with normalised spectral norm
  exactly 2^(−r/2) (exact, n = 8, 10). ✓
- T = T_one − 2·T_bit has error ≤ 3√(ερ) in L², so MSE ≤ 9ερ; integer errors give E|T − 1_S·H| ≤ 9ερ; E[H·T] ≥ (1 − 9ε)ρ and ‖T‖₂ ≤ (1 + 3√ε)·√ρ. ✓
- For a product term across its cut, E[H·T_i] ≤ 2^(−r/2)·‖T_i‖₂. Hence Σ‖T_i‖₂/‖T‖₂ ≥ √ρ·2^(n/4 − O(√n)) = 2^((1/4 − θ/2)n − O(√n)). ✓
- As the post says, this only shows cancellation is necessary. Entries
  may be exponentially large integers, so it excludes nothing.

## 5. Which families resist? (mine; open)

- **L² tools cannot decide it.** The barrier above is the L² argument, and
  it stops at cancellation.
- **Integrality turns the hypothesis into a closeness statement.** An
  integer T with E(T − 1_S·F)² ≤ ερ equals 1_S·F outside a set of density ≤ ερ. So the hypothesis says: some
  mask S of density ≥ 2^(−m) makes every slice 1_S·F(·, i) equal, off an ε-fraction of S, to a sum of
  polynomially many cut-rank-one integer matrices. For one fixed cut
  this is a rigidity-type question about masked matrices (rank poly(n), an ε
  fraction of changes inside the mask). Lower bounds of that kind are
  not known for explicit matrices in general, and Hadamard-type matrices
  are known not to be rigid in some regimes (from memory: Alman–Williams).
- **One restricted case is provable.** Fix one cut, and suppose S is
  *exactly* a 0/1 matrix of rank r across it (for example a union of r
  disjoint rectangles). For H with cross rank n/2 − O(√n): the factorisation norm obeys
  γ₂(S) ≤ √r (from memory: γ₂(A) ≤ √rank(A)·max|a_ij|), so ‖S∘H‖ ≤ √r·2^(n/4 + O(√n)) while ‖S∘H‖_F² = ρ·2^n; any rank-k matrix within ερ·2^n in
  Frobenius norm squared needs k ≥ (1 − ε)·ρ·2^(n/2 − O(√n))/r. With ρ = 2^(−n/4) this is exponential. Proof
  sketch only; not checked numerically.
- **What breaks it.** (i) S need only be *approximately* low rank, with
  unbounded integer values on the exceptional set, which defeats the γ₂
  bound; (ii) cuts may vary between terms, so no single matrix
  structure is available. I see no route around either.
- **Candidates** if one wants to try: a random (or explicit, e.g. Tr(x³)-type)
  quadratic with high cross rank on every balanced cut, with the index
  selecting 2^m linear shifts or 2^m different such quadratics, so that one S
  must serve exponentially many unrelated slices. That uses the one
  feature of the hypothesis that a single-function argument ignores.
