# The inverse-trace test case and the change-of-variables relaxation (working note)

Written 2026-12-13 01:03. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here over small fields
(`invtrace.py`, under fate); **read (partly)** = Yuan–Ding, IEEE Trans. Inform.
Theory 52 (2006), fetched into `paper-yuan-ding/`: Yuan–Ding Lemma 10 (read from the rendered PDF page 208 in the 2026-12-13 review): if deg f < deg g, gcd(f, g) = 1 and g has distinct roots, the sum over x off the zeros of g is ≤ (2·deg g − 2)·q^(1/2) + 1; the form the post states is consistent with it; **from memory** = not
looked up; **speculative** = my guess; "mine" marks my own remarks. The second post
is a sufficient condition; like project 223's overlap version it rests on the
unreviewed hyperclique preprint (ALPPW, November 2026).

## Verdicts

| item | verdict |
|---|---|
| the translation estimate, ≤ 4m·2^(−n/2) | **consistent with the cited lemma; exact check passes** (largest ratio 0.25 on 900 shift sets, n = 8, 10, 12) |
| (a) the k-factor correlation bound: repeated Cauchy–Schwarz, dependence < 2^(k−h), three lines | **correct** (proved) |
| (b) E‖M_x‖²_op ≤ C·D, the rank bound, Σ_i 2^(a_i+b_i) ≥ c·2^h | **correct** (proved; numerically C ≈ 2.2 to 2.9 at toy size) |
| "common pair with nonzero intersection" | **correct** (proved) |
| 20351292 (1) the relaxed sufficient condition | **correct given ALPPW** (proved) |
| (2) the chart X = u/v: coverage and the collision bound | **correct** (proved; exact for n = 9, 12) |
| (3) reciprocal bits, Laurent polynomials of bounded weight | **correct** (proved; exact) |
| (4) many poles with deg α ≤ a − b | **correct** (proved; exact) |
| (5) arbitrary poles with span bound | **correct** (proved; toy check) |
| (6) the chain to NEXP ⊄ P/poly | **correct as a sufficient condition** |

## A. Post 20351197

- **Translation estimate.** E_x Π_(a∈A) F(x + a) = E (−1)^Tr(Σ 1/(x+a)) up to the ≤ m poles. The rational function has m
  simple poles with residue 1, so it is not of the form g² + g + c (whose poles have
  even order), and a Weil-type bound of size about 2m·2^(n/2) applies (consistent with
  Lemma 10 as read in the 2026-12-13 review). Script I1: for 300 random
  shift sets at each of n = 8, 10, 12 the average is at most a quarter of 4m·2^(−n/2).
- **k factors.** With T_i invariant under K_i: E F·ΠT_j = E_x T_i(x)·E_(d∈K_i)(F·Π_(j≠i) T_j)(x + d); Cauchy–Schwarz removes T_i and squaring the
  inner average replaces each remaining g by g(x)·ḡ(x + d_i) with d_i uniform in K_i. The other
  factors stay invariant under their own subspaces. After k steps
  |E F T|^(2^k) ≤ E_d |E_x Π_S F(x + d_S)|. The 2^k subset sums are distinct unless some d_i lies in the span of the
  earlier ones (≤ 2^(i−1) of 2^h values): probability < 2^(k−h). Otherwise the translation
  estimate gives 4·2^k·2^(−n/2). ✓
- **Three lines.** G(z) = E F·sgn(T)·|T|^(pz) is an entire function, bounded on the strip. On Re z = 0 the
  multiplier is a product of k invariant functions of modulus ≤ 1, so |G| ≤ Δ; on Re z = 1,
  |G| ≤ E|T|^p; at z = 1/p it is E F T. Hence |E F T| ≤ Δ^(1−1/p)·‖T‖_p. ✓
- **Operator norm.** Cells (u, v) correspond to distinct shifts u + v because U ∩ V = 0. In
  E tr((M_x·M_xᵀ)^s) a monomial with all multiplicities even contributes 1, as for a random
  sign matrix; any other is a product of ≤ 2s distinct shifts, at most 8s·2^(−n/2). There
  are D^(2s) = 2^(2h²) monomials at s = h, and 2h² = 2·log⁴ n ≪ n/2. So the moment is that of a random sign
  matrix up to o(1), and D^(1/s) = 2 gives E‖M_x‖² ≤ C·D. ✓ Script I3 (n = 12, D = 4, 8): the ratio is
  2.2 and 2.8.
- **Rank bound.** |E F S| = |E_x ⟨M_x, S_x⟩|/D² ≤ E_x ‖M_x‖_op·√r·‖S_x‖_F/D² ≤ √(C·r/D)·‖S‖₂. ✓ A term A_i·B_i has ≤ 2^(a_i) distinct rows from A_i
  (rows u, u′ agree when u − u′ ∈ U_i) and ≤ 2^(b_i) distinct columns from B_i, and an entrywise
  product multiplies rank bounds. With ‖F − S‖₂ ≤ 1/2 one gets ⟨F, S⟩ ≥ (3/4 + ‖S‖²)/2 ≥ (√3/2)·‖S‖, so r ≥ 3D/(4C). ✓
- **Common pair meeting nontrivially.** Then S is invariant under some d ≠ 0, and
  the projection of F on such functions has squared norm (1 + E F(x)F(x + d))/2 = 1/2 + o(1): error ≥ 1/√2 − o(1) > 1/2. ✓
- This is the explicit form of what project 223 section 8 said in general: no
  cancellation inside one pair; any approximant must mix very different
  pairs.

## B. Post 20351292

- **Collision test.** Σ_x μ(x)² is the probability that two independent (u, v) collide; for
  each ordered pair of labels the number of solutions of M_v·u + c_v = M_w·u′ + c_w is 0 or a power of two
  found by elimination: 2^(2b)·poly(n). ✓
- **Soundness transfer.** The set where C(x) = 0 has uniform measure ≤ n⁻¹⁰, so μ-measure
  ≤ √(n⁻¹⁰·2^n·Σμ²) ≤ n⁻⁴. The rounding argument is per x, so the mean cost under μ is ≥ (1 − n⁻⁴)/2. ✓
- **Code bits.** A code bit of X is affine in u at fixed v; its sign is a product
  of two signs on the two halves of u (each with v), and s + t − 2st makes the bit
  an exact integer combination of three two-factor products. ✓
- **Directions, not coordinates.** Factors are invariant under subspaces of
  the (u, v)-space, not coordinate blocks. The block choice of project 223
  still works: inside each of the p invariance spaces of dimension ≥ p·b pick a
  b-dimensional subspace independent of those already chosen. (mine; the post
  uses this implicitly.) One extra variable costs a factor 2.
- **The chain.** For every polynomial-size tuple some X passing the test makes
  all pullbacks approximable; the verifier guesses X and the tables; Gap-UNSAT
  in 2^n/n^(ω(1)) nondeterministic time; Theorem 29. ✓ A sufficient condition, depending
  on ALPPW as before.
- **X = u/v.** u ↦ u/v is linear. xV ∩ U has dimension ≥ a + b − n = 1, so every x ≠ 0 is hit. Two ratios
  with nonzero terms are equal iff u·v′ = u′·v as polynomials (degree ≤ a + b − 2 = n − 1), so classes
  are reduced fractions s/t with multiplicity < 2^d, d = min(a − deg s, b − deg t), and ≤ 2^(a−d+1)·2^(b−d+1) classes per d:
  Σ mult² ≤ 4b·2^(a+b). Adding 0 and the label v = 0: ≤ 2(4b·2^(a+b) + 2^(2b) + 2^a), so 2^n·Σμ² ≤ about 4b ≤ n². ✓
  Script I4: n = 9 and 12: every element covered; 2^n·Σμ² = 1.8 and 2.3.
- **Reciprocals.** 1/X = v/u is linear in v at fixed u ≠ 0; at the label v = 0 the formula gives 0
  and the correction [v = 0]·bit(1/u) is one more two-factor product. So F∘X is a short exact
  combination: the hard function of post A becomes easy. ✓ (Exact.)
- **Bounded binary weight.** X^(2^i) is linear in u, so X^e with e > 0 of weight w has degree ≤ w
  in the bits of u at fixed v, and X^(−e) degree ≤ w in v at fixed u. A function of degree
  ≤ d in a block of bits is an XOR of d + 1 functions each missing one of d + 1
  sub-blocks, hence a product of d + 1 signs. ✓ (The same observation as
  project 223, section 8.)
- **Poles with deg α ≤ a − b.** α·V ⊆ U as polynomials, so u′ = u + αv runs over U and 1/(X + α) = v/u′: linear in
  v at fixed u′. In (u, v) these tables are invariant along directions (α·δ, δ), which
  is why each table needs its own omitted directions. ✓ (Exact.)
- **Arbitrary poles.** With V = V₀ ⊕ V₁, W = Σ α·V₀ ⊆ U and u′ = u + α·v₀: 1/(X + α) = (v₀ + v₁)/(u′ + α·v₁), affine in v₀. For a
  random U ⊇ W: Σ_x mult² = 2^(a+b) + Σ_(v≠w) #{x : xv, xw ∈ U}; at most 3·2^t values of x make xv, xw dependent
  modulo W, the others count with probability ≈ 2^(2(a−n)). Total ≤ 2^(a+b) + 2^(2b)·3·2^t + 2^(2b)·2^n·2^(2(a−n)) = 2^(n+1) + 3·2^(2b+t) + 4·2^n = O(2^n) when 2b + t ≤ n. So
  2^n·Σμ² = O(1). ✓ The number of poles is limited by t ≤ n − 2b, i.e. about n/(6·log² n).
  Script I5 (toy): five random U, all elements covered, 2^n·Σμ² ≈ 1.5.

## C. Remarks and the open questions (mine)

- **Proved:** translations inside u alone cannot help for F. A shift (δ, 0)
  moves X by M_v·δ, and products of F over distinct shifts have mean ≤ 4m·2^(−n/2). So
  all the gain in post B comes from directions that change v, that is, from
  moving between the flats of the chart.
- **Proved:** if f is constant on each flat of a chart that passes the
  collision test, then f∘X is a single table in v. So the relaxed model
  contains every function that is constant on 2^b affine flats of dimension
  about 2n/3 covering the space almost uniformly.
- **Speculative:** natural counter-candidates for the relaxed criterion are
  functions that are not constant, or even not biased, on any large affine
  flat (affine dispersers and extractors; explicit polynomial-time ones
  exist, from memory: Bourgain, Ben-Sasson–Kopparty, Li). That excludes
  the previous mechanism but not approximants in general, because low-degree
  phases are also affine extractors and are easy here. A real obstruction
  would need a function whose pullbacks under every such chart stay
  "uniform of order k" along all k-tuples of directions. I have no
  candidate with a proof.
- **Unstructured poles, dense XORs:** a product over m poles uses about 2m
  factors, so a dense XOR of reciprocal bits is outside the constant-factor
  model unless Σ_α 1/(X + α) = P′(X)/P(X) has its own simple chart. I did not find one. No result.

## Script

`invtrace.py`: I1 translation estimate; I2 two-factor correlation; I3 operator
norms; I4 the chart u/v; I5 random U containing W.
