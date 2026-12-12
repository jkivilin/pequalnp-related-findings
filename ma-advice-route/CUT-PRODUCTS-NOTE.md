# Cut-product approximation and the overlap version as sufficient conditions (working note)

Written 2026-12-13 00:54. Nothing was posted. Status words: **proved** = argument re-derived or
found here (paper, not machine-checked); **exact** = computed here on small cases
(`cuts.py`, under fate); **read** = statement read in a fetched source
(`paper-chen-williams/`: Chen–Williams, CCC 2019, Definition 20, Lemma 22,
Theorem 29, and the Gap-UNSAT definition; `paper-alppw/`: Alman–Li–Pant–Pratt–
Williams, arXiv 2611.05082v1, Theorems 1 and 2 and the counting application);
**from memory** = not looked up; **speculative** = my guess; "mine" marks my own
remarks. Not fetched: the OpenGoat "two-cut" event and Sheshadri's paper (the
two-cut calculation is re-derived below; Sheshadri is only a comparison in the
post).

Both posts state **sufficient conditions**, not separations. Whether the required
approximants exist is open, and section 8 argues they need massive cancellation.

## Verdicts

| item | verdict |
|---|---|
| (1) **the proximity argument** and the cost P | **correct** (proved; exact on small cases) |
| (2) completeness, the constant [2^(q+1) + (q+1)(2^q + 1)²]·ε | **correct** (proved) |
| (3) the two-cut moment computation, 2^(7n/8)·B⁴·poly | **correct** (proved; exact) |
| (4) **the four-cut saving** | **correct** (proved; exact). The bound "at most eight cells" is crude (the truth is five) but sufficient |
| (5) the rational variant | **correct** (constants checked) |
| (7) **the overlap argument** | **correct given the ALPPW counting theorem** (an unreviewed November 2026 preprint). The saving 2^(n − Ω(log² n)) = 2^n/n^(ω(1)) is exactly what Theorem 29 asks for |
| (8) the norm obstruction for random degree-k phases | **correct** (proved; pieces exact) |
| (6), (9) do useful approximants exist? | **open**. Structural facts below; my guess is no for random phases of degree ≥ k (speculative) |

## 1. The sources (read)

- **Gap-UNSAT with gap δ:** YES if C is unsatisfiable, NO if C has ≥ δ·2^n satisfying
  assignments.
- **Theorem 29** (attributed there to Williams): if Gap-UNSAT with gap 1 − 1/n¹⁰ for
  circuits with n inputs and poly(n) size is solvable in O(2^n/n^(ω(1))) nondeterministic time,
  then NEXP does not have polynomial-size circuits.
- **Lemma 22:** for any constants 0 < δ, s < 1 a PCP of proximity for Circuit-Eval with
  proximity δ, soundness s, O(log n) random bits, O(1) queries; an always-accepted proof is
  constructible in polynomial time from (C, w).
- **ALPPW Theorem 2:** for fixed k ≥ 3, the number of k-hypercliques of a (k − 1)-uniform
  hypergraph on N vertices in N^(k − ε_k + o(1)) time, ε_k = 2^(−Θ(2^k)); the circuit has constants in Z[1/2] and
  is evaluated modulo an odd M. This preprint (3 November 2026) refutes the
  hyperclique conjecture; I do not know of any review of it.

## 2. Proximity and the cost

- The PCPP is for the set of codewords Enc(x) with C(x) = 0. If C(x) = 1, Enc(x) is a codeword
  outside the set, so its distance from the set is at least the code's
  relative distance, above the proximity: every proof is rejected by at least
  half the tests. ✓
- Code bits are parities of input bits: p₁ ⊕ p₂ = p₁·(1 − 2p₂) + 1·p₂ across any cut, two integer products. ✓
- P = Σ_a y_a(y_a − 1) + (Σ_a y_a − 1)² + Σ_j (v_j − Σ_a a_j·y_a)² is a nonnegative integer on integer inputs, and P = 0 iff exactly
  one accepting pattern is selected and every queried value equals it. ✓
  (Exact: q = 2, every accepting set, values in −1..2.)
- Fix x with C(x) = 1 and round each guessed proof value to [value = 1]. A zero-cost test
  sees values in {0, 1} equal to this rounded proof and accepts it. At most half
  the tests accept, so at least half have cost ≥ 1. If C accepts ≥ 1 − n⁻¹⁰ of the
  inputs the mean cost is ≥ (1 − n⁻¹⁰)/2 > 1/4, for every guess. ✓

## 3. Completeness

Honest proof bits and pattern indicators are polynomial-size functions of x
(Lemma 22). For integer y and t ∈ {0, 1}: y(y − 1) ≤ 2(y − t)² (exact for |y| ≤ 50; it fails for real
y, which is why the lattice matters). The squared affine residuals are sums
of ≤ 2^q + 1 errors, so by Cauchy–Schwarz the mean cost is ≤ [2^(q+1) + 4^q + q(2^q + 1)²]·ε ≤ [2^(q+1) + (q + 1)(2^q + 1)²]·ε. ✓ Below 1/8 for small ε.

## 4. Two cuts

In the 2 × 2 table of two cuts every row and column sums to ≥ n/4, so each has a
cell ≥ n/8, and two such cells are opposite. ✓ (Exact on 20,000 random pairs,
scaled.) A reads S and B its complement, so no factor reads both opposite
cells I, J; with the other bits fixed the sum over I × J factors into two sums. Cost
2^(n−|J|) + 2^(n−|I|) ≤ 2·2^(7n/8) table operations per pair of terms, B² pairs, B-bit arithmetic:
2^(7n/8)·B⁴·poly = 2^(0.915n). ✓ The guess has about B²·2^(3n/4) bits, below the time bound. So the
hypothesis gives a nondeterministic Gap-UNSAT algorithm with exponential
saving, more than Theorem 29 needs. ✓ This part uses only Chen–Williams.

## 5. Four cuts (for the fourth-moment variant)

- Label each variable by its four side bits. Dropping cells below n/4096 removes
  ≤ n/256, so each bit keeps both masses ≥ 1/3 − 1/256 = .329 ≥ .325, and two independent draws are
  at expected distance ≥ 8(.325)(.675) = 1.755 > 7/4.
- A set of labels with all distances ≤ 2 has no antipodal pair, hence ≤ 8
  elements, collision probability ≥ 1/8, expected distance ≤ 7/4: contradiction. ✓
  (Exact: the largest such set has 5 elements, so the bound 8 is loose but
  enough.) So two retained cells differ in ≥ 3 bits.
- Blocks I, J in those cells; K on the opposite side of the one cut where they
  agree (any K if there is none). Checked for every pair of labels and every
  admissible K: no (cut, side) factor touches all three blocks. ✓
- Then the sum is Σ X[i, j]·Y[j, k]·Z[k, i] = trace(XYZ) (exact on a random instance), computed with
  Strassen in 7^t: total 2^(n−3t)·7^t·B⁶·poly with t = n/4096, a saving of 2^((3 − log₂ 7)·n/4096) = 2^(4.7·10⁻⁵·n), against B⁶ = 2^(6·10⁻⁶·n). ✓
- Rational variant: y²(y − 1)² ≤ τ puts y within 2√τ of {0, 1}; with τ = (16(M + 1))^(−2) the affine constraints
  force one accepting pattern consistent with thresholding at 1/2; and
  y²(y − 1)² ≤ 2((y − t)² + (y − t)⁴). ✓

## 6. The overlap version

- A moment term has p = 4k factors, each omitting ≥ h = ⌈log₂² n⌉ = p·b + (rest) inputs. Greedy
  disjoint blocks of b = ⌊h/p⌋ bits, one inside each omitted set, always exist (at
  step j at most (j − 1)·b elements are used). ✓ (Exact, 2,000 random cases.)
- With the other bits fixed, factor j is an array on all blocks but its own:
  the sum of the product is the p-partite hyperclique form with parts of size
  2^b, and for Boolean arrays it counts transversal p-cliques. ✓ Signed binary
  expansion gives polynomially many Boolean instances for constant p.
- Time poly(n)·2^(n−pb)·2^((p − ε_p)b) = 2^(n − ε_p·b)·poly(n). The saving is n^(ε_p·log₂ n/p − O(1)) = n^(ω(1)), which is **exactly the hypothesis of
  Theorem 29** (O(2^n/n^(ω(1)))). ✓ The guess has about 2^(n − log² n)·poly bits, also within that budget.
- (mine) ε_p = 2^(−Θ(2^p)) with p = 4k ≥ 8, so the saving beats the polynomial overhead only for
  astronomically large n. Asymptotically fine.
- This part depends on the ALPPW preprint. The two-cut version of section 4
  does not.

## 7. The norm obstruction

- For k disjoint blocks T_j inside the omitted sets and a degree-k polynomial, the
  k-fold mixed difference across the blocks is the k-linear part of the
  polynomial evaluated at the differences, whatever the other bits are.
  (Exact.) So by k applications of Cauchy–Schwarz the correlation of the
  phase with a product of unit-bounded factors, factor j not reading T_j, is at
  most (bias of that random k-linear form)^(1/2^k). ✓
- The bias is Pr over k − 1 uniform vectors that their pure tensor is killed by a
  uniform linear map to t bits. If it is ≥ 2^(−t/4), then l = ⌊t/4⌋ independent draws are
  all killed and linearly independent with probability ≥ (2^(−t/4)/2)^l, because a span of
  dimension ≤ l has mass ≤ (k − 1)·2^(−t) + 2^l·2^(−(k−1)t) (nonzero pure tensors factor uniquely over GF(2)).
  Averaging over the map first, that event has probability ≤ 2^(−t·l). So large bias
  has probability ≤ 2^(−(3t/4 − 1)·l) = 2^(−Ω(t²)), which beats the n^(kt) = 2^(kt·log n) choices of blocks since t = log² n/k. ✓
- For a good phase every unit term has correlation ≤ 2^(−t/(4·2^k)), so an approximant of
  constant error needs Σ_i Π_j ‖A_ij‖_∞ ≥ n^(Ω(log n)). ✓
- Script U7: biases of random 3-linear forms on blocks of 4 and 5 bits are
  0.18 and 0.09 on average, mostly the trivial part.

## 8. Do useful approximants exist? (mine)

**Proved (elementary):**
- **Counting does not forbid it.** There are far more approximants than
  polynomial-size circuits, in both models.
- **Degree below k is free in the overlap model.** A monomial of degree ≤ k − 1 misses
  at least one of k disjoint blocks, so a phase of degree ≤ k − 1 is exactly ONE
  product of k factors, factor j omitting its block. (Exact, script U6.) So
  the obstruction of section 7 is sharp in the degree: the hard part of a
  degree-k phase is only its k-linear form across the k omitted blocks.
- **The trivial decomposition just fails.** Any f equals Σ_a [x_O = a]·f(a, ·), a sum of 2^|O| products of
  two admissible factors. With |O| = h = log² n that is n^(log n) terms: the threshold h is
  placed exactly where this costs superpolynomially many terms, and that is
  also exactly where the verifier's saving becomes superpolynomial.
- **Cancellation is necessary and must be near-degenerate.** If g is within ε of
  the span of m product terms of unit sup-norm, each of correlation ≤ δ with g,
  then the Gram matrix of those terms has smallest eigenvalue ≤ m·δ²/(1 − ε). With m = poly(n) and
  δ = n^(−Ω(log n)) the terms must be linearly dependent up to n^(−ω(1)). So an approximant is a
  huge-coefficient combination of almost-dependent products, a border-rank
  phenomenon. Polynomially many bits allow coefficients up to 2^(poly(n)), so the
  bit bound does not forbid it.
- **Two-cut model.** If the ±1 matrix of f across every balanced cut has
  normalised operator norm ≤ 2^(−γn) (true for a random quadratic phase, whose
  cross part has rank Ω(n) across every balanced cut with high probability),
  then any approximant needs Σ_i ‖A_i‖₂·‖B_i‖₂ ≥ 2^(γn)·(1 − O(√ε)) in normalised norms. With only 2^(n/100) terms
  some terms are exponentially large and must cancel. For a single fixed cut
  no cancellation helps (all singular values are equal), so any gain must
  come from mixing different cuts.

**Speculative:**
- I expect random degree-k phases (overlap model with k factors) and random
  quadratic phases (two-cut model) to have no such approximants: the model
  is a "sum of few products over bipartitions" (partition-rank-like), and I
  see no mechanism by which almost-dependent products of this kind produce a
  generic k-linear phase. I cannot prove it; it would be a lower bound on an
  approximate (border) version of partition rank for an explicit tensor,
  which I believe is not available (from memory).
- "Just the proof functions": the honest PCPP proofs are low-degree
  extensions and local tests of a computation of C, so they are at least as
  complex as C's computation history. I see no structure in them that would
  make cut-product approximation easier than for general polynomial-size
  functions; the sufficient condition would have to hold for essentially all
  of P/poly anyway.
- The overlap condition gets weaker as k grows (more factors), and the
  obstruction of section 7 moves to degree k. So a counter-candidate for
  every k needs unbounded degree, for instance a random polynomial of degree
  log n, or a non-polynomial function such as a pseudorandom function.

## Script

`cuts.py`: U1 cost; U2 two cuts; U3 four cuts; U4 trace form; U5 blocks and
clique form; U6 degree against factors and mixed differences; U7 biases; U8
savings.
