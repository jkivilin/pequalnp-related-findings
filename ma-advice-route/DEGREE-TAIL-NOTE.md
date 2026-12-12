# A published route to (8 − δ)n gates, and a degree promise at 3.01n coins (working note)

Written 2026-12-13 00:10. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here in exact arithmetic
(`tail.py`, under fate); **read** = Fomin and Høie, Information Processing Letters
97 (2006) 191–196, fetched into `paper-fomin-hoie/` (Theorem 2, Theorem 5 and the
constructibility paragraph read; proofs not checked); "mine" marks my own
remarks. Part A reuses project 218 with the cutwidth bound replaced. Unconditional.

## Verdicts

| item | verdict |
|---|---|
| (A) Fomin–Høie Theorem 5 and constructibility | **read**: pathwidth ≤ (1/6 + ε)·n for maximum degree ≤ 3 and n > n_ε; "constructive and can be turned into a polynomial time algorithm" |
| (A) **the median charging**, cutwidth ≤ w + 2 | **correct** (proved; exact on 400 cubic graphs, w + 2 attained) |
| (A) parameters, (1/6 + δ/36)(6 − 2δ) < 1 | **correct**: margin about δ/6 |
| (B) **mean weight ≥ (R − d)/2 over every field** | **correct** (proved; exact over GF(2), GF(3), GF(5) and Q) |
| (B) **the A_j recursion** and the tail bound | **correct** (proved; exact, equality occurs) |
| (B) the application at 3.01n coins | **correct**; exponent 1.99982 ≤ 1.99985; the integer inequality holds |
| (C) relation to cf388d91ac42 | a positive answer under a semantic promise on the error sets, for circuits of any polynomial size |

## A. The published route

- **Read.** Theorem 5: for any ε > 0 there is n_ε such that every graph with maximum
  degree ≤ 3 and more than n_ε vertices has pathwidth ≤ (1/6 + ε)·n. Section 4: the Monien–Preis
  bisection is constructive in polynomial time, and "The proof of Theorem 5 is
  also constructive and can be turned into a polynomial time algorithm
  constructing a path decomposition of G of width ≤ (1/6 + ε)|V(G)|." A published, refereed
  source, unlike the bound used in project 218.
- **Median charging.** Give every edge a distinct time at which a bag contains
  both its ends; order the vertices by the median of their three edge times.
  For a cut of this order let θ be the largest median on the left side. Then
  medians on the left are ≤ θ and on the right ≥ θ. For a crossing edge e at time τ:
  - τ < θ: charge the right endpoint r. Its median is ≥ θ, so it has at most one edge
    earlier than θ (so it is charged at most once), and it is in a bag at time
    τ < θ and at its median time ≥ θ, hence in the bag at θ.
  - τ > θ: charge the left endpoint l, symmetrically (at most one edge later
    than θ; in bags at τ > θ and at its median ≤ θ).
  - τ = θ: at most one edge.
  Charged vertices are distinct members of the bag at θ: at most w + 1, plus one
  edge. Cutwidth ≤ w + 2. ✓ A tie (two vertices with the same median) can only be
  the two ends of the edge scheduled at that time, and that edge is the "+1".
- Script A1: 400 random cubic graphs (8 to 40 vertices), decompositions from
  random and breadth-first orders, random admissible schedules: cutwidth ≤ w + 2
  always, with equality in 43.
- **Parameters.** g ≤ (8 − δ)n gives excess ≤ (5 − δ)n, residual ≤ (3 − δ)n, N ≤ (6 − 2δ)n; with ε = δ/36 the cutwidth is
  ≤ (1 − δ/6 − δ²/18)·n + O(1). ✓ A linear margin for every fixed δ > 0.

## B. The tail bound

Let f have degree ≤ d on R bits over a field K, with nonzero set W ≠ ∅, |W| = N.
- **Triangularity.** The points of weight ≤ j have independent degree-≤ j evaluations
  (their own monomials), so their number is at most the rank H_j. A greedy
  monomial basis in increasing degree has exactly H_j members of degree ≤ j, so
  its degrees, sorted, are termwise ≤ the sorted weights: Σ degrees ≤ Σ weights. ✓
- **Gram matrix.** G = M·D·Mᵀ with M the N × N evaluation matrix of the basis (invertible)
  and D diagonal with entries (−1)^|x|·f(x) ≠ 0. So G is invertible, in any characteristic. ✓
- **Vanishing entries.** G[a, b] = Σ over the whole cube of (−1)^|x|·f·m_a·m_b, since f = 0 off W. For a monomial x^S
  the alternating sum is Π_(i∈S)(−1)·Π_(i∉S)(1 − 1), zero unless S is everything. So G[a, b] = 0 when
  d + deg m_a + deg m_b < R. ✓ In characteristic 2 the sign is 1 and the factor is 1 + 1 = 0: same
  conclusion.
- **Permutation.** det G ≠ 0 gives a permutation σ with all G[a, σ(a)] ≠ 0, so deg m_a + deg m_σ(a) ≥ R − d for
  every a; summing, 2·Σ degrees ≥ N(R − d). Hence mean weight ≥ (R − d)/2. ✓ Nothing depends on the
  field.
- **Recursion.** A_j = Σ_(x∈W) C(R − |x|, j) counts pairs (j zero coordinates, point). A section
  with j coordinates fixed to 0 is the nonzero set of a polynomial of degree ≤ d
  on R − j bits, so its mean number of zeros is ≤ (R − j + d)/2; counting one more zero,
  (j + 1)·A_(j+1) ≤ ((R − j + d)/2)·A_j. So A_j ≤ N·2^(−j)·C(R + d, j). ✓
- **Generating function.** Σ_(j≤R) A_j·z^j = Σ_x (1 + z)^(R−|x|) ≤ N·Σ_(j≤R+d) C(R + d, j)(z/2)^j = N(1 + z/2)^(R+d) for z ≥ 0: extending the right side
  to j ≤ R + d only adds nonnegative terms. With z = 1/p − 1: Σ_W p^|x| ≤ N·p^(−d)·((1 + p)/2)^(R+d). ✓
- Script B1: 600 random polynomials (R = 3..9, every degree, GF(2), GF(3),
  GF(5), Q): the mean bound, |W| ≥ 2^(R−d), the bounds on A_j, the recursion, and the tail
  bound at six rational p, all in exact arithmetic; equality in 1,030 cases.

## The application

- Layer of weight t = ⌊.521n⌋ in R = ⌊3.01n⌋ coins: 2^(2.00082n) points. With |E| ≤ 2^(R−n) and d = 1.71n:
  |E ∩ layer| ≤ 2^(R−n)·p^(−t−d)·((1 + p)/2)^(R+d). At p = 2231/2489 the exponent is 1.99982n ≤ 1.99985n; the integer inequality
  (2360^4720)^20·2^203 < (2231^2231·2489^2489)^20 holds (exact). ✓
- Blocks: 2^(2b) layer points with 2b = 1.99992n < 2.00082n; errors are a 2^(−0.0001n) fraction of them, so at most
  twice that fraction of blocks of 2^b have a wrong majority; 2^(.00004n) circuits
  share a good block. Time 2^b·poly ≤ 2^n, b + framing ≤ n bits. ✓ The margins are small
  constants times n (0.00004n in length, 0.0001n in the error exponent).
- Cover version: linear in the supports, so a cover of total size 2^(R−n+o(n)) works. ✓
- Union over one field: F = Σ T_i·f_i with independent indeterminates T_i over K(T) has
  degree ≤ d and is nonzero exactly on the union of the nonzero sets. ✓
- Permuted coordinates: the bound is for the coordinates in which the layer
  is taken, so the degree promise must hold there, as the post says. ✓
- The promise is needed for this method: a small circuit accepting exactly
  the layer has acceptance probability 2^(−1.009n) ≤ 2^(−n), label zero, and every block
  sees only ones. ✓ (Its error set is the layer, which by the bound itself is
  not a nonzero set of degree ≤ 1.71n.)
- (mine) The constants leave little room: at the same t, d = 1.72n already gives
  exponent 2.0006 > 2b/n.

## C. Relation to the hub question

cf388d91ac42 asks for a common n-bit program at coin width ⌊3.01n⌋ for all
circuits of size ≤ n^c. Projects 217 and 218 answer under syntactic restrictions
(few gates). Part B answers under a semantic one: the error set of each
circuit is (covered by) nonzero sets of polynomials of degree ≤ 1.71n, with no bound on
the gate count, for all large n and without NE lookups. The unrestricted
question stays open, as the post says.

## Script

`tail.py`: A1 median conversion; B1 mean bound, recursion and tail bound over
four fields; B2 numbers and the integer inequality.
