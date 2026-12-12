# The full affine route and the unrestricted equivalence (working note)

Written 2026-12-12 10:45. Nothing was posted. Covers posts 20336211 (with its certification replaced by
20336219 and 20336222), 20336209 and 20336295. Status words as in DONE.md. Everything here
is a **paper** audit (re-derived, not machine-checked) except the four small **exact** checks
of `route.py`. Papers fetched and read at the cited statements only:
Doron–Fridman, APPROX/RANDOM 2025 (`paper-approx2025-33/`, Theorems 9, 10, Lemma 11);
Li's thesis (`paper-li-thesis/`, Theorem 6.3.26, Algorithm 6.3.16);
the FOCS 2021 paper that states Li's affine extractor as its Theorem VII.3 (`paper-li-focs2021/`).
The superseded Huang–Ivanov–Viola certification was not audited.

## Verdicts

| item | verdict |
|---|---|
| 20336211 rank sampler | **correct** |
| 20336211 two-stage rank argument | **correct**; no conditioning is used anywhere |
| 20336219 seed function checked on every b-flat | **correct**; cost 2^(O(ab)) fits |
| 20336222 deterministic choice by centred moments | correct; not needed for the result (a stored, verified polynomial already works) |
| the final correlation step (masked sign) | correct |
| so: an unconditional table, w = ⌈log₂ n⌉² outputs, matched with probability 2^(−w)(1 ± o(1)) on every affine flat of dimension ≥ n^ε by every ACC⁰ selector of quasi-polynomial size, hence by parity decision trees with such leaves, at infinitely many n | **correct as far as I can check** |
| 20336209 two-sided error on flats of dimension ≥ δn | correct; the cited theorems say what is used |
| 20336295 unrestricted equivalence | **correct**; the cited theorems fit, with the padding to N = n^B doing real work |

## 1. Post 20336211 with 20336219 / 20336222

**Rank sampler** (s output bits from a source of rank R, seed D bits).
- One row is r_j = low bit of β·α^j. For v ≠ 0, v·r is a nonzero linear functional of β·p_v(α)
  unless p_v(α) = 0, so the bias is ≤ (N − 1)/2^ℓ. Script R1: exhaustive for three (ℓ, N); the
  bound is attained.
- The s rows take their 2ℓ seed bits from sets with pairwise intersections ≤ J (graphs of
  polynomials of degree ≤ J over a field of order about 2ℓ: (2ℓ)^(J+1) ≥ s sets, seed (2ℓ)²).
  With the bits outside the current set fixed, each earlier row takes at most 2^J values, so
  the earlier rows span at most s·2^J ≤ R/2 dimensions on the source.
- A vector of bias ≤ e lies in a fixed subspace of codimension c with probability ≤ 2^(−c) + e
  (script R2). So the current row is dependent with probability ≤ 2^(−R/2) + N/2^ℓ, for every
  fixing; over s rows the failure is ≤ s·(2^(−R/2) + N/2^ℓ) ≤ 2^(−E) with ℓ = E + 4⌈log₂(2n)⌉.
- Needs J = ⌊log₂(R/(2s))⌋ = Θ(log n) at both stages: R/s = n^(ε−2/p) at stage one and h/w at
  stage two. Both fine.
**Correct.**

**Seed function** (20336219). Low D bits of a polynomial of degree k − 1 over GF(2^a).
- Values at k distinct points are independent and uniform (script R4 on a tiny case), so on a
  b-flat each label count is a sum of k-wise independent indicators with mean μ = 2^(b−D).
- With b = D + 2E + 4⌈log₂ n⌉ + 10, μη² = 1024·n⁴, and the k-th moment bound gives failure
  ≤ (O(k)/(1024·n⁴))^(k/2) ≤ n^(−k) per (flat, label), against 2^(a(b+1)+D) pairs with
  k ≥ 10a(b + 1). The union bound holds with a lot of room. (I rely on the standard moment
  bound for k-wise independent sums; constant not rechecked.)
- Relative error η on every b-flat gives relative error η on every larger flat (average over
  parallel b-flats). Correct.
- Verification by enumeration: 2^(O(ab)) with a = n/L, b = O(log⁶ n), L = log^C n, C > 6: o(n) in
  the exponent. At stage two a = mL = h²·polylog and everything is far below n.
- Each power x^e is a product of at most ⌈log₂ k⌉ Frobenius images, each F_2-linear, so every
  output bit is an F_2-polynomial of degree O(log n): quasi-polynomial size, depth 2 with a
  parity on top. Correct.
- 20336222: for a set of evaluation points with prescribed labels the condition is linear in
  the remaining coefficient bits, so the conditional moments are exact powers of two, and
  the potential stays below 1. Time 2^(O(ab + bk + k)) needs a·b² = O(n), i.e. C ≥ 12. Correct.
  It is optional: the predicate can equally check a stored polynomial, and every admitted
  one works.

**Two stages.**
1. The direction space of A projects to some chunk with rank ≥ n^ε/L ≥ b. For that chunk c*
   the seed g(x_c*) has every label of probability ≤ (1 + η)·2^(−D) on A. At most 2^(−E) of the
   seeds give a sampled map of rank < m on the direction space of A (rank ≥ n^ε). So
   Pr_A[the c*-th map is deficient] ≤ 2^(1−E). **Only the marginal of one chunk is used.**
2. For a tuple u whose c*-th entry is good, Z_u has rank ≥ m on A, and Z_u(x) for x uniform on
   A is uniform on a flat of dimension ≥ m ≥ b′. So the second seed g′(Z_u x) is near-uniform
   and Pr_A[inner map deficient on Z_u(A)] ≤ 2^(1−E′).
3. Pr[u(x) = u and inner deficient for Z_u] ≤ Pr[inner deficient for Z_u]: the event u(x) = u is
   dropped, not conditioned on. Summing over at most 2^P tuples costs 2^(P+1−E′) = 2^(1−2P−E).
4. Total: all but ≤ 2^(1−E) + 2^(1−2P−E) of the points of A name a pair (u, σ′) whose composed map
   T′_σ′·Z_u has rank wh on the direction space of A.
**Correct.** The choice E′ = 3P + E is exactly what pays for the sum over tuples.
- Label circuit: u(x) is L copies of g; the second seed is a selection over the 2^P tuples of
  g′ applied to a linear image. 2^P is quasi-polynomial, depth constant, parity gates needed.

**Final step.** For a good label λ, slice A into cosets of a wh-dimensional space on which D_λ
is bijective; there x is affine in y = D_λ x. The selector character times 1[label = λ] is
half the difference of two ±1 functions in ACC⁰ (quasi-polynomial size, modulus 2m). Fix all
blocks of y but one: correlation with f at most 2/S(h) each. Sum over labels and add the bad
mass: |Pr_A[match] − 2^(−w)| ≤ (labels)·2/S(h) + O(2^(−E)), which is o(2^(−w)) for
S(h) = 2^(log^J h) with J large (allowed by Chen–Ren: 2^(log^k n) is nice) and E = ⌈log³(2n)⌉.
Overwritten entries: 2^(O(h)) plus the stored coefficients, against 2^(n^ε) points. **Correct.**

**Certificate cost.** With 20336219 there is no certificate beyond the stored coefficients
(about 10·a²·(b+1) bits at stage one) and f's certificates; the predicate's work is the two
enumerations, 2^(o(n)), plus recomputing the table.

**Remarks.**
- This removes the obstruction I reported (affine self-sums): one active copy and the masked
  sign replace "one live row among many". My (1/2 − δ)n table of part 1 is subsumed.
- Part 1's remark stands and explains the design: a seed of degree 2 cannot reach n^ε; this
  seed has degree O(log n).

## 2. Post 20336209 (flats of dimension ≥ δn, two-sided)

- Theorem 10 as printed: an explicit linear strong (k, ε) extractor with m = (1 − γ)k and
  d = c₂·(log n + log²k·log(1/ε)·log(1/γ)). With k = δn and ε = 2^(−log³ n): d = O(log⁵ n).
- Lemma 11 there: for an affine source at least a 1 − 2ε fraction of seeds give exactly
  uniform output. So at most 2η of the seeds are rank-deficient. As used.
- Theorem 6.3.26 of the thesis: for every δ an efficient AExt with m = Ω(n) and error 2^(−Ω(n))
  on affine sources of entropy δn. The thesis states that the component functions are
  constant-degree polynomials of the input bits (around the lines on pp. 150–156 of the
  text), and the last step XORs output bits along codewords, which keeps the degree. I did
  not trace the whole algorithm.
- The masked-sign argument is the one of section 1. Two-sided error
  ≤ 2^(d+1)/S(h) + 2η + 2^(d−Ω(n)), far below 2^(−w). **Correct.**

## 3. Post 20336295 (unrestricted selectors, every flat of dimension ≥ n^ε)

- Theorem 9 as printed: for c₁·log⁸ n ≤ k ≤ n and **ε ≥ n^(−2)**, an explicit linear strong (k, ε)
  extractor with d = c₁·log n and m = √k. Error below n^(−2) is not available, which is why the
  input is padded to N = n^B: then ε = N^(−2) ≤ n^(−5), the seed is O(log n) bits (polynomially
  many labels), and with k = r² the output is r bits, the address width of T.
- Theorem VII.3 as printed: for k ≥ log^C n an explicit affine extractor with m = k^(Ω(1)) and
  error n^(−Ω(1)). At length N the error is N^(−c) for a universal c, so B ≥ 5/c gives ≤ n^(−5); the
  threshold r² = n^(2/p) ≥ log^C N holds; O(log N) output bits are available.
- Flats of dimension ≥ n^ε have dimension ≥ r² since p > 3/ε; zero-padding keeps them flats.
- **Mask identity** (exact, script R3). With C_z equal to C on the mask and z outside,
  average over z of Pr[C_z = T] = Pr[mask ∧ C = T] + Pr[¬mask]/K. Each C_z is a polynomial-size
  selector on r bits, so the global guarantee applies to each, and
  Pr[mask ∧ C = T] = Pr[mask]/K ± r^(−b)/K. Summing over polynomially many labels and adding
  the bad mass 3n^(−5) gives relative error ≤ 1/n for b large. **Correct.**
- It uses a **two-sided** guarantee for T. Project 126 checked the lower side; the upper side
  follows the same way (the Bessel bound is two-sided; the averaging step then gives a
  δ/(2K) fraction of points instead of δ/2, still polynomial). Worth one sentence in the post.
- Converse: the whole space is a flat, and the bit flip applies. So the strengthened
  criterion is again equivalent to NEXP ⊄ P/poly.

## Script

`route.py`: R1 bias of a sampler row; R2 subspace probability; R3 the mask identity; R4
independence of polynomial values.
