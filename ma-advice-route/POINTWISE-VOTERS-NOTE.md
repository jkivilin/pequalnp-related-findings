# Pointwise fitting with b + 1 voters (working note)

Written 2026-12-12 20:41. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = enumerated here; **simulated** = random trials
at toy size; **light** = read through, found consistent (all in `voters.py`, under
fate); "mine" marks my own remarks. The fitting side is unconditional. The upper
side under separation is a reformulation and got a light check; the hash layout is
the one checked in project 194.

## Verdicts

| item | verdict |
|---|---|
| (1) **the entropy fact** H(PZ) ≥ r(b − 1)/b | **correct** (proved; exhaustive for b = 3, 5, 7 over all 16, 374 and 29,212 subspaces) |
| (1) submodularity on the subspace lattice | **correct** (proved; exact for all pairs at b = 3, 5, sampled at b = 7). Distributivity is not needed |
| (2) **the shared-key library** and the last voter | **correct** (proved; exact for every error pattern) |
| (2) the second moment, E X²/μ² = 1 + o(1) | **correct** (proved; the conditional law exact at b = 3; toy simulation consistent) |
| (3) sparse addresses, exact handling of exceptions | **light**: consistent |
| (4) gate count below s | **correct** (proved) |
| (5) the upper side | **light**: consistent |

## 1. The entropy fact

- **Extension.** Appending the bit k + Σ Z_i gives a vector of length b + 1 and parity k, of
  weight ≤ k + 1; weight k + 1 has the wrong parity, so the weight is ≤ k. A complementary
  pair in the parity-k slice has weights w and b + 1 − w, exactly one of them ≤ k. So the
  extended vector is uniform on a set containing one of each pair, and that set is
  invariant under all permutations of the b + 1 coordinates. ✓
- **Submodularity.** For subspaces W₁, W₂ of observations, the observations of W₁ + W₂ are those
  of W₁ and W₂ together, and those of W₁ ∩ W₂ are a function of each. For random variables
  with C a function of A and of B: H(A, B) + H(C) ≤ H(A) + H(B), because H(B | A) ≤ H(B | C) = H(B) − H(C). Dimension is
  modular. So W ↦ H(W) − (b − 1)·dim W/b is submodular for + and ∩, and nothing about
  distributivity of the lattice is used. ✓ (Script V2: all 256 and 139,876 pairs
  for b = 3, 5; 20,000 sampled pairs for b = 7.)
- **Minimisers.** For two minimisers the inequality forces their sum and intersection
  to be minimisers; so the sum of all minimisers is one, and it is invariant under
  the symmetric group. A nonzero invariant subspace of F₂^(b+1)/⟨1⟩ contains the class of
  a non-constant vector, hence (adding a transposed copy) a pair vector, hence the
  whole even subspace. So it is 0, even, or everything. The objective is 0 at 0 and
  at everything (H(Z) = b − 1), and at the even subspace it is (b − 1) − (b − 1)²/b ≥ 0, because the
  pair sums determine the complementary pair and are uniform over the 2^(b−1) pairs. ✓
- Script V1 (every subspace of F₂^b, exact distributions): the least slack by rank is
  b = 3: 0.145, 0.167 (r = 1, 2); b = 5: 0.096, 0.172, 0.209, 0.175; b = 7: 0.071, 0.134, 0.185,
  0.218, 0.221, 0.170; and exactly 0 at r = 0 and r = b. So equality only at the ends.

## 2. The shared-key library

- **Last voter.** The last word is the sum of the b words plus k·1 (b is odd, and the
  library is linear: key Σ a_i, shift k·1 + Σ z_i). On a row its error bit is (number of
  errors among the first b) + k mod 2. With exactly k errors it is right; with fewer
  it may be wrong, giving at most k in all. ✓ (Script V3: every pattern, b = 3, 5, 7.)
- **One tuple.** The shifts make the q × b error matrix uniform whatever the keys are, and
  independent of M. So every tuple succeeds with the same probability p, and μ = 2^(bd)·p.
- **Two tuples at deficiency r.** The second error row is the first plus M_row·Δᵀ, uniform on
  a subspace of dimension b − r, namely the vectors killed by the r left-kernel
  observations P; rows are independent. ✓ (Script V4: exact joint law for 40 pairs
  with b = 3, d = 4, all deficiencies.)
- **Conditional success.** Given a successful first matrix, the second is uniform among
  the 2^((b−r)q) matrices with the same projected sequence. Successful matrices project
  onto sequences with the histogram of PZ, equally often by symmetry of positions,
  so the conditional probability is p·2^(rq)/T_P with T_P ≥ 2^(q·H(PZ))/(q + 1)^(2^b). ✓
- **Sum.** The fraction of ordered pairs at deficiency ≥ r is at most (number of
  r-dimensional subspaces of F₂^b)·2^(−rd). With the entropy fact the r-th term is
  O_b((q + 1)^(2^b)·2^(−r(d − q/b))) = O_b((q + 1)^(2^b − r·C_b)), which tends to 0 for C_b > 2^b. The term r = 0 is at most 1. So
  E X²/μ² ≤ 1 + o(1) and Pr[X > 0] ≥ μ²/E X² → 1. (The diagonal pairs are the case r = b, so μ → ∞
  is included.) ✓
- Script V5 (b = 3, q = 4, all key tuples enumerated): at d = 4, μ = 24, X > 0 in 34 of 60
  random draws; at d = 5, μ = 192, X > 0 in 11 of 12. In every draw with X > 0 a successful
  tuple was checked: all four voters have at most one error on each row. The sample
  estimates of E X²/μ² (0.82 and 1.30) are noisy at this number of draws; they are
  consistent with a value near 1 but do not measure it.

## 3. Sparse addresses (light)

Injecting into a field by evaluation at a point (fewer than n·t² bad points), a
degree-6 polynomial hash (six-wise independence given one value), the sixth-moment
bound for overfull buckets, and exact overrides for the O(t/log³ t) marked points at
o(t/log t) gates: consistent, and this is what makes the guarantee hold at every
address and not only on most of the weight. The derandomisation by conditional
expectations of Σ(2X/μ − X²/μ²) is plausible (2X/μ − X²/μ² ≤ [X > 0], with expectation ≥ 1 − o(1)); I did not
check its running time in detail.

## 4. Gate count

Per voter: library words from low minterms, polylog(t)·2^d with 2^d = t^(1−η)·polylog(t), which is
o(t/log t); one chosen word per group and high address, H·P₀ ≤ (1 + η)·t/q + H with q ≥ (1 − η)·b·log₂ t − m.
So ((1 + η)/(1 − η) + o(1))·t/(b·log₂ t) ≤ (1 − ε)·((1 + η)/(1 − η))·s·(1 + o(1)) < s for small η. ✓ The last voter's word is
already a library word, so it costs the same.

## 5. Upper side (light)

For a fixed tuple of b circuits the majority is one circuit of size O_b(s), so exact
agreement on a row of J tests has probability ≤ (1/2 + o(1))^J as in 194; there are
2^(b·s·log₂ s + O_b(s)) tuples. Consistent.

## 6. Remark (mine)

The threshold moves from s·log₂ s/R (one circuit, δ of the weight) to b·s·log₂ s (b + 1 circuits,
at most k wrong everywhere): the b voters' descriptions are all usable, and the extra
voter is what turns "histogram on U" into a pointwise guarantee. As in 194 this is
a counting-level statement with very large constants (C_b > 2^b in the exponent of
log t), and it does not bear on the hard-witness question.

## Script

`voters.py`: V1 entropy; V2 submodularity; V3 last voter; V4 conditional law; V5 toy
library.
