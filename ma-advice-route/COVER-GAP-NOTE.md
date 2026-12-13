# Matrix versus scalar cover gaps: separate caps versus total degree (working note)

Written 2026-12-13 02:20. Nothing was posted. **proved** = re-derived here on paper (not
machine-checked); **exact** = `cover.py`, `target.py` (each self-contained,
`python3 -I` under fate, both passed on the first run); **searched** =
heuristic search, weak evidence; "mine" marks my own remarks. No ETH/SETH
premise. Hub event 905420 read from `hub-event/`.

## Verdict

- **20352219 is correct**: the lemma, the atom bounds, the exact values 21/32 and
  3/4, the exponential gap under separate caps, and the remark that the gap
  disappears for that matrix under total degree.
- **20352267's partial results are correct** (density of T, the separate-cap
  and nonzero-block cases, the recursion).
- **Their question (an exponential gap under total degree) stays open.** I
  found no counterexample and no proof. Two things are new (mine):
  1. the separate-cap constant does **not** carry over: products with mixed
     block degrees reach rate −0.01234 bits per block against −0.01477, so any
     true bound 2^(−cb) for total degree has c ≤ 0.01234;
  2. every **product** support has exponentially small ratio (the best rate
     over all 189 block types is exactly that −0.01234 < 0), and a scalar
     cover is never more than (matrix dimension) times a matrix cover, so
     an exponential gap needs exponentially large matrices.

| item | verdict |
|---|---|
| (1) rank(M)/2 costs 21/32 | **correct** (exact) |
| (2) lemma |S ∩ E| ≤ |S|/2 for every affine form, every field | **correct** (proved; exhaustive over GF(3); exhaustive for coefficients 0, ±1 over GF(5), GF(7), GF(11), GF(13), Z) |
| atoms 948/4096, 1366/4096, residue counts, 220/1024 | **correct** (exact) |
| scalar optimum exactly 3/4 | **correct** |
| (3) separate caps: (3/4)^b against (21/32)^b | **correct** (proved) |
| (4) total degree b: (3/8)^(b/2) < (21/32)^b | **correct** |
| (c′) density of T = A_b·P[Bin(b, 4/7) = 4b/7] | **correct** (exact fractions, b = 7, 14, 21, 28) |
| (c″) recursion F(b,j) ≤ ((1+u)/2)·F(b−1,j) + 96u·F(b−1,j−1) | **correct** (proved) |
| (c‴) |S ∩ T| ≤ 2^(−cb)·|S| for all degree-≤ b scalars | **open**; true for product supports with c = 0.01234; c cannot exceed 0.01234 |

## 1. The 24-bit example (20352219)

- 6 invertible and 9 rank-one matrices of 16: E[rank]/2 = 21/32. The nine forms uᵀMv hit every
  invertible point 6 times: cost 9·(1/6)·(1/2) = 3/4. Lower bound 2·(3/8) from the lemma. ✓
- **Lemma.** Equivalent to Pr[E ∩ Z] ≥ Pr[Z]/2 − 1/8 for the zero set Z; trivial when Pr[Z] ≤ 1/4.
  - Characteristic 2: Z is a binary affine subspace. Codimension ≥ 2: Pr[Z] ≤ 1/4. One
    equation outside the parity span: independent of E. Inside: coefficient
    matrix of rank one (4 of the 6 invertibles on one side) or rank two (2
    of 6): at most 4 of 8. ✓ (All 32 forms, exact: largest ratio 1/2.)
  - Other characteristics, at most one active block: conditioning leaves ≥ 3
    uniform parities independent of f, and Pr[invertible | one entry fixed] ≤ 1/2. ✓
  - At least two active blocks, two nonzero coefficients c ≠ ±c′: the subsums 0, c, c′, c + c′ are
    distinct, Pr[Z] ≤ 1/4. ✓ Otherwise all nonzero coefficients are ±c; flipping bits
    makes them equal and replaces E by a translate {M + T invertible} (the post's "relabels
    the parity patterns"); the rest of the argument uses only Pr[Z] and Pr[E] = 3/8, which
    are translation-invariant. ✓
  - Characteristic ≥ 5 or 0: largest atom of Bin(12, 1/2) is 948 (mod 5), 924 (mod 7, 11, 13 and
    over Z), all < 1024: Pr[Z] ≤ 1/4. ✓
  - Characteristic 3: largest atom 1366/4096; residue counts (2, 15, 15) (even) and (20, 6, 6) (odd);
    convolutions (454, 285, 285), (220, 402, 402), (472, 276, 276), minimum 220. So Pr[E ∩ Z] ≥ (3/8)(220/1024) = 0.0806 ≥ Pr[Z]/2 − 1/8 ≤ 0.0418. ✓
- **Exact tests** (true 6-bit blocks, block-type convolutions): every
  affine form over GF(3) (28⁴ block types × 3 constants = 1,843,968 cases); all
  forms with coefficients in {0, ±1} over GF(5), GF(7), GF(11), GF(13) and Z (3.1–32.6 million
  cases each); 6000 random coefficient vectors over GF(5), GF(7), GF(11) and small
  integers. No violation. Forms over extension fields and general
  coefficients in characteristic ≥ 5 are covered by the proof and the random
  sample only.
- **Tensoring.** For f of degree ≤ 1 in each copy, fix all copies but one: the
  slice is affine, so each step halves: |S ∩ E^b| ≤ 2^(−b)·|S|, any fields. ✓ Scalar cost exactly (3/4)^b,
  matrix (21/32)^b, ratio (8/7)^b. (20,000 random multi-affine forms on two copies: ratio ≤ 3/14 < 1/4.)
- **Total degree.** det on half of the copies: (3/8)^(b/2) = 0.6124^b < 0.6563^b. ✓

## 2. Structural remarks (mine)

- **Dimension bound.** For any matrix M, rank M ≤ k·[M ≠ 0] with k its smaller dimension, and
  [M ≠ 0] is the support of the scalar uᵀMv with indeterminate u, v over an
  extension field, of the same degree. So a matrix cover Σ w_j·rank M_j yields the scalar
  cover Σ w_j·k_j·[M_j ≠ 0], of cost ≤ (max k_j)·(matrix cost). **A gap of 2^(cb) needs
  matrices of dimension ≥ 2^(cb).** (Consistent with the tensor example: 2^b against (8/7)^b.)
- **Uniform k × k matrices** (script C5): the determinant on a subset of the
  copies always beats the tensor rank cover per unit degree: γ^(1/k) against E[rank]/k is
  0.612 / 0.656 (k = 2), 0.690 / 0.743 (k = 3), 0.745 / 0.797 (k = 4), and 0.839 / 0.850 over GF(4), k = 2.
  At degree 1 the GF(2)-scalar optimum for the invertible set is γ/ρ = 0.75, 0.875, 0.9375
  against matrix cost 0.656, 0.743, 0.797: ratio about 1.14–1.18, not growing.
- **Two copies, total degree 2, GF(2)** (script C6, searched): annealing
  found no quadric with |S ∩ E²|/|S| above the determinant's 3/8, and no 2 × 2, 3 × 3 or 4 × 4 matrix
  with quadratic entries cheaper than the 1 × 1 determinant. **This search
  is weak**: the quadric search reached only 0.286 and did not rediscover
  the determinant itself, and the matrix search did not improve on its
  starting points. It supports nothing by itself.

## 3. The tensor target T (20352267)

- **Density.** C(b, 4b/7)·6^(4b/7)·9^(3b/7)/16^b = A_b·P[Bin(b, 4/7) = 4b/7] exactly; A_b/density = 3.4, 4.7, 5.8, 6.6 for b = 7..28 (Θ(√b)); rate 0.88325. ✓ So the
  tensor matrix is within a polynomial factor of the best possible cover
  of T, and the question is exactly whether scalars lose 2^(cb).
- **Separate caps.** Affine supports on a block have weight average ≤ (1+u)/2 for
  weights (0, 1, u), u ≥ 1 (all 32, exact). Slicing gives the product; at u = 4/3: ((1+u)/2)·u^(−4/7) = 0.98981 = 2^(−0.01477), which is
  exactly KL(4/7 ‖ 1/2). ✓
- **Nonzero-block case.** f vanishes when a block is zero, so every monomial
  contains a variable of every block; degree ≤ b forces exactly one. ✓
- **Recursion.** Affine slices: single-block bound, and Σ_M |S^M| = |S| with each f(M, ·) in the
  class (b−1, j). Nonaffine slice at y: weight ≤ 6u + 9 ≤ 16u, and some second difference g
  over one of the 24 coordinate squares is nonzero at y; g only sees
  monomials with a defect in block 1, so it lies in class (b−1, j−1); supp g is
  covered by its four corner slices and each point of S is a corner of 6
  squares: 16u·6 = 96u. ✓ Solving: F(b, j) ≤ Σ_(i≤j) C(b, i)·((1+u)/2)^(b−i)·(96u)^i = ((1+u)/2)^b·2^(o(b)) for j = o(b). ✓

## 4. The full question (mine)

**Product supports f = Π g_i(M_i), Σ deg g_i ≤ b.** All 65,535 nonzero functions on a block fall into
189 types (degree, zero in support, #rank-one, #invertible). The best
rate is min over t > 0, λ ≥ 0 of [max over types (log₂((r + e·t)/s) − λ·d) + λ − (4/7)·log₂ t] (script T3):
- **−0.01234 bits per block**, at t = 1.186, λ = 0.118, attained by mixing three types:
  linear forms with 4 invertibles of 8, the determinant (degree 2), and
  the free block (degree 0, which contains the zero matrix).
- Closed form (mine): the crossing of log₂((1+t)/2) and ½·log₂(t·(9+6t)/16) at 2t² + t − 4 = 0, t = (√33 − 1)/4.
- It is negative, so **no product support is a counterexample**. It is
  above −0.01477, so the separate-cap bound ((1+u)/2)^b·u^(−4b/7) at u = 4/3 **fails for total degree**
  for large b: trading two linear blocks for a determinant and a free
  block pays off.
- Exact small cases (T4): best product ratio 0.311 at b = 7 (3 determinants,
  3 free, 1 linear) against 0.273 all-linear; 0.201 against 0.183 at b = 14. At
  these sizes polynomial factors dominate and nothing exceeds the bound
  numerically (0.931, 0.866).

**A non-product family.** e_(2^a)(det_1, …, det_b) is bit a of N = #invertible, at degree 2^(a+1);
with budget b one fixes N modulo about b/2, i.e. selects N = 4b/7 almost exactly. But
the 3b/7 non-invertible blocks are then free, each zero with probability
1/10: rate log₂(0.9)·3/7 = −0.065. Mixing with linear forms does not help
asymptotically (the modulus shrinks). Exact (T5): at b = 14 this selector
has ratio 0.52, better than any product at that size, but its rate is
worse: 2^(−0.067b), 2^(−0.066b), 2^(−0.051b) at b = 14, 28, 56 for the best mix.

**Where the difficulty is.** A support inside the nonzero-block event is
multi-affine and bounded. Leaving that event costs (15/16) per free block
but buys degree. The product optimum balances the two and still loses
exponentially; I have no argument that non-product supports cannot do
better, and b = 7 (28 bits, degree 7) is beyond exhaustive search.

## 5. Hub question 905420

It asks for an explicit error family with a rank certificate (entries of
degree ≤ d = ⌊1.71n⌋ on ⌊3.01n⌋ bits, Σ r ≤ B·2^(R−n+o(n))) whose scalar degree-d covers need
exponentially more total support. 20352219 answers a scaled-down version
under **separate** per-block caps, and gives a factor 8/7 at degree 1. Still
missing: (i) a scalar lower bound under a **total** degree cap (section 4);
(ii) embedding in the hub's parameters, where d is a constant fraction of
the number of bits; (iii) by the dimension bound, the family must use
matrices of exponential size, which the hub statement allows.
