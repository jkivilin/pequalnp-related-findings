# The sharp weighted bound at h = 5 (working note)

Written 2026-12-12 22:34. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = GF(2) linear algebra on small sets
(`height.py`, under fate); **read** = statement read in a fetched source
(`paper-mz-1501.06419/`: Mirandola–Zémor, Theorem 3.3 and Lemma 2.10; their proofs
not checked; `hub-item/`: c0d86bb8ef58); "mine" marks my own remarks. Unconditional.

## Verdicts

| item | verdict |
|---|---|
| (1) basics; the minimum-weight split | **correct** (proved; exact) |
| (2) height four: blocks, Theorem 3.3, the third moments, H₂(A) ≥ 2r_A + 2d − s | **correct** (theorem read; rest proved; exact) |
| (3) **the pivot-block step**, rank ≥ 3s − 4d | **correct** (proved; exact on real blocks and on 1,914 random block systems) |
| (4) **the moment rank comparison**, r_B ≥ max(4, 1 + 3s − 4d) | **correct** (proved; exact) |
| H₂(W) ≥ 2r_W + 1 at height 4 and ≥ 2r_W + 4 at height 5 | **correct**; both attained |
| (5) the weights; **direction of the final inequality** | **correct**, and it matches the hub: an upper bound Σ_(x∈W) p^|x| ≤ N·((1 + p)/2)^5 |

## 1. Basics

- Splitting on a nonconstant affine form gives two nonempty parts of height
  ≥ h − 1, each in a proper hyperplane of the span: |W| ≥ 2^h and r_W ≥ h + 1. ✓
- A minimum-weight nonzero word c of V_W is not constant (r_W ≥ 2), so its one set B
  and zero set A are nonempty. A nonzero word supported in B has weight ≤ |B|,
  hence equals c: the kernel of V_W → V_A is one-dimensional, r_A = r_W − 1. ✓
- Restriction of quadratics to A is onto V_A², and its kernel contains c·V_W, of
  dimension r_B: H₂(W) ≥ H₂(A) + r_B. ✓ Height five then follows from height four and r_B ≥ 5.

## 2. Height four

- **Theorem 3.3 (read):** dim ST ≥ dim S + dim T − dim St(ST) for nonzero subspaces of K^n. Lemma 2.10 (read): a
  full-support code is the direct sum of its projections on the blocks of
  its stabiliser, each with trivial stabiliser. With S = T = V_i this gives dim V_i² ≥ 2·dim V_i − 1. ✓
- A block has height ≥ 3: a quadratic on the block, extended by zero, is a word
  of V_A², so its sum is a quadratic sum over A, which vanishes. ✓
- T_i(f, g, h) = Σ fgh is alternating (f² = f and quadratic sums vanish). If T_i = 0 the block has
  height 4 and, being smaller than W, satisfies dim V_i² ≥ 2r_i + 1 by induction. If T_i(f, g, h) ≠ 0 the
  flattening is injective on span(f, g, h): rank ≥ 3. ✓
- Summing over blocks: H₂(A) ≥ 2·Σ r_i − s − z + 2z ≥ 2r_A + 2d − s (z zero-form blocks, d = Σ r_i − r_A). ✓

## 3. The pivot-block step

- V_A sits in ⊕ V_i as a subspace U of codimension d, and the third moment of A is
  the sum of the T_i restricted to U.
- Choose d pivot coordinates for the equations of U. Let F be the sum of the
  blocks without pivots. The map F → U that keeps the coordinates of F, puts 0
  on the non-pivot coordinates of the discarded blocks and solves for the
  pivots is linear and injective. Restricting a trilinear form to a subspace
  cannot raise its flattening rank.
- On F the pulled-back form is (sum of the T_i of kept blocks) + R, where R is the
  sum of the discarded blocks' forms evaluated at vectors whose only nonzero
  coordinates are pivots. Those vectors are a linear function of x ∈ F with
  values in a d-dimensional space, so x ↦ R(x, ·, ·) factors through d coordinates:
  first-flattening rank ≤ d. ✓ (This is the point the brief asks about: yes, a
  trilinear form whose first argument enters only through d linear
  functionals has first flattening of rank ≤ d.)
- At most d blocks are discarded, so ≥ s − d nonzero forms are kept; they live on
  disjoint coordinates, rank ≥ 3(s − d). Hence rank ≥ 3(s − d) − d = 3s − 4d. ✓
- Script K4: on 486 sets of height 4 the blocks were computed from the
  stabiliser of V_A² (507 blocks; d up to 5); every inequality of sections 2 and
  3 holds, and rank = 3s − 4d occurs in 235 cases. Script K7: 1,914 random systems
  of alternating forms on 1 to 5 blocks with a random subspace of codimension
  d ≤ 4: rank ≥ 3s − 4d always, with equality in 191.

## 4. The moment rank comparison

- Σ_W fgh = 0 at height four, so on V_W the pulled-back third moments of A and of B
  coincide (characteristic 2). Both restrictions are onto, so the flattening
  ranks on V_A and V_B are equal. ✓ (Exact: equal in all 486 cases.)
- On B (height 3) the constant 1 is in the radical: Σ_B gh = 0. So rank ≤ r_B − 1 and r_B ≥ 1 + 3s − 4d;
  also r_B ≥ 4. ✓
- max(4, 1 + 3s − 4d) ≥ 3 + s − 2d: for s ≤ 2d + 1 use 4; otherwise 1 + 3s − 4d − (3 + s − 2d) = 2(s − d − 1) ≥ 0. ✓
- H₂(W) ≥ 2r_A + 2d − s + 3 + s − 2d = 2r_A + 3 = 2r_W + 1. ✓
- Script K2: H₂ ≥ 2r + 1 on 486 sets of height 4 (equality in 88) and ≥ 2r + 4 on 189 sets
  of height 5 (equality in 43). The sets are XORs of up to four random flats
  and supports of random polynomials of degree ≤ R − h, R ≤ 9, |W| ≤ 160; heights were
  verified directly.

## 5. Weights and direction

- Hub (read): "must the average of p^wt(x) over W be at most ((1 + p)/2)^h?" An **upper**
  bound; known through h = 4 in its thread. The post's display is an upper
  bound on Σ p^|x| and the comparison is "≤ N·((1 + p)/2)^5". Directions agree. ✓
- H_j + H_(4−j) ≤ N by orthogonality (products have degree ≤ 4), so H₂ ≤ N/2, H₃ ≤ N − r, H₄ ≤ N − 1 and r + 2 ≤ N/4. ✓
- Points of weight ≤ j number at most H_j (their own monomials are triangular). ✓
- Σ p^|x| = (1 − p)·Σ_j p^j·#(weight ≤ j) ≤ 1 + (r − 1)(p + p⁴) + (N/2 − r)(p² + p³) + p⁵: recomputed, matches. ✓
- N·((1 + p)/2)^5 minus that equals a·u + b·v with a = N/32 − 1 ≥ 0, b = 5N/32 − r + 1, u = (1 − p²)(1 − p³), v = p(1 − p)²(1 + p) (the
  three coefficients sum to zero). u/v = 1/p + 1 + p ≥ 3 and 3a + b = N/4 − r − 2 ≥ 0, so the difference is
  ≥ v·(3a + b) ≥ 0. Equality at N = 32, r = 6, the subcube. ✓
- Script K6: on the 189 sets of height 5, all three statements for seven
  values of p.

## Script

`height.py`: K1 heights; K2 the claim; K3 the split; K4 blocks and pivot bound;
K5 moment ranks; K6 weights; K7 random block systems.
