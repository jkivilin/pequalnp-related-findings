# The sharp weighted bound at height six (working note)

Written 2026-12-12 23:00. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = GF(2) linear algebra and exact rational
arithmetic on small supports (`six.py`, under fate, built on project 208's
`height.py`); **read** = Mirandola–Zémor Theorem 3.3 and Lemma 2.10, read in project
208 (proofs not checked). The post's Lean file is not in the post and was not
seen or run. "mine" marks my own remarks. Unconditional.

## Verdict

**I found no gap.** Every step was re-derived, and each intermediate inequality
was tested exactly on 234 supports of height six. This is a paper-level check by
one reader; the exact tests cover a narrow family (see the limitation below).

| item | verdict |
|---|---|
| cubics: H₃ ≥ 3r (height 4), ≥ 3r + 8 (height 5); H₂ ≥ 2r + 8, H₃ ≥ 3r + 21 (height 6) | **correct** (proved; exact, all attained) |
| parity split: e ≥ 4s + 8, d ≥ r + 1 − s, Z = D·V_O ⊥ V_O³ | **correct** (proved; exact) |
| **the decomposition of Z**: block height five, dim Z ≥ r + d − m, o ≥ 4r + d + 7m, q ≥ dim Z | **correct** (proved; exact) |
| u, v; o ≥ 32 + 4u + 5v; o + e ≥ 64 + 8u + 5v | **correct** (proved by cases; exact) |
| **the two parity tails** and the three polynomial identities | **correct** (proved; identities verified with exact integer polynomial arithmetic) |
| all-odd and all-even cases | **correct** (proved; exact) |

## 1. Cubics

- Height 4: a block of V³ has height 4 (a cubic on the block, extended by zero,
  is in V³, and cubic sums vanish). On a block, V_i³ = V_i²·V_i is indecomposable, so Theorem 3.3
  gives H₃ ≥ H₂ + r_i − 1 ≥ (2r_i + 1) + r_i − 1 = 3r_i; summing, H₃ ≥ 3·Σ r_i ≥ 3r. ✓
- Height 5: with the minimum-word split, H₃(W) ≥ H₃(A) + H₂(B) (the kernel of restriction to A
  contains the word times V_W²), so ≥ 3(r − 1) + (2·5 + 1) = 3r + 8. ✓
- Height 6: H₂ ≥ (2(r − 1) + 4) + 6 = 2r + 8 and H₃ ≥ (3(r − 1) + 8) + (2·6 + 4) = 3r + 21. ✓

## 2. Parity split

- The parity is an affine form, so E and O have height ≥ 5 when both are nonempty;
  e ≥ 4s + 8 is r + 2 ≤ N/4 from the height-five proof. ✓
- D = affine functions on W vanishing on E, read on O: its dimension is r_W − s (restriction
  to E has rank s; the kernel is read faithfully on O), and r_W ≥ r + 1 because O lies in a
  proper hyperplane. The parity itself gives 1 ∈ D. ✓
- A word δ·f of Z (δ ∈ D, f affine) is a quadratic on W supported on O, so its sum against
  a cubic is a degree-5 sum over W: zero. Z ⊥ V_O³ and V_O ⊆ Z. ✓

## 3. The decomposition of Z (the step asked about)

- Z has full support (1 ∈ Z), so by Lemma 2.10 it is the direct sum of its
  projections on the blocks of its stabiliser, and the projection of every
  word of Z on a block is again in Z. This is the property used; it is the
  statement of the lemma, not an extra assumption. ✓
- **Block height five.** A monomial of degree ≤ 4 is a·c with a affine and c of degree ≤ 3.
  a|_O ∈ Z, its projection w on the block O_i is in Z, and Σ_(O_i) a·c = Σ_O w·c = 0 because Z ⊥ V_O³. ✓ As the post
  says, this does not multiply a block indicator by a quartic; it uses that
  the projected affine word is itself in Z.
- On a block Z_i = D_i·V_i is indecomposable: dim Z_i ≥ d_i + r_i − 1, and Σ d_i ≥ d, Σ r_i ≥ r: dim Z ≥ r + d − m. ✓
- Z_i ⊥ V_i³ on the block (extend by zero), so dim Z_i + H₃(O_i) ≤ |O_i|, and H₃(O_i) ≥ 3r_i + 8 at height five:
  o ≥ Σ (d_i + r_i − 1 + 3r_i + 8) ≥ d + 4r + 7m. ✓ Only orthogonality on each block is used, not a
  splitting of the cubics.
- q ≥ dim Z: a word of Z vanishing on all odd points of weight ≥ 5 lives on the points
  of weight ≤ 3, where cubics realise every function (triangularity); being
  orthogonal to all cubics it is zero. ✓

## 4. u and v

v = max(0, r + 1 − s − m), u = r − 6 − v. u ≥ 0 because s + m ≥ 7. q ≥ r + v from q ≥ max(r, r + d − m). For the sizes, with r = 6 + u + v:
- o ≥ 24 + 4u + 4v + d + 7m, and d + 7m ≥ 8 + v (if v = 0: d, m ≥ 1; if v > 0: d ≥ v + m). ✓
- o + e ≥ 64 + 8u + 5v reduces to d + 7m + 4s + 3v ≥ 4r + 8: if v = 0 then s ≥ r + 1 − m and the left side is ≥ 4r + 5 + 3m; if v > 0
  it is ≥ 4r + 4 + 4m. ✓ (The post gives no details here; both cases close.)

## 5. The tails

- Even part: at most one point of weight 0, at most e/2 of weight ≤ 2 (H₂ ≤ e/2), at most
  e − 1 of weight ≤ 4 (H₄ ≤ e − 1): sum ≤ 1 + p⁶ + (e − 2)·L. ✓
- Odd part: at most r points of weight 1 and exactly q of weight ≥ 5:
  sum ≤ r·p + (o − r − q)·p³ + q·p⁵, decreasing in q, so q may be replaced by r + v. ✓
- At e₀ = 32 + 4u, o₀ = 32 + 4u + 5v the total is (1 + p)⁶ + u·(p + 2p² + 2p³ + 2p⁴ + p⁵) + v·(p + 2p³ + 2p⁵): recomputed, matches; (1 + p)⁶ = 64Q. ✓
- Other sizes: with δ_o = o − o₀ ≥ 0 and δ_e = e − e₀ ≥ −δ_o, the change δ_e·(L − Q) + δ_o·(p³ − Q) is ≤ 0 because p³ ≤ L ≤ Q
  (for δ_e < 0 it is ≤ δ_o·(p³ − L)). ✓ So e need not reach 32 + 4u by itself.
- Identities (exact): 64·(8Q − (p + 2p² + 2p³ + 2p⁴ + p⁵)) = 8(1 − p)⁴(1 + p)²; 64·(5Q − (p + 2p³ + 2p⁵)) equals the displayed sum of
  nonnegative terms; 64Q − 1 − p⁶ − 62L = 2p(1 − p)²(3 − 2p + 3p²); L − p³ = p²(1 − p)²/2; 64(Q − L) = 1 + 6p − 17p² + 20p³ − 17p⁴ + 6p⁵ + p⁶ ≥ 0 on [0, 1] (zero at p = 1). ✓
- All odd: Z = V², so q ≥ H₂ ≥ 2r and o ≥ H₂ + H₃ ≥ 5r; the sum is ≤ r·(p + 2p³ + 2p⁵) + (o − 5r)·p³ ≤ o·Q. ✓ All even:
  e ≥ 64 and the third identity. ✓

## 6. Exact checks and their limitation

- Script S1–S5: 234 supports of height six (XORs of one to three random
  6-flats on 7 to 10 bits, |W| ≤ 200; 134 of mixed parity, 43 all odd, 57 all
  even), heights verified directly. Every inequality of sections 1 to 5 holds,
  including projection closure and block height five on each block, and the
  final inequality at 21 rational values of p in exact arithmetic. H₂ = 2r + 8 and
  H₃ = 3r + 21 are attained (136 cases each); the size bounds are attained in 69.
- **Limitation.** This family is narrow: Z had at most 2 blocks, and v > 0
  occurred once. Supports with many blocks or large v would need |W| well above
  200 and were not reached. The post reports 2,038 supports of its own, which
  I did not see.
- 160 supports of height 4 and 5: H₃ ≥ 3r and ≥ 3r + 8, with equality in 70.

## Script

`six.py`: S1 cubic bounds; S2 parity split; S3 the decomposition of Z; S4 u and v;
S5 tails; S6 identities.
