# A one-address cutoff for certifying circuit lower bounds (working note)

Written 2026-12-12 21:13. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here over small fields; **numeric** =
singular values in floating point, compared with an exact count (`cubic7.py`, under
fate); **light** = read through, found consistent; "mine" marks my own remarks.
Unconditional. The Cantor–Kaltofen reference was not fetched.

## Verdicts

| item | verdict |
|---|---|
| (1) the mixed-difference coefficients (A, B, C) | **correct** (recomputed by hand; exact over GF(2⁶) and GF(2⁸)) |
| (1) **the simultaneous affine-cut estimate** Σσ⁴ ≤ 17·2^(−R/3) | **correct** (proved; Σσ⁴ equals the exact character count in 15 random affine splits over GF(2⁸)..GF(2¹⁶)) |
| (2) **the slot budget** and the independence of every ≤ q columns | **correct** (proved; the pairing lemma exact on 2,079 tables) |
| (3) the gate count | **light**: consistent |
| (4) the cover inequality | **correct** (proved) |
| (4) one cell with q + 1 addresses | **correct** (proved) |
| (5) the adaptive version | **unchanged** (proved): the path against T is a fixed list of ≤ q addresses |

## 1. The cubic characters

- **Fourth moment.** For the sign matrix G of g in a split, normalised by 2^(−R/2):
  Σσ⁴ = tr((GGᵀ)²) = E[g(z)·g(z+u)·g(z+v)·g(z+u+v)] with z uniform on the field and u, v uniform on the two
  complementary direction spaces (dimensions a + b = R). ✓
- **Coefficients.** z⁷ = z·z²·z⁴ and each factor is additive, so the mixed second difference is the
  sum over the placements of z, u, v in the three factors that use both u and v. With z
  placed once: z·(u²v⁴ + u⁴v²) + z²·(u·v⁴ + u⁴·v) + z⁴·(u·v² + u²·v); without z: a constant. So
  (A, B, C) = α·(u²v⁴ + u⁴v², uv⁴ + u⁴v, uv² + u²v), as in the post. ✓
- **Trace.** Tr(A·z) = Tr(A⁴·z⁴) and Tr(B·z²) = Tr(B²·z⁴), so the nonconstant part is Tr(K·z⁴) with K = A⁴ + B² + C, and the
  average over z is 0 unless K = 0.
- **Count.** K = α⁴(u⁸v¹⁶ + u¹⁶v⁸) + α²(u²v⁸ + u⁸v²) + α(u·v² + u²·v): for u ≠ 0 a polynomial of degree 16 in v with leading
  coefficient α⁴u⁸. So Pr[K = 0] ≤ 2^(−a) + 16·2^(−b) ≤ 17·2^(−R/3) when a, b ≥ R/3. ✓
- Script C1 (exact): over GF(2⁶) (all u) and GF(2⁸) (24 values of u), three values of α:
  the identity holds for every z; for u ≠ 0 the number of roots v is at most 16, and
  16 is attained.
- Script C2: random invertible affine splits over GF(2⁸), GF(2¹⁰), GF(2¹²), GF(2¹⁴),
  GF(2¹⁶), three each, with a and b between R/3 and 2R/3. Σσ⁴ from the singular values
  agrees with the exact count E[1_(K=0)·sign] to 10⁻⁸ and is below 2^(−a) + 16·2^(−b); for example
  0.0079 at (a, b) = (8, 8) against 0.066. (17·2^(−R/3) itself exceeds 1 until R = 13, so the
  per-split form is the informative one at these sizes.)

## 2. Columns and slots

- **Budget.** First group: ⌈3q/4⌉ slots of B ≈ 128k..256k coordinates. Later groups for
  D = 2k, 4k, …: ⌈4q/D⌉ + 64k slots each, in all ≤ 4q/k + O(k·log q) slots, which is below q/4. Rows:
  Θ(qk) from the first group, O(q) per later group (O(q·log q) = o(qk) in all) and O(k·q) from
  the 64k terms. So R = Θ(qk) and R < 2^k. ✓ (Script C4: R ≤ about 300 to 1,400·qk for
  k = 64..1024.)
- **Independence of choices.** A uniform polynomial of degree < D takes independent
  uniform values at ℓ ≤ D points, and slots use independent polynomials. For ℓ ≤ k the
  first group gives m·ℓ ≥ 3q/2 choices; for D/2 < ℓ ≤ D the group of D gives m·ℓ > 2q. ✓
- **Pairing.** A dependence among ≤ q columns with ℓ ≥ 2 non-identity ones needs their XOR
  to have weight < q. In a slot the XOR weight is the number of coordinates chosen
  an odd number of times, so pairing equal choices leaves fewer than q unmatched in
  the group: at least (m·ℓ − q)/2 ≥ m·ℓ/6 disjoint coinciding pairs. ✓ (Script C3.)
- **Probability.** At most C(m·C(ℓ, 2), j) systems of j disjoint pairs, each with probability
  B^(−j): ≤ (e·m·ℓ²/(2j·B))^j ≤ (3eℓ/B)^j ≤ 2^(−3j) ≤ 2^(−mℓ/2) since B ≥ 128ℓ and 3e/128 < 1/8. With m ≥ 64k the union
  over 2^(kℓ) column sets and all ℓ is tiny. A single non-identity column has weight
  q, so it cannot be cancelled by fewer than q identity columns. ✓

## 3. Gates (light)

Powers of x up to 2q, slot polynomials as linear forms, one-hot decoding and column
selection: o(s). z⁷ by two multiplications in GF(2^R) and the inner product: O(R·polylog R),
with R = Θ(s/k²). Consistent with a total below s.

## 4. Conclusion

- **Characters.** The XOR of f_z over a nonempty set of ≤ q addresses is ⟨ΣV_x, z⁷⟩ = Tr(α·z⁷) with α ≠ 0, by
  independence of the columns and nondegeneracy of the trace form. ✓
- **Correlation.** For a cell of mass μ whose indicator has rank L in its split,
  |E[1_S·g]| ≤ √μ·(Σ_(i≤L) σ_i²)^(1/2) ≤ √μ·(L·Σσ⁴)^(1/4). ✓
- **Cover.** A valid cell has no member agreeing with T on its list, so the product of
  the (1 ± character)/2 tests has mean 0 on it; the constant term μ is cancelled by
  at most 2^q − 1 correlations: μ ≤ (2^q − 1)²·√(17·L)·2^(−R/6). Summing over a cover: Σ√L_i ≥ 2^(R/6)/(√17·(2^q − 1)²). ✓
  With L_i ≤ 2^(R/4) that is at least 2^(R/24 − 2q − 2.1) cells, exponential in R since R = Θ(qk).
- **One cell.** If T(x) = ⟨V_x, T on the first R addresses⟩ held for every non-identity x, the column
  circuit with those R bits hardwired would compute T within size s. Otherwise
  some x* violates it, and no slice member can agree with T on x* and on the q
  identity addresses in the support of V_x*, because f_z(x*) is the XOR of f_z on those. So
  the whole slice is one valid cell with q + 1 addresses. ✓
- **Adaptive rule.** Following the rule with T's answers gives a fixed list of at most
  q addresses, and a cell is valid only if every member disagrees with T somewhere
  on it. Same bound. ✓

## 5. Remark (mine)

The cutoff between q and q + 1 addresses is exact for this slice: q addresses with
low-rank cells need exponentially many cells, q + 1 addresses need one. As the post
says, this is about one cover format on one slice; it shows the format must be
allowed lists longer than q or use of gate structure, and says nothing about
general verifiers.

## Script

`cubic7.py`: C1 mixed difference; C2 fourth moment in random splits; C3 pairing lemma;
C4 numbers. Field moduli are found by a Rabin-type search; the script asserts that
squaring is a bijection and the trace is balanced.
