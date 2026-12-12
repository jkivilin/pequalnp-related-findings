# The rank question for H = 2, 3 and in characteristic 2 via Clifford matrices (working note)

Written 2026-12-13 01:13. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here over prime fields
(`clifford.py`, under fate); "mine" marks my own remarks; **speculative** as marked.
Unconditional. This answers part of the question left open in project 222.

## Verdicts

| item | verdict |
|---|---|
| Σ_z rank M(z) ≥ 2H·rank M(0) over every field | **correct** (proved; construction built and tested exactly) |
| the full bound 2^H in characteristic 2 | **correct** (proved). So the question of project 222 is settled in characteristic 2 |
| 2(b + 1)·p^a in odd characteristic p, H − 1 = (p − 1)a + b | **correct** (proved) |
| H = 3: Σ rank ≥ 8·rank M(0) over every field | **correct** (proved; dim W ≥ 3rs exact on three parameter sets) |
| "block triangular rank ≥ sum of diagonal ranks" | **true** (proved) |
| the flag conjecture | **no violation** in 900 cases over GF(2), GF(3), GF(10007); equality is common; unproved |

## 1. Setup

With M(0) = I_r and degree ≤ ℓ − H, factor (−1)^(|z|+1)·M(z) = U_z·V_z for z ≠ 0 and concatenate. Since Σ_z (−1)^|z|·f(z)·M(z) = 0 whenever
deg f < H (total degree < ℓ): U·V = I_r (f = 1) and U·diag(f(z))·V = 0 for f(0) = 0, deg f < H. Tensoring with I_s extends this
entrywise to s × s matrix polynomials of degree < H vanishing at 0. ✓ (Exact,
C1: all monomials of degree 1..H − 1.)

## 2. The Clifford step

- Γ_i toggles i with the sign (−1)^(number of smaller elements): Γ_i² = I and Γ_i·Γ_j = −Γ_j·Γ_i (exact). In
  characteristic 2 they commute, and the cross terms still vanish because
  they come in pairs.
- D(z) = Σ t_i·z_i·Γ_i has D² = L(z)·I with L = Σ t_i²·z_i on the cube. For indeterminate t_i, L(z) ≠ 0 at every
  z ≠ 0, so D(z) is invertible there. ✓
- D^(2q) = L^q·I has multilinear degree ≤ q and D^(2q+1) = L^q·D degree ≤ q + 1; both vanish at 0. So all
  powers j = 1..2H − 2 have degree ≤ H − 1, and U·T^j·V = 0 for those j, with T acting by D(z) on
  the block of z. ✓

## 3. Independence

If Σ_(j<m) T^j·V·c_j = 0, applying U gives c_0 = 0 (U·V = I and U·T^j·V = 0 for 1 ≤ j < m); T is invertible, so divide by T and
repeat. Hence V, TV, …, T^(m−1)V have independent images of dimension r·s each, and
(Σ_(z≠0) r_z)·s ≥ m·r·s. With m = 2H − 1 and the origin: Σ rank ≥ 2H·r. ✓
- Script C2 (GF(10007), random t_i with L(z) ≠ 0 everywhere; ℓ = 3, 4; H = 2, 3;
  r = 1, 2): U·T^j·V = 0 exactly for j = 1..2H − 2, and rank [V, TV, …, T^(m−1)V] = m·r·s.

## 4. Characteristic p

L^(p^i) = Σ t_i^(2p^i)·z_i is linear on the cube, so deg L^q ≤ (digit sum of q in base p), and deg D^(2q+e) ≤ digitsum_p(q) + e.
- p = 2: digitsum₂(q) + e is the binary digit sum of j = 2q + e, which is ≤ H − 1 for all j ≤ 2^H − 2. So
  m = 2^H − 1 and Σ rank ≥ 2^H·r: **the full bound in characteristic 2.** ✓
- Odd p: the first q of digit sum H − 1 is (b + 1)·p^a − 1, so the first forbidden odd exponent
  is 2(b + 1)p^a − 1, before the first forbidden even one. Factor 2(b + 1)·p^a. ✓ (For p = 3, H = 3 this is 6, no
  gain over 2H; the next section covers H = 3.)
- Not tested by machine in characteristic 2 with indeterminates (that needs
  an extension field); the argument is elementary.

## 5. H = 3

With t_i = t^i over Laurent series and P_i = multiplication by z_i on the blocks:
- T·V and T²·V have images inside W = Σ_i im(P_i·V) (T = Σ t_i·P_i ⊗ Γ_i and T² = Σ t_i²·P_i) and are independent by
  section 3: 2rs dimensions.
- The stacked map Ψ = (U·P_j·T^(−1))_j kills both, because U·P_j·V = 0 and U·P_j·T·V = 0 (degree 2 < 3). ✓
- Ψ applied to the columns P_i·V·(I ⊗ t^i·Γ_i) has block (j, i) equal to Σ_z (U_z·V_z) ⊗ z_j·z_i·D(z)^(−1)·t^i·Γ_i. If k is the first index
  of z, D(z)^(−1) = t^(−k)·(Γ_k + O(t)), and z_i = 1 forces i ≥ k: every term is regular, the limit is 0 for
  i > k and z_j·I_s for i = k. So the constant matrix has block (j, i) = Σ_(first(z)=i) z_j·U_z·V_z ⊗ I_s, zero for j < i:
  lower block triangular, with diagonal blocks A_i ⊗ I_s, Σ A_i = U·V = I_r. ✓
- **Block triangular rank.** Choose in each diagonal block a nonsingular
  square submatrix of maximal size; the union of their rows and columns is a
  block triangular square matrix with nonsingular diagonal blocks, hence
  nonsingular. So rank ≥ Σ rank(diagonal blocks) ≥ r·s. ✓ A minor that is nonzero at t = 0
  is nonzero as a series.
- So Ψ has rank ≥ rs on W, and dim W ≥ 2rs + rs = 3rs. ✓ By the transposed argument the rows of
  the U·P_j span ≥ 3rs dimensions; they and the rows of U annihilate W (U·P_j·P_i·V = 0, U·P_i·V = 0), and the rows
  of U are independent of the others (evaluate on V). So the ambient
  dimension is ≥ 3rs + 3rs + rs, i.e. Σ_(z≠0) r_z ≥ 7r and Σ rank ≥ 8r. ✓
- Script C3 (GF(10007), t random): dim W = 48, 64, 128 against 3rs = 48, 48, 96,
  and Σ_(z≠0) r_z ≥ 7r, in the three parameter sets tried.

## 6. Where the question stands (mine)

| case | status |
|---|---|
| characteristic 2, every H | **proved** (this post): 2^H |
| every field, H ≤ 3 | **proved**: 2 (project 222), 4, 8 |
| every field, degree 1 | **proved** (multiplicity argument, project 222) |
| odd characteristic p, general H | 2(b + 1)p^a, between 2H and 2^H |
| characteristic 0, H ≥ 4 | 2H only (8 against 16 at H = 4) |

## 7. The flag conjecture

The span of the monomial multiples of V of degree ≤ j has the same dimension
as the column space of the matrix [z^S·M(z)] with rows (z ≠ 0, row index) and columns (S with |S| ≤ j,
column index): multiplying blockwise by U_z is injective. So the conjecture
reads: **rank [z^S·M(z)]_(z≠0, |S|≤j) ≥ r·Σ_(i≤j) C(H, i) for j < H**, with no factorisation and no auxiliary space.
At j = H − 1 it gives Σ_(z≠0) rank ≥ (2^H − 1)·r, the full bound.
- Script C4: 900 random and structured M (ℓ = 2..5, every H, r = 1, 2;
  GF(2), GF(3), GF(10007)), every j < H: no violation; equality in 1,691
  (case, j) pairs. For M = I·Π(1 − z_i) the two sides are equal for every j.
- **Speculative:** the reformulation suggests an induction on j with the
  same "apply U, peel off one layer" step, where the layer of degree j must
  contribute r·C(H, j) new dimensions modulo lower layers. Post 20351422 does this for
  j = 1, H = 3 with the Laurent limit. I did not find the general step.

## Script

`clifford.py`: C1 the factorisation identities; C2 Clifford matrices, powers
and independence; C3 the H = 3 space W; C4 the flag conjecture; C5 the bounds
on random instances.
