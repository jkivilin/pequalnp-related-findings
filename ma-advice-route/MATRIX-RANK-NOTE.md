# Matrix-rank question and the projection estimate over arbitrary fields (working note)

Written 2026-12-13 00:49. Nothing was posted. Status words: **proved** = argument re-derived or
found here (paper, not machine-checked); **exact** = computed here in exact
arithmetic (`proj2.py`, `exhaust.py`, under fate); **searched** = randomized search
(`search.py`), which proves nothing; **from memory** = a literature fact not looked
up; "mine" marks my own remarks. Unconditional.

## Verdicts

| item | verdict |
|---|---|
| **the question**: Σ_z rank M(z) ≥ 2^H·rank M(0) for degree ≤ ℓ − H | **open**. No counterexample found; proved here in three families; proved in general only with a loss |
| H = 1, every degree, every field | **true** (proved, mine): the alternating sum |
| degree 1, every H, every field | **true** (their multiplicity argument, re-derived; the multiplicity bound from memory) |
| smallest uncovered case: 2 × 2 over GF(2), ℓ = 4, degree 2 | **true** (exact, exhaustive: minimum 8 = bound) |
| in general | **proved with a loss** (mine): Σ_z rank M(z) ≥ (2/3)^(D+H−2)·2^H·rank M(0), D = ℓ − H |
| (a) the matrix mean bound 2·Σ r_y|y| ≥ H·Σ r_y and its factorial bound | **correct** (proved; exact on 413 cases) |
| (a) the binning step and the projection estimate | **correct** (proved; exact on 437 cases, equality occurs) |

## 1. The question

**Reductions (proved).** Replacing M by P·M·Q with generic r × n and n × r matrices
(over an extension field; ranks do not change) one may assume M is r × r with
M(0) invertible. Translating the base point, the claim is equivalent to
Σ_z rank M(z) ≥ 2^(ℓ−D)·max_z rank M(z) for every M of degree ≤ D: "the average rank is at least 2^(−D)
times the largest rank". For 1 × 1 this is the classical count of nonzeros.

**H = 1 (proved, mine).** Degree ≤ ℓ − 1 means Σ_z (−1)^|z|·M(z) = 0. So M(0) is a signed sum of the other
values and rank M(0) ≤ Σ_(z≠0) rank M(z). Any field.

**Degree 1 (re-derived).** Take an r × r minor g that is nonzero at 0; deg g ≤ r. If the
submatrix has corank c at z, every term of the expansion of g around z uses
at least c first-order entries, so g vanishes to order ≥ c there. With the
multiplicity form of the Schwartz–Zippel bound on the cube, Σ_z mult_z(g) ≤ deg g·2^(ℓ−1) (from memory:
Dvir–Kopparty–Saraf–Sudan), Σ_z rank M(z) ≥ r·2^ℓ − r·2^(ℓ−1) = 2^(ℓ−1)·r. ✓ For degree D the same gives r·2^ℓ·(1 − D/2):
nothing for D ≥ 2, as the post says.

**A lossy induction (proved, mine).** Write M = A + z₁·B, with A of degree ≤ D and B of
degree ≤ D − 1 on ℓ − 1 bits. Pointwise rank A + rank(A + B) ≥ rank B. Let r = max rank on the face z₁ = 0 (the
larger face) and r′ on the other; at the point where A has rank r, rank B ≥ r − r′. With
κ the constants already known for (ℓ − 1, D − 1) and (ℓ − 1, D): Σ rank M ≥ 2^(ℓ−D)·max(κ·(r − r′), κ·(r + r′)/2) ≥ (2/3)·κ·2^(ℓ−D)·r. Base cases D ≤ 1 and
H ≤ 1 have κ = 1, so κ(ℓ, D) ≥ (2/3)^(D+H−2). The loss comes from taking the maximum of two
bounds that cannot be added; I did not find an invariant that removes it.

**What the rank inequalities alone allow (mine).** For ℓ = 4, D = 2 over GF(2) the
linear relations among the 16 values are the sums over affine hyperplanes.
Using only "one value's rank is at most the sum of the others in a
relation", a fractional assignment with total 3.14·r satisfies every such
constraint. It is not realisable (it would need 15 biorthogonal pairs in
dimension 7), but it shows that a proof must use more than subadditivity of
rank on single relations.

**Searches.**
- `exhaust.py` (exact): 2 × 2 over GF(2), ℓ = 4, degree ≤ 2, M(0) = I. A violation needs at
  most 5 units of rank on the 10 points of weight 1 and 2; all 185,225,524
  assignments with at most 6 were enumerated. Smallest total 8 = 2^H·r. So the
  claim holds in the smallest case not covered by a proof.
- `proj2.py` R3 (exact): 1,084 random matrix polynomials (ℓ = 2..5, every
  degree, sizes 1 to 3, GF(2), GF(3), GF(5), Q): Σ rank ≥ 2^(ℓ−D)·(largest rank) always;
  equality in 260.
- `search.py` (searched): simulated annealing over the coefficients for (ℓ, D)
  from (3, 2) to (6, 3), sizes 2 and 3, GF(2), GF(3), GF(5): no violation. This
  search is weak: for 3 × 3 it did not even reach the diagonal examples that
  attain the bound, so it is not evidence of much.

**Assessment (mine).** I expect the inequality to be true (every structured
family I tried attains exactly 2^H·r and none goes below), but I have neither
a proof nor a counterexample outside the three families above. For the
intended use (the section mean argument in any characteristic) the lossy
version is not enough, since the loss is exponential in D + H.

## 2. The matrix mean bound

Factor M(y) = U_y·V_y through r_y dimensions and let 𝒲 = ⊕_y K^(r_y), of dimension N = Σ r_y.
- The vectors (y^S·e_iᵀU_y)_y span 𝒲 (every function of y is a polynomial and U_y has full
  column rank), and so do the (y^T·V_y·e_j)_y.
- The elements of degree ≤ t, restricted to the y of weight ≤ t, already give
  everything there (own-monomial triangularity), so a greedy basis by degree
  has total degree ≤ Σ r_y·|y|, on both sides.
- The pairing Σ_y (−1)^|y|·α_y·β_y is nondegenerate on 𝒲, and on the two generators it is
  Σ_y (−1)^|y|·y^(S∪T)·M_ij(y), zero when |S| + |T| < H.
- A nonzero term of the determinant of the Gram matrix between the two bases
  pairs degrees summing to ≥ H: 2·Σ r_y|y| ≥ H·N. ✓ Any field.
- Sections y_J = 0 have deficit H − |J|, so as in project 219: Σ_y r_y·p^|y| ≤ N·p^(H−m)·q^(2m−H). ✓
- Script R1: 413 random matrix polynomials over GF(2), GF(3), Q.

## 3. Binning and the projection estimate

- The entry (S, T) of M(y) = Σ_z (−1)^|z|·f(y, z)·v_j(z)·v_j(z)ᵀ extracts the terms of f·z^(S∪T) of full z-degree, so
  its y-degree is ≤ (m + ℓ − h) − (ℓ − 2j) = m − (h − 2j): H = h − 2j. ✓
- M(y) = Vᵀ·D·V with V the K_y × (monomials) evaluation matrix on the fibre and D invertible:
  rank ≤ K_y, and by Sylvester rank ≥ 2ρ − K_y with ρ the number of greedy masks of size ≤ j.
- The greedy masks form a downset of size K_y < 2^(a+1), whose enumerator at s ≥ 1 is ≤ K_y^(log₂(1+s)) (project
  211 A). So the masks above j = ⌈(a + 1)/2 + 2·√(ℓ+1)⌉ number at most 2^(a+1)·e^(−8) < K_y/4, ρ ≥ 3K_y/4, rank ≥ K_y/2. ✓
- With K_y^u ≤ K_y·(p/q)^a in the bin: Σ_bin K_y^u·p^|y| ≤ 2·|W|·p^(h−m)·q^(2m−h)·(q/p)^(2j−a), and 2j − a = O(√ℓ), q/p ≤ 2. Summing ℓ + 1 bins and
  taking tensor powers removes the factor (ℓ + 1)·2^(O(√ℓ)). ✓
- Consistency: with no z the estimate is project 219's tail bound; with no y
  it says |W| ≥ 2^h. Script R2: 437 random polynomials over GF(2), GF(3), Q with
  coordinate projections, p ∈ {1/3, 1/2, 3/4, 1}: never violated, equality occurs.

## Scripts

`search.py` (annealing), `exhaust.py` (the exhaustive case), `proj2.py` (R1 mean
bound, R2 projection estimate, R3 random instances of the question).
