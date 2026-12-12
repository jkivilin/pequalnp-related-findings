# The full matrix-rank inequality and the monomial flag over every field (working note)

Written 2026-12-13 01:55. Nothing was posted. **proved** = every step re-derived here on
paper (not machine-checked); **exact** = `graded.py`, `flagall.py` (each
self-contained, `python3 -I` under fate, both passed on the first run) over
GF(2), GF(3), GF(5) and GF(10007) (a large prime standing in for characteristic
0); "mine" marks my own remarks. Unconditional.

## Verdict

**Both posts are correct. The question of project 222 is settled over every
field: a matrix of polynomials of degree ≤ ℓ − H on ℓ Boolean bits has Σ_z rank M(z) ≥ 2^H·rank M(0).**
The flag conjecture of project 225 is proved as well. I found no gap in any
step, for square or rectangular matrices; the argument never uses the shape.

| item | verdict |
|---|---|
| (1) zero grades give 2^H | **correct**: C(X) = rank X |
| (2) base case ℓ = 0: Δ_ab ≥ 0, C(M) ≤ 2^d·rank M | **correct** (proved; exact, 6000 cases) |
| (3) step: degree caps, rank D = rank A + rank B | **correct** (proved; exact) |
| (3) **the prefix inequality**, also rectangular | **correct** (proved; exact, 5000 random + 37,827 exhaustive GF(2) cases) |
| (3) averaging C(D) ≥ C(A); the induction | **correct** (proved; exact) |
| (4) the theorem, tested | holds in 1500 random graded cases; equality in 466; tight family exact |
| (5) section mean over any field | the missing hypothesis is now available; the compression itself not re-derived here (see section 5) |
| (7) the whole monomial flag (20352036) | **correct** (proved; exact, 2448 cases) |

## 1. Zero grades

r_X(a, b) = rank X for all a, b ≥ 0, and (Σ_(a≥0) 2^(−a−1))² = 1. With d = ℓ − H the claim is Σ_z rank M(z) ≥ 2^H·rank M(0). ✓

## 2. Base case

- **Δ_ab ≥ 0.** Let S_a ⊆ T_a be the spans of the columns of grade ≤ b − 1 and ≤ b, restricted to
  rows of grade ≤ a. Dropping the rows of grade a maps T_a onto T_(a−1) and S_a onto S_(a−1), hence T_a/S_a onto T_(a−1)/S_(a−1).
  So the gain from the column batch does not decrease with more rows. ✓
  No shape assumption.
- Prefix ranks are sums of the Δ, so C(M) = Σ Δ_ab·2^(−a−b) (two geometric tails). ✓
- A prefix with a + b < −d is zero, so Δ_ab ≠ 0 forces a + b ≥ −d and 2^(−a−b) ≤ 2^d. (For d ≥ 0 this is just 2^(−a−b) ≤ 1.) With Σ Δ_ab = rank M: C(M) ≤ 2^d·rank M. ✓

## 3. The step

- **Caps.** B − A is the coefficient of z_ℓ, of degree one less. Top-left A − B: cap d − 1 + p + q ✓.
  Top-right and bottom-left ±B: (d − 1) + p + q + 1 ✓. Bottom-right B: one to spare. A negative cap: d + p + q < 0 gives A = B = 0; d + p + q = 0 gives
  a constant entry, so A − B = 0. ✓
- **Pointwise rank.** Top rows minus bottom rows, then left columns plus
  right columns: diag(A, B). ✓ So Σ_y rank D(y) = Σ_z rank M(z).
- **Prefix inequality** (constant A, B of the same shape and grades, no
  other relation needed). The (a, b) prefix of D has top rows of grade ≤ a, bottom
  rows whose original grade is ≤ a − 1, left columns ≤ b, right columns of original
  grade ≤ b − 1. On (v, w) it gives (A′v + B′(w − v), π·B′(w − v)), exactly as the post says. ✓
  - First map (v, w) ↦ (A′v, B′(w − v)): its first component covers im A′ (dimension r_A(a,b)); with v = 0 its
    image contains 0 × B′(w), of dimension r_B(a, b−1). Rank ≥ r_A(a,b) + r_B(a,b−1). ✓
  - Second map (s, u) ↦ (s + u, π·u): kernel inside {(−u, u) : u ∈ im B′ ∩ ker π}, of dimension r_B(a,b) − r_B(a−1,b). ✓
  - Boundaries a = 0 (no bottom rows, π = 0) and b = 0 (no w) agree with the convention r = 0
    for a negative threshold. ✓
- **Averaging.** Σ_(a,b≥0) 2^(−a−b−2)·r_B(a, b−1) = C(B)/2 by shifting b, likewise for a. So C(D) ≥ C(A) + C(B)/2 + C(B)/2 − C(B) = C(A). ✓
- **Induction** on ℓ, for all d, grades and shapes at once: Σ_z rank M(z) = Σ_y rank D(y) ≥ 2^((ℓ−1)−(d−1))·C(D(0)) ≥ 2^(ℓ−d)·C(A(0)) = 2^(ℓ−d)·C(M(0)). ✓

## 4. Tests (`graded.py`)

- G1: base case on 6000 random graded rectangular matrices (shapes up to 5 × 5,
  grades ≤ 3, d from −5 to 2; dense, sparse, low rank): all hold; equality in 2924.
- G2: prefix inequality, rank D = rank A + rank B, C(D) ≥ C(A) on 5000 random pairs (B independent, equal
  to A, A plus rank one, zero, low rank, a multiple of A): all hold, and the
  prefix inequality is tight at some threshold in every case. Exhaustive
  over GF(2): all pairs of 2 × 2 matrices with all grade vectors in {0,1,2}⁴; for 2 × 3 and 3 × 2
  a random fifth of the pairs on a quarter of the grade vectors in {0,1}: 37,827
  cases, no violation.
- G3: 120 hill-climbing runs minimising C(D) − C(A): reaches 0, never negative.
- G4: the theorem on 1500 random graded rectangular M, ℓ ≤ 5: holds, equality in
  466. Conjugated diagonal products Π(1 − z_i) (zero grades): equality in all 200.
- G5: 56 annealing runs on the theorem's gap: never negative. This search
  is weak, as in project 222: no run ended at equality (smallest gap 2).
- G6: the exhaustive case of project 222 again (2 × 2 over GF(2), ℓ = 4, degree ≤ 2, M(0) = I;
  20,321,674 assignments covering every possible violation): minimum 8.

## 5. Consequences

- (mine) Flipping bits preserves the degree, so in fact Σ_z rank M(z) ≥ 2^H·max_z rank M(z).
- The partial results of projects 225, 226, 228 and 229 (2H, 2H + 2, 6H − 10, the
  scalar-moment case) are superseded.
- **Section mean** (20346547, arbitrary characteristic). The original question
  (20351023) reduces it to this inequality by the compression M(y) = Σ_z (−1)^|z|·f(y,z)·v_j(z)·v_j(z)ᵀ with the roles of
  the two variable groups exchanged. With that matrix (checked in project
  222: H = h − 2j, rank M(y) ≤ K_y, rank ≥ 2ρ − K_y) the theorem gives |W| ≥ Σ_y rank M(y) ≥ 2^(h−2j)·rank M(0), where rank M(0) is nearly
  the section size once j is above the mean mask weight. I did not have
  the text of 20346547 in this folder and did not re-derive the tensoring
  step that removes the loss; that part is as sketched in 20351023, not
  checked here.

## 6. The whole monomial flag (20352036)

Claim: for deg M ≤ ℓ − H, rank [z^S·M(z)]_(all z; |S| ≤ j) ≥ rank M(0)·Σ_(i≤j) C(H, i).
- **Weights.** f(p, q) = Σ_(i ≤ j−q) C(max(H − p − q, 0), i) on 0 ≤ p, q ≤ ℓ, zero outside. Below the diagonal (p + q < H) Pascal gives f(p,q) = f(p+1,q) + f(p,q+1);
  on or above it f = [q ≤ j].
  - c_ab ≥ 0: inside, below the diagonal, c_ab = f(a+1, b+1) ≥ 0; inside, on or above it, 0; on the edge a = ℓ it is [b ≤ j] − [b+1 ≤ j] ≥ 0 (H ≤ ℓ puts the
    edge above the diagonal); on the edge b = ℓ it is 0; the corner is f(ℓ,ℓ) ≥ 0. ✓
  - Bracket f(p+1,q) + f(p,q+1) − f(p,q): 0 below the diagonal, [q+1 ≤ j] ≥ 0 otherwise. ✓
  - Exact for all 0 ≤ H ≤ ℓ ≤ 9, 0 ≤ j ≤ ℓ (script F1).
- **Potential.** Φ(X) = Σ c_ab·r_X(a,b) = Σ f(p,q)·Δ^X_pq (summation by parts; f vanishes outside the square). Since c ≥ 0 the
  prefix inequality applies termwise, and regrouping on Δ^B ≥ 0 gives Φ(D) − Φ(A) ≥ Σ Δ^B_pq·(bracket) ≥ 0. B's
  grades before a step are ≤ ℓ − 1, so the bracket is only needed there. ✓
  (Exact: 2500 random graded pairs, script F2.)
- **Ends.** Start: zero grades, Φ = f(0,0)·rank M(0) = rank M(0)·Σ_(i≤j) C(H, i). End: after ℓ steps d = −H, entries of grade sum < H
  vanish, so only p + q ≥ H carries Δ, where f = [q ≤ j]: Φ = r(ℓ, j), the rank on all rows and
  the columns of grade ≤ j. ✓
- **Identification.** D = [[I, I], [0, I]]·diag(A, B)·[[I, 0], [−I, I]]. The final rank uses all rows, so the
  output changes can be undone; the tensor product of the input changes
  has entry (−1)^(|z|−|S|)·z^S. ✓ (Exact: the ℓ-fold doubled matrix has the same rank on
  columns of grade ≤ j as the flag matrix, 354 cases, script F4.)
- **Origin row.** For j < H, Σ_z (−1)^|z|·z^S·M(z) = 0 for all |S| ≤ j simultaneously (degree < ℓ), so the row
  block z = 0 is a combination of the others: this is the form with z ≠ 0
  conjectured in project 225. ✓ (Exact: 888 cases.) Injectivity of U_z gives
  the same bound for the monomial multiples of the stacked V_z. ✓
- Script F3: the bound holds in 2448 (M, j) cases (ℓ ≤ 4; dense, sparse, rank-one
  coefficients, tight family), equality in 1563. This is the same kind of
  data as the 900 cases of project 225 (regenerated here, since the
  scripts must be self-contained), now with all j up to ℓ.

## Scripts

`graded.py` (G1–G6), `flagall.py` (F1–F4). `exhaust.py`, `search.py` are the
coordinator's copies from project 222, unchanged and not used.
