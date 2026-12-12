# The first level of the flag bound, and a (2H + 2) rank bound over every field (working note)

Written 2026-12-13 01:17. Nothing was posted. Status words: **proved** = argument re-derived or
found here (paper, not machine-checked); **exact** = built and computed here over
GF(2), GF(3) and GF(10007) (`flag1.py`, under fate); **tested** = no violation in
the exact runs, not proved; "mine" marks my own remarks. Unconditional.

## Verdicts

| item | verdict |
|---|---|
| dim Σ_i im(P_i·V) ≥ Σ_i dim B_i (triangular) | **correct** (proved; exact) |
| **a projection onto B_i compatible with the whole flag always exists** | **yes** (proved; built explicitly in every test) |
| the flag update D′_j = D_j + (D_(j−1) ∩ B_i) and **the telescoping** | **correct** (proved; exact at every step) |
| D_H is the whole space; Σ_i dim B_i ≥ H·r | **correct** (proved; exact) |
| H = 3 without Clifford matrices | **correct**: 3r + 3r + r + r |
| consequence (mine) | **Σ_z rank M(z) ≥ (2H + 2)·rank M(0) for every H ≥ 3, every field** (proved; exact on 83 cases) |
| higher levels by charging the first j active indices | two natural level-j statements **hold in all tests**; I could not prove them, and they do not by themselves give the flag conjecture |

## 1. The triangular inequality

In the concatenation [P_1·V | … | P_ℓ·V] a row from a point z with first 1 at i is zero in the
blocks before i and equals the row of V_z in block i. Choosing rows whose i-th
blocks form a basis of B_i, for each i, gives a block triangular independent
family. ✓

## 2. The product

Q(z) = Π_(i=1..ℓ) (I − z_i·A_i), with A_i acting on row vectors as a projection onto B_i. Q(0) = I. For z with first 1 at
k, a row v of V_z lies in B_k: the factors before k are the identity (z_i = 0) and the
factor k gives v·(I − A_k) = 0. So V_z·Q(z) = 0 for every z ≠ 0. ✓ (Exact.)

## 3. Existence of the compatible projection

Let F^r = D_0 ⊇ D_1 ⊇ … ⊇ D_m be the flag and B a subspace. For j = m down to 0 choose E_j ⊆ D_j with
D_j = (D_(j+1) + (D_j ∩ B)) ⊕ E_j. Put K = ⊕_j E_j.
- By downward induction D_j = (D_j ∩ B) + (E_j ⊕ E_(j+1) ⊕ …).
- dim E_j = dim D_j − dim D_(j+1) − dim(D_j ∩ B) + dim(D_(j+1) ∩ B), because D_(j+1) ∩ (D_j ∩ B) = D_(j+1) ∩ B. Summing, dim K = r − dim B.
- So F^r = B ⊕ K, and the projection onto B along K maps each D_j into D_j ∩ B, hence onto it
  (it fixes D_j ∩ B).
This works for any chain and any subspace (a chain together with one subspace
generates a distributive lattice). ✓ Script F2 builds exactly this basis at
every step and checks D_j·A = D_j ∩ B.

## 4. Flag update and telescoping

The partial product is Σ_S c_S·z^S over subsets of the variables used so far.
Multiplying by I − z_i·A_i with a fresh variable keeps every c_S and adds −c_S·A_i at S ∪ {i}. So the
rows of coefficients of degree ≥ j become D_j + D_(j−1)·A_i = D_j + (D_(j−1) ∩ B_i). ✓ Since D_j ⊆ D_(j−1):
dim D′_j = dim D_j + dim(D_(j−1) ∩ B_i) − dim(D_j ∩ B_i), and summing over j ≥ 1 the last two terms telescope to dim(D_0 ∩ B_i) = dim B_i. ✓
The potential Σ_(j≥1) dim D_j starts at 0 and ends at Σ_i dim B_i. (Exact at every step.)

## 5. The end

If D_H were not everything, some column c ≠ 0 is killed by all coefficients of
degree ≥ H, so Q(z)·c has degree < H and value c at 0. The moment identities give
Σ_(z≠0) U_z·V_z·Q(z)·c = c (the constant part through U·V = I, the rest through U·diag(f)·V = 0 componentwise), but every
term is 0. So D_1 ⊇ … ⊇ D_H = F^r, each of dimension r, and Σ_i dim B_i ≥ H·r. ✓ The ambient space is the
row space F^r, as the brief guesses.
- Script F1–F2: 260 random M (ℓ = 2..5, every H, r = 1..3, three fields):
  every step above; Σ dim B_i = H·r exactly in 99 cases, so the lemma is tight.

## 6. Consequences

- **H = 3:** W = Σ im(P_i·V) has dimension ≥ 3r, the rows of the U·P_j span ≥ 3r by the transposed
  lemma, and with the r rows of U they annihilate W: Σ_(z≠0) r_z ≥ 7r, total ≥ 8r. ✓
- **Every H ≥ 3 (mine, proved).** The same count works whenever U·P_j·P_i·V = 0, i.e. 2 < H:
  Σ_(z≠0) r_z ≥ H·r + (H·r + r), so **Σ_z rank M(z) ≥ (2H + 2)·rank M(0)**, against 2H from the
  Clifford argument. At H = 4 this is 10 (the target is 16). Script F3.
- **General principle (mine, proved).** For j + k < H the rows U·P_T with 1 ≤ |T| ≤ k annihilate
  the columns P_S·V with 1 ≤ |S| ≤ j, and the rows of U (resp. columns of V) are independent of them.
  So Σ_(z≠0) r_z ≥ dim(levels 0..j of V) + dim(levels 0..k of U) − r. With the flag conjecture at levels j and H − 1 − j
  this is (2^H − 1)·r: the conjecture is needed only up to level ⌈(H − 1)/2⌉, on both sides.

## 7. Higher levels (mine)

Let B_S be the row span of the V_z whose first j ones are exactly S.
- **Proved (triangular):** the pure level j, Σ_(|S|=j) im(P_S·V), has dimension ≥ Σ_(|S|=j) dim B_S: order
  the j-sets lexicographically; a row from z vanishes in every block before
  its own first-j set.
- **Tested, not proved:**
  (a) Σ_(|S|=j) dim B_S ≥ C(H, j)·r, and hence (b) dim of the pure level j ≥ C(H, j)·r, for every 1 ≤ j ≤ H. No violation in
  the 260 runs (script F4), and equality for M = I·Π(1 − z_i). This is the natural "charge
  the first j active indices" statement.
- **Why the obvious proof fails.** For a fixed (j − 1)-set S′ the points whose first
  j − 1 ones are S′ form a subcube on the coordinates after max S′, and the B_(S′∪{b}) are
  the first-level spaces of M on that subcube. The first-level lemma there
  gives Σ_b dim B_(S′∪{b}) ≥ (H − max S′)·rank M(1_(S′)). Both factors can be far too small: the deficit
  drops with max S′, and the rank at 1_(S′) can be 0. So a direct recursion does not
  give C(H, j)·r. A product Π(I − z^S·A_S) kills all points of weight ≥ j but leaves the lighter
  ones, so the moment identity no longer yields a contradiction.
- **What (b) would give even if proved.** The pure levels need not be
  independent of each other ("low-weight points contribute at every larger
  level", as the post says), so (b) does not imply the flag conjecture. Used
  alone at level 2 with level 1 on the other side it would give
  Σ_z rank ≥ (C(H, 2) + H + 2)·r for H ≥ 4, i.e. 12 at H = 4.
- The flag conjecture itself (all levels ≤ j together) again had no
  violation.

## Script

`flag1.py`: F1 triangular inequality; F2 the construction step by step; F3 the
(2H + 2) bound; F4 the higher-level statements. (`clifford.py` is the copy from
project 225 and was not changed.)
