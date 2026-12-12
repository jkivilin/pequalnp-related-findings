# The (6H − 10) rank bound and the rank of R on W (working note)

Written 2026-12-13 01:26. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = built and computed here over GF(10007)
with random Clifford coefficients (`six_h.py`, `six_h2.py`, under fate);
**observed** = holds in every exact run, not proved; "mine" marks my own remarks.
Builds on projects 225 and 226. Unconditional.

## Verdicts

| item | verdict |
|---|---|
| rank of R on W ≥ 2rs | **correct** (proved) |
| R kills T^q·W for 1 ≤ q ≤ 2H − 6 | **correct** (proved; in fact up to q = 2H − 5, which does not help the count) |
| **the increment argument**, dim K_m ≥ dim K_(m−1) + 2rs | **correct** (proved; exact) |
| dim K_(2H−6) ≥ (5H − 12)·rs; annihilator of rank ≥ (H + 1)·rs | **correct** (proved; exact) |
| Σ_z rank M(z) ≥ (6H − 10)·rank M(0), H ≥ 3, every field | **correct**: 8 at H = 3, 14 at H = 4 |
| **their question: does R reach rank 3rs on W at H = 4?** | **observed yes, in all 15 instances**, including degenerate and tight ones: rank = dim W − rs exactly, the kernel being T²·V. Not proved. If proved it gives 16r at H = 4 |

## 1. The argument

- **Rank ≥ 2rs.** T·V ⊆ W (T = Σ t_i·P_i ⊗ Γ_i). On im(T·V) the top row U·T^(−1) is U·V = I and the lower rows U·P_j·T^(−1) are U·P_j·V = 0. The lower
  rows have rank ≥ rs on W (project 225, the first-coordinate limit), so they
  are injective on some W₂ ⊆ W of dimension rs. A vector w₁ + w₂ with w₁ ∈ im(T·V), w₂ ∈ W₂ killed by R has w₂ = 0
  (lower rows) and then w₁ = 0 (top row). So R is injective on a 2rs-dimensional
  subspace of W. ✓
- **Vanishing.** R·T^q·P_i·V has blocks U·T^(q−1)·P_i·V and U·P_j·T^(q−1)·P_i·V, i.e. moments of z_i·D^(q−1) and z_j·z_i·D^(q−1). These vanish at
  0 and have degree ≤ 2 + ⌈(q−1)/2⌉, which is ≤ H − 1 for q ≤ 2H − 5. ✓ (The post says 2H − 6; the
  exact runs show vanishing through 2H − 5.)
- **Increment.** K_m = W + T·K_(m−1), and R kills T·K_(m−1) = T·W + … + T^m·W for m ≤ 2H − 6. So R(K_m) = R(W) has dimension
  ≥ 2rs while R(T·K_(m−1)) = 0: dim K_m ≥ dim T·K_(m−1) + 2rs = dim K_(m−1) + 2rs. ✓
- **Count.** dim K_(2H−6) ≥ H·rs + 2(2H − 6)·rs = (5H − 12)·rs. The rows of U and of all U·P_j annihilate it (degrees
  ≤ 1 + ⌈q/2⌉ and 2 + ⌈q/2⌉ ≤ H − 1 for q ≤ 2H − 6) and have rank ≥ (H + 1)·rs (transposed flag estimate; the rows of U are
  independent of the others by evaluation on V). Total (6H − 11)·rs away from the
  origin. ✓
- Script `six_h.py` (H = 3, 4; ℓ = 3, 4, 5; r = 1, 2; random M and the constant
  M = I): every dimension claim above holds exactly.

## 2. The rank of R on W (their question)

| instance | dim W | rank of R on W | lower rows alone | dims of K_0, K_1, K_2 | K + annihilator | Σ_(z≠0) r_z |
|---|---|---|---|---|---|---|
| M = I, ℓ = H = 4 | 4 | **3** | 2 | 4, 7, 10 | 15 | 15 |
| products Π(1 − z_i), ℓ = 5, 6, H = 4 | 4 | **3** | 2 | 4, 7, 10 | 15 | 15 |
| random, sparse and rank-one-coefficient M, ℓ = 5, H = 4 | 5 | **4** | 3 | 5, 9, 13 | 19 | 31 |
| M = I, ℓ = H = 5 | 5 | 4 | 3 | 5, 9, 13, 17, 21 | 27 | 31 |

(All in units of rs; 15 instances in all, r = 1, 2.)
- **Observed:** in every instance rank(R on W) = dim W − rs, and the kernel is exactly im(T²·V) (which
  lies in W and is killed by R, both checked). The lower rows alone have
  rank dim W − 2rs, with kernel im(T·V) + im(T²·V).
- **If this is proved** (even just rank ≥ (H − 1)·rs, which follows from it and dim W ≥ H·rs), each
  increment is ≥ (H − 1)·rs, and the same count gives
  **Σ_z rank M(z) ≥ (2H² − 6H + 8)·rank M(0)**: 8 at H = 3, **16 at H = 4** (the full bound), 28 at H = 5
  (against 32), 44 at H = 6 (against 64). In the tight examples at H = 4 the
  count is exact: 10 + 5 = 15.
- **At H = 5 the method stops short even with the observed ranks**: the tight
  example M = I gives 21 + 6 = 27 < 31. More annihilating rows (second level of U)
  would be needed there.

## 3. Towards a proof (mine; not completed)

Write w = Σ_i P_i·V·c_i ∈ W and C(z) = Σ_(i∈z) c_i (linear in z, zero at 0). Then R·w = 0 says that the vector function
G(z) = (I ⊗ D(z))·C(z)/L(z) satisfies Σ_(z≠0) (−1)^|z|·M(z)·G(z) = 0 and Σ_(z≠0) (−1)^|z|·z_j·M(z)·G(z) = 0 for all j. The known solutions are C = L·c′,
for which G = D·c′ is a polynomial of degree 1. The claim is that there are no
others: a function of the special rational form D·C/L that passes the
moments of degree ≤ 1 against M must be polynomial. For M = I on an H-cube
the conditions say that G, suitably extended to 0, has degree ≤ H − 2.
- The specialisation t_i = t^i of project 225 certifies only rs for the lower
  rows. With rapidly growing exponents the leading terms of the lower block
  are Σ_(z∋1,i,j) U_z·V_z ⊗ Γ_1·Γ_i, which vanish by the moment identity once H ≥ 4; so a second-order
  expansion is needed. I did not carry it out.

## Scripts

`six_h.py`: the construction and all dimension claims (S1–S4). `six_h2.py`:
degenerate and larger instances for the rank of R on W. (`clifford.py` and
`flag1.py` are copies from projects 225 and 226, unchanged.)
