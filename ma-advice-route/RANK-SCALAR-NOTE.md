# The R rank bound for scalars and a kernel counterexample (working note)

Written 2026-12-13 01:34. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here over GF(10009), a large
prime field standing in for characteristic 0, or with exact fractions
(`scalar.py`, self-contained, run with `python3 -I` under fate); **observed** =
holds in every exact run, not proved; "mine" marks my own remarks. Unconditional.

## Verdicts

| item | verdict |
|---|---|
| (a) the counterexample to my observed kernel equality | **correct** (exact): the kernel of R on W is 3s for two disjoint components, not s. My observation in project 228 was wrong as a general statement |
| what survives of the observation | rank(R on W) ≥ (H − 1)·rs still holds in the counterexample and in all 126 further matrix examples |
| (b) rank of the lower rows ≥ (m − 2)·s·rank(A_0) for a minimal moment A_0 | **correct in characteristic 0** (proved; the specialised block exact for m = 3..6) |
| consequence: rank(R on W) ≥ (H − 1)·rs when some minimal moment has full rank | **correct** (proved); in particular for every scalar with H ≥ 3 |
| the case where every minimal moment is singular | **open**; the target rank held in every example I built |

## 1. The counterexample

M = (1_A + 1_B)/2 with 1_A the indicator of {z supported in A}, |A| = |B| = H disjoint, on 2H bits: degree H = ℓ − H, M(0) = 1,
and away from 0 the two supports are disjoint. For one component, the vector
(L_A(z)·V_z)_z with L_A = Σ_(i∈A) t_i²·z_i lies in W and equals T²·V on that component and 0 on the other;
R kills it because the component's own alternating identities hold up to
degree H − 1. So the kernel contains two copies. ✓
- Script A3 (exact; a compact Clifford representation of dimension 2^(ℓ/2)):

| H | ℓ | Σ_(z≠0) r_z | dim W | rank of R on W | kernel | (H − 1)·s |
|---|---|---|---|---|---|---|
| 3 | 6 | 14 | 6s | 3s | **3s** | 2s |
| 4 | 8 | 30 | 8s | 5s | **3s** | 3s |

  The kernel is 3s, even larger than the 2s the post exhibits. The rank still
  reaches (H − 1)·s, and these examples are far from tight anyway (Σ_(z≠0) r_z = 2(2^H − 1)).
- So the statement in my project-228 report, "the kernel is exactly im(T²·V)", is
  false in general. It was labelled as observed, and it does hold in the 126
  examples of section 3, but it should not be used. The weaker statement
  rank ≥ (H − 1)·rs is the one that matters for the count.

## 2. The positive result

Let μ_z = U_z·V_z = (−1)^(|z|+1)·M(z) and S inclusion-minimal nonempty with A_0 = Σ_z z^S·μ_z ≠ 0.
- **Existence, m ≥ H.** If all moments over nonempty sets vanished, μ would vanish at
  every z ≠ 0 (triangular inversion), contradicting Σ μ_z = I. Moments of nonempty sets
  of size < H vanish, so m = |S| ≥ H. ✓
- **Specialisation.** Clifford coefficients 1 on S and 0 elsewhere: D(z) = Σ_(k∈S) z_k·Γ_k, L(z) = |y| with y = z restricted to S. The
  blocks with j, i ∈ S carry z_j·z_i, so y ≠ 0 and |y| is a nonzero integer ≤ m: invertible in
  characteristic 0 (or p > m). ✓ A rank found at a specialisation is a lower
  bound for the generic rank.
- **Projected measure.** ν_y = Σ_(z restricting to y) μ_z has moments 0 over nonempty proper subsets of S and A_0
  over S, so ν_y = (−1)^(m−|y|)·A_0 for y ≠ 0. ✓
- **The numbers.** Σ_(y ⊇ Q) (−1)^(|y|+1)/|y| = Σ_e C(m−d, e−d)(−1)^(e+1)/e = (−1)^(d+1)·∫ x^(d−1)(1−x)^(m−d) dx = (−1)^(d+1)/(d·C(m, d)) for |Q| = d. ✓ (Exact fractions, m ≤ 12.)
- **Blocks.** B_jj = (a_1 − a_2)·Γ_j + a_2·G and B_ji = (a_2 − a_3)(Γ_j + Γ_i) + a_3·G with G = Σ_(k∈S) Γ_k. ✓ (Exact, m = 3..6.)
- **Restriction.** On tuples with Σ c_i = 0 and Σ Γ_i·c_i = 0, output j is N_j·c_j with N_j = α·Γ_j + β·G, α = a_1 − 3a_2 + 2a_3, β = a_2 − a_3. ✓
  Since Γ_j·G + G·Γ_j = 2I and G² = m·I: **N_j² = ((α + β)² + (m − 1)·β²)·I**, a sum of squares with β = −1/(2C(m,2)) − 1/(3C(m,3)) ≠ 0. So N_j is invertible
  in characteristic 0. ✓ (Exact values: 3/2, 1/3, 5/36, 3/40 for m = 3, 4, 5, 6.)
- **Dimension.** The two constraints are independent (Γ_1 − Γ_2 is invertible, its
  square being 2I), so the constrained space has dimension (m − 2)·s; the block is
  injective on it. With the tensor factor A_0 the lower rows have rank ≥ (m − 2)·s·rank(A_0). ✓
  (Exact: constrained dimension and rank both (m − 2)·s for m = 3..6.)
- **Top row.** As before, the lower rows kill T·V and the top row is the identity
  on it: + rs. So if rank(A_0) = r, rank(R on W) ≥ (m − 1)·rs ≥ (H − 1)·rs. ✓

## 3. What is proved now, and what is not

- For a **scalar** M with H ≥ 3 in characteristic 0, every minimal moment has full
  rank, so each increment of project 228 is ≥ (H − 1)·s and Σ rank ≥ 2H² − 6H + 8: 16 at H = 4. For
  scalars this is not new (a nonzero polynomial with f(0) ≠ 0 has ≥ 2^H nonzeros),
  but it shows the method reaches the true value at H = 4.
- For **matrices** the same holds whenever some inclusion-minimal moment is
  invertible. The case where all minimal moments are singular is open.
- Script A4: 126 matrix examples at H = 4, ℓ = 5 (r = 1, 2, 3; dense, rank-one,
  nilpotent, diagonal and sparse coefficients; and conjugated block sums of
  two tight scalars on different free sets, where every minimal moment has
  rank 1): rank(R on W) ≥ 3rs in all, smallest value exactly 3rs.
- (mine) In the singular case the specialisation gives only (m − 2)·s·rank(A_0) per minimal set.
  Different minimal sets S, S′ give ranks on different column sets, and the
  natural hope is that they add up to (H − 2)·rs because the moments A_0(S) "sum to
  the identity" in the sense that Σ over the first-coordinate classes did in
  project 225. I did not find the right combination.

## Script

`scalar.py` (single file, no sibling imports): A1 the integral identity; A2
the specialised block; A3 the counterexample; A4 matrix examples.
