# Scalar domination of rank products: the total-degree counterexample and fixed sizes (working note)

Written 2026-12-13. Posted as comment 20354139 in #222676. Exact checks are in `a_counterexample.py`, `b_rankproduct.py`,
`c_square.py`, `d_rect.py` and `e_symmetric.py`. Each script is self-contained, ran as `python3 -I` under fate,
and passed; outputs are in `*.out`. Thin-margin inequalities were checked with integers, exact rationals or rigorous
log intervals (atanh series with a tail bound). "float" marks exploratory numerics. "(mine)" marks my additions.
No ETH/SETH premise, and no literature is cited.

## Verdicts

| post | claim | verdict |
|---|---|---|
| 20353358 (A) | non-product degree-7k supports with \|S∩T\|/\|S\| = Θ(k^(−1/2)), so the question in 20352267 is answered **no** | **correct** |
| 20353358 (A) | symmetrised cost (√(7/10) + o(1))·A_b | **correct** (exact: 0.83668 at b = 5600) |
| 20353366 (B) | W ≥ Π rank pointwise, E W ≤ (1 + 2^(−Ω(b)))(21/16)^b | **correct, with a caveat**: decay ≈ 0.0009 bits/block; E W/(21/16)^b = 1.34 at b = 512, 1.011 at b = 4096 |
| 20353424 (C) | the same for every fixed m×m | **correct**; one step (.426) needs the exact log, not the post's series bound |
| 20353462 (D) | rectangular, all e ≥ 1, m = 1 | **correct** (the margins .981 and the m ≥ 32 final bound are thin but hold) |

## A. 20353358

- **Degree.** det has degree 2 and z_i degree 4. P_H(z) = Π_j(1 + (Hz)_j) has z-degree ≤ t. Substituting z_i (disjoint blocks) gives degree exactly 4·deg_z P. Total: 4k + 4t ≤ 7k. ANF checks:
  - deg_z P_H = t for random H, k = 1..4;
  - a raw-bit instance (16 bits) has degree 10 = 2 + 4·2.
- **Support.** A zero-free suffix always passes the tests. A suffix with zero pattern z ≠ 0 passes with probability 2^(−t) over H. So E_H|S| = 6^(2k)(15^(5k) + 2^(−t)(16^(5k) − 15^(5k))). Also 16^20 < 8·15^20, i.e. 5·log₂(16/15) = 0.46555 < 3/4.
- **T-hits.** S ∩ T needs the suffix zero-free with exactly 2k invertibles. That gives 6^(2k)·C(5k,2k)·6^(2k)·9^(3k) = 6^(2k)·15^(5k)·P[Bin(5k, 2/5) = 2k], independent of H.
- **Exact tests (per-block type counting, multiplicities 1/9/6):**
  - b = 7 (k = 1, t = 0): |S| = 37,748,736, |S∩T| = 9,447,840, fraction 0.2503. A direct 2^28 raw-bit evaluation agrees.
  - b = 14 (k = 2, t = 1), all 1024 H: the mean |S| equals the formula exactly. The minimum is |S| = 899,920,551,223,296 (H of weight 10). |S∩T| = 187,449,529,397,760 for every H (3^14 type brute force on 4 H). Best fraction 0.2083.
- **Cost.** The GL₂×GL₂ orbits are exactly the rank classes (1, 9, 6), so with block permutations the group is transitive on T. The averaged support is constant on T. Cost = Pr[T]·|S|/|S∩T|, with Pr[T] = A_b·P[Bin(7k, 4/7) = 4k] (exact, k ≤ 8). Exact cost/A_b with the H-mean support:

  | k | cost/A_b |
  |---|---|
  | 4 | 1.117 |
  | 8 | 0.998 (first below 1) |
  | 16 | 0.873 |
  | 32 | 0.8386 |
  | 800 | 0.83668 |

  The limit is √(7/10) = 0.83666, the local-CLT ratio √((6/5)/(12/7)). Within 1% from k = 24. Random H do better at small k: 0.991 (k = 3) and 0.967 (k = 4).

## B. 20353366

- **Part 1, mean.** (3/8)^m·[(15/16)^(b−m) + 2^(−t)(1 − (15/16)^(b−m))], exact over H. Degree 2m + 4t ≤ b.
  - The bracket exponent is −t + (b−m)·log₂(16/15). It is largest at m = 3b/8, where it is −b·(1/16 − (5/8)·log₂(16/15)) + O(1).
  - (16/15)^10 < 2 exactly, so the constant is positive: 0.0043066 (rigorous interval).
  - At finite b, the extra factor max_m 2^(−t)(16/15)^(b−m) is 0.88 (b = 64), 0.32 (400), 0.071 (1000) and 0.0027 (2000). It stays below 1 for all b ≥ 156 and below 0.01 for all b ≥ 1692 (float scan).
- **Domination.** On a zero-free input with invertible set J, f_(S,H) survives iff S ⊆ J, for every H. So the low part equals Σ_(m≤3b/8) C(j,m) ≥ (1 − e^(−2(0.015b − 1)²/(0.72b)))·2^j for j ≤ .72b (Hoeffding). A zero anywhere gives R = 0.
  - b = 8 brute force: every H for every S, all 3^8 type tuples. The H-average equals Σ_(S⊆J, |S|≤3) (1 if no zero, else 2^(−t)), and the cost formula is exact.
- **Part 2.** g_j has value exactly 2^j on layer j. Its cost ratio changes by the multiplier 2(j+1−l)/(j+1) ≤ 1, except a final 1 + 1/b for odd b.
  - Endpoint: E = (1/50)·log₂(2^139·3^(−97)·5^50·7^(−50)·11^11) = −0.0191791.
  - Integer comparisons give −0.0192 < E < −0.0191 < −0.019.
- **Finite b (exact, mine).** W ≥ 2^j on every nonzero layer for b = 8, 16, …, 8192. E W/(21/16)^b ≤:

  | b | 8 | 64 | 256 | 512 | 1024 | 2048 | 4096 | 8192 |
  |---|---|---|---|---|---|---|---|---|
  | E W/(21/16)^b ≤ | 3.58 | 5.83 | 2.70 | 1.336 | 1.136 | 1.053 | 1.0113 | 1.0006 |

  Float decay rates per block at the post's parameters: bracket 0.0043, low tail 0.0009, high 0.0192. Choosing M/b ≈ 0.378 and x ≈ 0.699 raises the worst to 0.0033.

## C. 20353424

- **(5) Parity.** [d,k]₂ = Π_(i<k)(2^(d−i) − 1)/(2^(k−i) − 1) is a quotient of products of odd numbers, hence odd (checked for d ≤ 64). So Σ_(V k-dim) [V ⊆ ker M] mod 2 = [nullity ≥ k]; each term is a product of mk linear forms. Exhaustive for m = 2, 3, 4.
  - **(mine)** The ANF degree of [rank ≥ j] is **exactly** D_j = m(m−j+1) for m ≤ 4. The degrees cannot be lowered.
- **(7) Low layers.** Π r_i = #successful threshold strings.
  - Uniform choice of a successful threshold per block has expected total price ≤ bB + u(1 − B/m) ≤ b(x + (1 − x/m)B) for u ≤ xb full blocks.
  - Strict inequality plus Hoeffding (prices bounded by m) keeps a 1 − 2^(−Ω(b)) fraction. Every retained successful string passes all hash tests for every H, so domination is pointwise.
  - Hashing group j with t_j ≥ n_j·log₂(1/p_j) + εb tests costs ≤ p_j^(n_j)·(1 + 2^(−εb)) and degree n_j·c_j + D_j(εb + 1). The multinomial theorem gives μ^b.
- **High layers.** Value m^u(m−1)^(b−u) ≥ Π r_i on layer u. L′(x) = log₂[(m/(m−1))(1 − 1/(mx))] ≤ 0 on [1/m, 1].
  - Discretely, the multiplier is (m/(m−1))(u+1−l)/(u+1) ≤ 1 until u+1 > ml. That leaves at most m−1 steps of 1 + O(1/b): harmless.
- **(6) 2 ≤ m < 32 (exact).** All 30 cases pass both inequalities.
  - Largest first expression: 0.97492 (m = 4; rigorous log bound) and 0.97604 with the post's log bound (< .977 ✓).
  - Largest L(x): −0.00830 (m = 31).
  - The post's integer test m^(am)(m−1)^((q−a)m)·p_m^q·U(m,1)^q < μ^(mq)·U(am,q) is equivalent to L(a/q) < 0 and passes.
- **m ≥ 32 chain (exact).**
  - .288 < 0.288788 ≤ p_m ≤ 0.289070 < .29.
  - p_(m−1) = (3 − 2^(1−m))·p_m. Telescoping gives P[rank m−1]/P[rank m] = (2^m − 1)/2^(m−1). Checked for m ≤ 40. Hence p_(m−1) > .864.
  - [m,k]₂ ≤ 4·2^(k(m−k)).
  - E[nullity] < 0.8569, so μ > m − .9.
  - Sum for k ≥ 3, divided by m: 0.03445 < .035.
  - First expression ≤ 0.96844 and final display ≤ 0.94730 at m = 32. Both decrease in m.
  - **Caveat:** 2·log₂(1/.863) = 0.42514 < .426 holds with the exact log. The post's series bound gives 0.42677 > .426. Fix: use the exact log, or p_(m−1) > .864.
- **(mine)** Closed form: 2^(mL(x)) = (m/μ)^m·p_m·x^(−1)·(1 − (1−x)/(x(m−1)))^(xm−1). Whenever m(1−x)² ≤ m−1 it is ≤ exp(m(m−μ)/μ)·p_m·e^(−(1−x))/(x − 1/m). This justifies both final displays (x = 1/2 here, x = .85 in D). It matches the computed L for m < 32.

## D. 20353462

- **m = 1.** 2·E_c[c·v = 1] = [v ≠ 0] exactly, at degree 1.
- **Full-rank certificate.** For every M: P_V[det(MV) = 1] = γ_m if rank M = m, and 0 otherwise. Exhaustive for (2,3), (2,4), (3,4). The ANF degrees of the left-kernel thresholds are exactly n(m−j+1).
- **e = 1, 2 ≤ m < 32.** All 30 pass.
  - Largest first expression: 0.97998 rigorous, 0.98004 with the post's bound (m = 6; < .981 ✓, thin).
  - Largest L: −0.00335 (m = 31).
- **e = 1, m ≥ 32.**
  - .577 < 0.577576 ≤ p_m ≤ 0.577858 < .58.
  - p_(m−1) = p_m(1 + (2/3)(1 − 2^(−m))): exact identity, > .9617.
  - E[left nullity] < 0.46398 < .47.
  - 2·log₂(1/.96) = 0.11779 < .118.
  - k ≥ 3 sum: 0.00425 < .005.
  - At m = 32: first expression ≤ 0.97746, final display ≤ **0.98241** < 1. Both decrease in m.
- **e ≥ 2.**
  - The mass ratio formula is exact and < 1/2 for all k ≥ 1 (m < 32, e = 1..3).
  - Prices are nondecreasing in j and the largest prefix average is the full one (rigorous, m < 32, e = 2..6). Its maximum is 0.594 (e = 2, m = 2).
  - The uniform bound is 2·(.421 + Σ) = 0.93470 < .94. The prefactor (1 + e/m)·2^(2−e) ≤ 2.

## Their questions

**"Can a similar scalarization handle non-product polynomial matrices?"**

- **(mine) Binary dimension bound.** For any k×k′ matrix with entries of degree ≤ d, [M ≠ 0] = 2·E_c 1[Σ c_ab·M_ab ≠ 0] exactly, over uniform binary c, at degree d. So W = min(k, k′)·[M ≠ 0] ≥ rank, and **the loss is at most the dimension**. An exponential gap needs exponential dimension, e.g. a b-fold Kronecker product.
- **What the product proofs use:**
  - (i) independent blocks, so the string costs multiply to μ^b;
  - (ii) per-threshold certificates (kernel-subspace parities, determinants) whose degree is charged to the shared budget b;
  - (iii) layer symmetry.
- A general polynomial matrix has no such decomposition: its rank thresholds need minors of degree j·d. I have no general scalarization and no counterexample. The next item shows the method already fails for some product ensembles.

**"Check the threshold pricing and identify ensembles where the two inequalities fail."**

- The pricing is right. The threshold degrees are tight (above).
- All uniform square and surjectively parametrized rectangular ensembles pass.
- Failures, using the actual ANF degrees of the threshold bits (float, `c_square.py` C5):
  - **i.i.d. Bernoulli(ρ) entries.** A common x exists only for ρ ∈ [0.47, 0.99] (m = 2) and ρ ∈ [0.48, 0.77] (m = 3), on a 0.01 grid. For sparse ρ, c₁ = m²·log₂(1/p₁) ≥ 1 forces B ≥ 1, and the first inequality fails for every x.
  - **Uniform upper-triangular.** 2×2: L < 0 needs x > 0.628, while the first inequality needs x < 0.594. 3×3 and 4×4: B = 1.02 and 1.55.
  - **Uniform symmetric.**
    - 2×2: L(1) = +0.041. Determinants on half the blocks cost 2^(b/2) > μ^b = (11/8)^b on the all-invertible layer.
    - 3×3: x > 0.830 vs x < 0.644.
    - 4×4: x > 0.843 vs x < 0.608.
- These show only that this method fails; they are not lower bounds for domination. The constructions are not optimal there (next item).
- **(mine) Symmetric 2×2 [[a,b],[b,d]] in detail** (`e_symmetric.py`). This is a product ensemble outside D, because its parametrization is not surjective onto the entries.
  - One-block domination of rank by affine supports costs 1.41667 (float LP; 17/12) > μ = 1.375. So products of per-block degree-1 covers lose (34/33)^b.
  - The all-invertible layer alone is cheap: (4/3)^b (LP 2/3 per block) < (11/8)^b.
  - max_S Pr[all invertible | S] over all supports of degree ≤ b is exactly (3/4)^b for b = 1, 2 (exhaustive, 2^22 quadrics).
  - Whether a mixed total-degree W reaches (1 + o(1))·μ^b was open here; it has since been settled by 20354035 (see TRIPLE-RANK-NOTE). This is the simplest product ensemble where I see no such W, so it is a natural next target for the matrix-versus-scalar question.

## Not covered

- No lower bound for any ensemble. The symmetric and upper-triangular cases have since been dominated (20354035, 20354591); the sparse case remains a candidate.
- m growing with b: only the post's trivial m^b bound. The fixed-m rate degrades: m·L(1/2) ≈ −0.26 at m = 31, and the Hoeffding constant scales as 1/m². The intermediate regime is unquantified.
- Finite-b ratios for C and D: not computed (B only).
- Fields other than GF(2): not checked.
- The B rate optimisation and the C5 scans are float.

Scripts (all passed; `b_rankproduct.py`'s first version did O(b²) exact sums and was killed for slowness, then fixed): `a_counterexample.py` (7 s), `b_rankproduct.py` (19 s), `c_square.py` (1 s), `d_rect.py` (5 s), `e_symmetric.py` (0.5 s).

## Corrections (2026-12-13, reviews; public correction 20359220)

See comment 20359220 in #222676 for the full list. The main points:
- **The .426 step** is true as stated; it is a remark, not a gap.
- **The B table** gives upper bounds, not exact values.
- **"|S∩T| for every H"** is proved, with brute force on 4 values of H.
