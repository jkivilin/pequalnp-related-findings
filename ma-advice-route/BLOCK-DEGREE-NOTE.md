# The block-degree criterion, its limitation, and the sharp short-block rates (working note)

Written 2026-12-13 by a replacement worker. Posted as comment 20354171 in #222676. **proved** = re-derived here on paper; **exact** = integer/rational
arithmetic in the scripts below (self-contained, `python3 -I` under fate, all pass); **from memory** = literature not looked up;
(mine) = my additions. No ETH/SETH premise. Notation: g(x) = 1 − H₂(1/2 − x), so 1 − H₂(1/2 − p) = g(p), 1 − H₂((1−p)/2) = g(p/2), C(p) = g(p)/2.

## Verdicts

| item | claim | verdict |
|---|---|---|
| (1) | per-fiber zeta + WHT over v: 2^(n−(1−H(p))h)·poly; transpose basis change + translation signs | **correct** (proved, exact) |
| (1) | mixed moments poly·(2^(n−(1−H(p))s/4) + 2^(n−s/2)); one merged correction list per function | **correct** (proved, exact) |
| (1) | a saving of n^(Ω(log n)) suffices | **correct**: Chen–Williams Thm 29 needs only O(2^n/n^(ω(1))) (read in the paper). 20351073's "fixed exponential savings" is not needed |
| (2) | per-term coordinates in the verifier; global lists ≤ 2^(n−(1−H(p))s) | **correct** (proved, exact) |
| (3) | the examples | **correct**; caveat: the per-fiber example needs h ≥ 2s/ε_(d,p) with tiny ε (asymptotic only) |
| (4) | general circuits via many small blocks | **open**; the rank/L² method provably cannot refute the full-block case (mine, §2) |
| (6) | 20353015 inequality; d = Ω(√(hs)); r-block condition | **correct** (proved; 408 least-squares tests) |
| (7) | 20353044 [B, 2B] for one full block | **correct** (proved; exact, incl. exact optimum at n = 4, 6) |
| (8) | telescoping; error on the tail intersection; bit conversion; r = Θ(1/p²) | **correct** (error set ⊆ the intersection, sometimes strictly) |
| (9) | 20353119 rate C(p); per-u exponent; S_K ~ S_(2h)/2; exact one-block rate 2g(p/2) | **correct** (proved; exact + numeric) |
| — | consistency of 20353015 / 044 / 119 | **consistent** (exponent ladder, §6) |

## 1. 20352965: algorithm and verifier (items 1, 2, 5)
- Fiber expansion: u^J = 2^(−|J|)·Σ_(K⊆J) (−1)^|K|·χ_K(u). So the coefficient of χ_K on fiber v is (−1)^|K|·Σ_(J⊇K, |J|≤ph) 2^(−|J|)·A_J(v): a weighted
  superset sum inside the downset, C(h, ≤ph)·h per fiber. Then one WHT over v per local mask (≤ 2^(H(p)h) masks, 2^(n−h)·n each). ✓
- Basis change: with z = Mx + b, χ_m(z) = (−1)^(m·b)·χ_(Mᵀm)(x). A term mask m goes to Mᵀm with sign (−1)^(m·b), and back via M^(−T); the brief's
  "inverse transpose" is the same map read the other way. List size ≤ C(h, ≤ph)·2^(n−h) ≤ 2^(n−(1−H(p))s) since h ≥ s. Term–term moments in
  different bases are sorted merges; input parities are lookups. ✓
- Mixed moments: Σ_B |K∩B| = |K| ≤ p·Σ_B |B| gives an admissible block. Per (B, κ), one WHT over the other n − |B| coordinates gives
  Σ_B 2^(H(p)|B|)·2^(n−|B|) ≤ (4n/s)·2^(n−(1−H(p))s/4). Per point there are ≤ (4n/s)·2^(s/2) lookups (sorting suffices). Point–point moments are intersections. ✓
- Sufficiency: (1−H(p))·s/4 = Ω(log² n) bits. **Chen–Williams, CCC 2019, Thm 29** (PDF read, not from memory): Gap-UNSAT with gap
  1 − 1/n^10 for n-input poly-size circuits in O(2^n/n^(ω(1))) nondeterministic time ⇒ NEXP ⊄ P/poly ("non-trivial" = for every c, on size n^c).
  poly_c(n)·2^(n−Ω(log² n)) qualifies. ✓ The guesses (2^(n−(1−H(p))s)·poly table entries, 2^(n−s) points) fit too, and T is integer-valued, so
  20351073's integer penalty applies unchanged. (mine) The saving is small at real sizes: 0.7 / 4.7 / 13.3 bits at n = 2^10 for p = 0.4 / 0.25 / 0.1.
- Term cap 2^(c_p·s): c_p < (1−H(p))/4 suffices (the mixed moments dominate). ✓
- **Exact (`sp241_alg.py`)**: n = 10..14, p ∈ {1/4, 1/3, 2/5, 3/7}, test s = 6..12; 16 cases × 2 functions × 3 terms. Each term has its own random
  invertible affine coordinates, h ∈ [s, n] and random integer tables; correction lists have duplicates, merged. All 96 global lists equal the
  brute-force WHT. The following equal brute force exactly: 1008 term–term, 672 block-algorithm mixed, 112 point–point and 112
  linear/parity moments, and 16 assembled toy verifier costs E[y₁(y₁−1) + (y₁+y₂−1)² + (t−y₁)²]. Every mask found an admissible block.

## 2. Examples and their question (items 3, 4)
- Tables on linear images have degree 0 in u. ✓ Per-fiber degree-d binary polynomials: by 20352747 (verified in project 240, including integrality), the
  per-fiber error is 2^(−εh); with h ≥ 2s/ε, polynomially many terms keep the union ≤ 2^(n−s). ✓ Caveat: ε_(2,1/2) ≈ 8.5·10⁻⁶ (240's table), so h ≥ 2.4·10⁵·s.
- Known to satisfy the criterion (all with h = n):
  - AC⁰ (from memory: Tarui and Beigel–Reingold–Spielman give integer probabilistic polynomials of polylog degree at error 2^(−polylog));
  - symmetric functions of linear forms;
  - every nondegenerate quadratic (degree O(√(ns)) after an affine change);
  - per-fiber fixed-degree GF(2) polynomials (above). The class is invariant under invertible affine maps (mine).
- Not known: AC⁰[⊕] (GF(2) degree polylog, while 20352747 needs fixed d), threshold circuits, general circuits. I found no construction for any of them.
- Counting (mine): a description is o(2^n) bits (poly·2^(n−(1−H(p))s) entries + 2^(n−s) points). Integer T with MSE ≤ ε agrees off ≤ ε·2^n points.
  So ≤ 2^(o(2^n) + H(ε)·2^n) functions qualify, and most functions fail for ε < 1/2.
- **The 20353015 method cannot refute the full-block case (mine).** For one term with h = n and d = pn, valid I, J need (I + J) ∩ Ball(pn) = ∅ in dual
  coordinates. By Harper's vertex isoperimetry (from memory), |I| ≥ N·2^(−s) forces |I + Ball(pn)| ≥ N(1 − 2^(−Ω(n))), so min(|I|, |J|) < N·2^(−s).
  So no submatrix-rank (or row-norm) certificate reaches 2^(n−s) corrections, for any target. The method only bites on short blocks,
  O(1/p²) of them (§3–5). An explicit refutation needs a non-spectral idea. Unbounded cancellation is already allowed in 20353015; only 20353119 uses ‖T‖∞.

## 3. 20353015 (item 6)
- Dual projection: a term in coordinates (u, v) = Mx + b has global masks Mᵀ(K, W) with |K| ≤ d. So L_j w := u-part of M^(−T)w has weight ≤ d_j
  (the translation only changes signs). ✓
- Centres: for fixed u the vectors L_j u + c_j are independent and uniform, so E|I| = N·Π V(h_j, a_j). ✓ For every c_j, the enlarged ball pulls back to
  N·V(h_j, a_j + d_j) points (L_j surjective), so |J| ≥ N(1 − Σ V) for any centres. J avoids the enlarged balls for **all** j. Then
  |L_j(u+v)| ≥ (a_j + d_j + 1) − a_j > d_j. ✓
- Matrix: (f̂(u+v)) = (H/√N)·diag(f)·(H/√N) gives op ≤ max|f|, and ‖A_F‖²_F = |I||J|/N. With P projecting on col(A_E) (rank ≤ M):
  ‖A_F − A_E‖²_F ≥ ‖(I−P)A_F‖²_F ≥ |I||J|/N − M. Each row has squared norm ≤ E(F−G−E)² (Parseval). Dividing by |I| gives the claim. ✓
- One block: a = ⌈h/2⌉ − 1 − d gives V(h, a+d) ≤ 1/2. With 1 − H(1/2 − x) ≤ 4x², V(h, a) ≥ 2^(−4(d+1)²/h)/(h+1). So error < 1/4 forces
  (d+1)² ≥ h(s − 2 − log₂(h+1))/4, i.e. d = Ω(√(hs)). ✓ At h = s, d = ps the error is ≥ 1/2 − o(1), since g(p) < 1. ✓ Attainment at h = n by the
  window construction. ✓ r blocks with a_j = ⌊(1/2 − p − δ)s⌋: M/(N·ΠV) ≤ (s+1)^r·2^(−(1 − r·g(p+δ'))s) → 0. ✓ The bit target divides by 4. ✓
- **Tests (`sp241_lb.py`, float least squares)**: n = 8, 10; one or two blocks in random affine coordinates (h = 3..n, d < h/2); M ∈ {0, 2, 8, 32}; random
  and greedy-adversarial correction sets. All 408 least-squares optima are ≥ the bound maximised over a (220 with a positive bound). The bound is
  tight at d = 0, M = 0 (both 1 − 2^(−h)). Over all centre vectors (Σh ≤ 12): mean |I| = N·ΠV exactly, Ĝ = 0 on I+J, and |J|/N − M/|I| holds.

## 4. 20353044 (items 7, 8)
- Bent quadratic: |F̂| = 2^(−n/2) with sign (−1)^(Q*), and polar(Q*) = B^(−1). ✓ The block (u, 1+v) reduces by ±1 row/column scalings to
  ((−1)^(uᵀLv)) with L = B^(−1). ✓ Pair weights are ≥ n − 2a ≥ d+1, and each error point adds rank ≤ 1. ✓
- Nonsingularity: (−1)^(u·z) = Σ_(T⊆u) (−2)^|T|·z^T, and Möbius inversion on the downset is unitriangular. So det M_L = Π_u (−2)^|u|·det E with
  E_(u,v) = (Lv)^u. Mod 2, g ↦ g∘L is an automorphism of the degree-≤a multilinear polynomials, and evaluation on the ball is unitriangular, so det E is odd. ✓
  The proof never uses 2a < n (mine).
- Upper bound: (I + 11ᵀ)² = I + (n+2)·11ᵀ ≡ I for even n ✓; symplectic basis + translation ✓; each tail has ≤ B points. ✓
- Multi-block: Π F_i − Π(F_i − P_i) = Σ_j P_j·Π_(i<j)(F_i−P_i)·Π_(i>j)F_i ✓, and term j is P_j(u_j) times a function of the rest. ✓ The error R·Π(F_i − P_i)
  lives **inside** the tail intersection; interpolants can match outside their window (h = 6, d = 2: true error/block 0.125 vs window tail 0.219).
  Bit conversion: P_i is odd, so F_i − P_i is even. ✓ The lower bound fails for r < 1/g(p) ≈ 0.347/p²; the construction works for r > 1/g(p/2) ≈ 1.386/p².
  So r = Θ(1/p²) ✓ (factor 4 between the thresholds).
- **Exact (`sp241_full.py`)**:
  - Quadratics: 50 random bent quadratics (n ≤ 10) give a dual with polar B^(−1).
  - Nonsingularity: 164 random invertible L, n = 1..10, every a ≤ (n−1)/2. det E is odd and M_L has full rank mod a 31-bit prime; for n ≤ 8, Bareiss gives
    det M_L = Π(−2)^|u|·det E exactly. 102 more instances with a up to n (n ≤ 7) (mine).
  - Conditioning (mine): M_L is badly conditioned (σ_min ≈ 1.4·10⁻⁷ for n = 10, a = 4, ±1 entries), so floating-point rank is unreliable. Its exact
    determinant has 2-adic valuation 1300 = Σ_(|u|≤4)|u|.
  - Target blocks have rank B for 30 (n, d). The construction gives B ≤ disagreements ≤ 2B for all 420 (n even ≤ 40, d < n), max ratio 1.676, with integer
    coefficients of degree ≤ d (n ≤ 12).
  - Exact optimum over **all** affine changes (all permutation classes of bent quadratics, real coefficients, subsets searched from size 0):
    n = 4 gives 6, 6, 1, 1 for d = 0..3 (B = 5, 5, 1, 1); n = 6, d = 4, 5 gives 1 (B = 1).
- **Exact (`sp241_multi.py`)**: the telescoping identity holds symbolically for r ≤ 6. Brute-force constructions at n = 12 (r = 3, h = 4) and n = 14 (r = 2, h = 6;
  r = 3, h = 4) satisfy: T + E = F exactly; #errors = N·(true per-block error)^r; terms integral of degree ≤ d per fiber; the bit version is integral.

## 5. 20353119 (item 9)
- Two-sided balls give |L_j(u+v)| ≥ h − 2a ≥ d+1. ✓ A_T = A_E has rank ≤ M and op ≤ ‖T‖∞ (a submatrix of a conjugate of diag(T), entries
  T̂(w) = N⁻¹·Σ_x T(x)(−1)^(w·x)), so ‖A_T‖²_F ≤ M‖T‖²∞. ✓
- Per-u count: z = L_j u + c_j is uniform, and |z| ≤ a, |z + w| ≤ a with |w| = h − k. The split i = ⌊(h−k)/2⌋, m = a − ⌈(h−k)/2⌉ is feasible.
  At k = h/2, a ≈ h(1−p)/2: 2^(−h)·2^(h/2)·2^((h/2)·H(1/2−p)) = 2^(−hC(p)). ✓ The balanced i is optimal, so the full sum has the same exponent.
  Energy on typical t: ≥ (√(1−o(1)) − 1/2)². ✓
- Upper bound: the mask reads only partner bits. ✓ With k ≈ h/2 active bits, the tail is Pr[Bin(k, 1/2) outside the central d+1] = 2^(−(h/2)·g(p)) = 2^(−hC(p)). ✓
  Blocks are independent given the partner bits. ✓ The discarded mass is ≤ 2r·e^(−2h^(1/3)). ✓
- S_K ~ S_(2h)/2 ✓. Exact agreement, one block: V(h,a)² and 2·Pr[S_(2h) > 2d] both have rate 2g(p/2). ✓
- **Exact/numeric (`sp241_multi.py`)**:
  - The S_K law is exact for h ≤ 40. The single term is ≤ the exact two-ball probability for all k, h ≤ 120.
  - −log₂(single term)/h at k = h/2, h = 10⁵ is 0.01469, 0.09454, 0.26569, vs C(p) = 0.01452, 0.09436, 0.26550 (p = 0.1, 0.25, 0.4).
  - Brute force, exact one-block agreement (n = 12, 15): M/N ≥ V(h,a)².
  - Brute force, masked two-block construction (n = 16): T = m·F, ‖T‖∞ = 1, terms integral of degree ≤ d.
- Their open issue, unbounded T (mine, brief; continued in project 243):
  - Truncation fails: moving the points with |T| > K into the corrections costs up to N/(4(K−1)²) points but gains only K^(−2).
  - Row norms fail too: the row-norm (MSE) argument needs |J| ≈ N, which forces one-sided balls and loses the factor 2.
  - With constant MSE the r-threshold thus lies in [1/g(p), 2/g(p)] → [0.347, 0.693]/p².

## 6. Consistency between the posts (mine)
Per-block exponents of M/N, from least to most demanding (a larger exponent means fewer corrections):
- g(p/2): the 20353044 construction (exact agreement, h-bit groups);
- 2g(p/2): exact agreement, one block; lower and upper bounds match (20353119);
- C(p) = g(p)/2: bounded T, RMS ≤ 1/2; lower and upper bounds match (20353119);
- g(p): the 20353015 lower bound (unbounded T, constant MSE).

The order g(p/2) ≤ 2g(p/2) ≤ C(p) ≤ g(p) follows from g(p/2) ≤ g(p)/4: every term of g(x) = Σ_k (2x)^(2k)/(2k(2k−1)·ln 2) shrinks by ≥ 4 (also checked on
4999 grid points). This matches the inclusions exact ⊂ bounded ⊂ unbounded, so no post contradicts another. 2g(p/2) and C(p) agree to leading order
(p²/ln 2). So address bits plus telescoping already give **exact** agreement at r ≈ 0.693/p² (mine).

Exact finite-h checks (h = 16..256, p ∈ {1/8, 1/4, 3/8}, r ≤ 4): all 90 comparisons have the constructions' true error counts ≥ the lower bounds. Example,
h = 256, p = 1/4: −log₂(M/N)/h = 0.0578 for 20353044 (limit 0.0456) and 0.1051 for the exact one block (limit 0.0911); V(h,a)² gives 0.1208.

## Not covered
- Addenda 4–5 (20353447, 20353494, unbounded T): project 243.
- Taken as given: the PCPP/soundness side of 20351073, and 20352747's internals (project 240).
- Not computed: the exact optimum of item 7 for n = 6 with d ≤ 3, or n ≥ 8 (search too large).
- The o(h) claims of item 9 were checked numerically to h = 10⁵ only. AC⁰ polynomials, Harper and Dickson are from memory.

## Scripts (all pass; logs alongside)
- `sp241_alg.py` → `run_alg.log`; `sp241_lb.py` → `run_lb.log`; `sp241_full.py` → `run_full.log`; `sp241_multi.py` → `run_multi.log`.
- Bugs of mine fixed before the final passes (none in the posts): a missing 2^(h−k) factor, a uint8 popcount wrap, a floating-point rank on an
  ill-conditioned matrix (now exact mod p), "error set = tail intersection" (it is ⊆), and the K5 search start (now 0, so it also tests B).

## Corrections (2026-12-13, reviews; public correction 20359220)

See comment 20359220 in #222676 for the full list. The main points:
- **The r-thresholds** are 1/g(p), 1/g(p/2) and 2/g(p); the quoted constants are their p → 0 limits.
- **g(p/2) ≤ g(p)/4** follows termwise from the series of g.
- **ε ≈ 8.5·10⁻⁶** is the p = 1/2 limit (3.7·10⁻⁷ at p = 1/4).
- **The Harper remark** covers full blocks only.
- **The 1.4·10⁻⁷ singular value** was one scaled instance. In ±1 scaling σ_min is 10⁻⁵ to 4·10⁻², which is no obstacle in floating point.
