# Integer probabilistic polynomials for fixed binary degree (working note)

Written 2026-12-13. Posted as comment 20353697 in #222676. **proved** = re-derived here on paper, not machine-checked. **exact** = integer
arithmetic in `sp240.py` (mine, sections E1–E7, `python3 -I` under fate, all pass, `run_all.log`, 47 s). "mine" marks
my own additions. No ETH/SETH premise. The earlier worker's `prob.py` was reviewed and run (it passes, `run_prob.log`; see the end).

## Verdicts

| claim | verdict |
|---|---|
| (1) **integer step**: 2^k divides the coefficient of C(T,k); 2u_i identities; integer combination of x^M · signs | **correct** (proved, exact) |
| (2) recursion: L′ = L + 1 + ⌈log₂R⌉, union bound "conditioning on the current flips", degree adds | **correct** (proved; lemma checked at every node) |
| (2) degree n^(1−2^(−d))·(log n)^(O_d(1)) for L = ⌈log₂n⌉² | **correct**: the polylog is exactly log n. Caveat: the bound is below n only from n = 2^22 (d = 2), 2^47 (d = 3), 2^97 (d = 4) |
| (3) bit version: Q odd everywhere, (1 − Q)/2 integral | **correct** (proved, exact) |
| (4) degree ≤ pn with error 2^(−ε_(d,p)·n) | **correct**: ε is tiny, e.g. 8.5·10⁻⁶ for d = 2, p = 1/2 |
| (5) fewer levels | **no reduction found** within the scheme; the lower bound Ω(√(nL)) holds for every d; d = 1 is optimal; one-level constructions for sparse and symmetric P (mine) |

## 1. The integer step (main ask)

- **Window.** For a ≤ T ≤ a + w: (−1)^T = (−1)^a·(1 − 2)^(T−a) = (−1)^a·Σ_(j≤w) (−2)^j·C(T−a, j). Truncation is exact because C(T−a, j) = 0 for j > T − a ≥ 0. Hoeffding gives
  2·e^(−2(L+2)) ≤ 2^(−L−1) for the half-width √(n(L+2)), with slack. The optimal half-width is about √(nL·ln2/2) (§5b).
- **Vandermonde.** C(T−a, j) = Σ_k C(T,k)·C(−a, j−k) is a polynomial identity, and C(−a, i) = (−1)^i·C(a+i−1, i) ∈ ℤ. So the
  window polynomial is Σ_k 2^k·c_k·C(T,k) with **c_k = (−1)^(a+k)·Σ_(i≤w−k) 2^i·C(a+i−1, i)** ∈ ℤ, and c₀ is odd. ✓
- **Subsets.** At 0/1 points, C(T,k) = Σ_(|K|=k) Π_(i∈K) u_i, so 2^k·C(T,k) = Σ_K Π_(i∈K) (2u_i). Write s_i = (−1)^(B_i). If r_i = 0, then u_i = x_i·(1−s_i)/2, so
  2u_i = x_i − x_i·s_i. If r_i = 1, then 2u_i = 2 − x_i + x_i·s_i. ✓ A product of signs is (−1)^(Σ_(i∈S) B_i), of degree ≤ d − 1. ✓
- **Closed form (mine).** Let R₁ = {i : r_i = 1}. Then
  Q = ±Σ_(S⊆M, |M|≤w) coef(M,S)·x^M·s_S with coef(M,S) = (−1)^(|M∩R₁|+|S|)·Σ_j c_(|M|+j)·2^j·C(|R₁∖M|, j).
  This matches the literal expansion (k-subsets, 2 or 3 terms per factor) on all 81 nodes tested.
  There are at most Σ_k C(n,k)·2^k distinct terms, and at most **Σ_(s≤w) C(n,s) distinct child signs**. The union bound needs only the
  second count, which is smaller than the post's R.
- **Sizes.** For the post's windows, max |c_k| has 1284, 4342 and 13019 bits at n = 1024, 4096 and 16384, i.e. 0.8n to 1.25n bits, so O(n). ✓
- **Exact (E1).** 1025 windows (a ≤ 40, w ≤ 24): 2^k divides every coefficient (asserted), the closed form agrees, c₀ is odd,
  the polynomial equals (−1)^T on the window and is odd at every tested integer T. Vandermonde was checked for a ≤ 20, j ≤ 12, T ∈ [−10, 60].
  Outside the window the value equals (−1)^T at 1220 of 61500 test points. So failure ⊆ {T outside the window}, but not always equal.

## 2. Recursion and failure accounting

- The child signs {Σ_(i∈S) B_i : |S| ≤ w} do **not** depend on r; r changes only the coefficients. Children use fresh randomness.
  Pr[Q(x) wrong] ≤ Pr[T ∉ window] + Σ_children Pr[child wrong at x] ≤ 2^(−L−1) + N·2^(−L′) ≤ 2^(−L), where N ≤ R. **No independence
  among the children is needed**, so they may share masks (tested).
- **Lemma (checked at every node, N2):** if T(x) is in the window and every child whose coefficient function is nonzero at x is
  correct at x, then Q(x) = (−1)^(G(x)). Degree ≤ w + (child degree), checked at every node (N5) and against the multilinear degree at the top.
- **Arithmetic (proved, E6).** w_j ≈ 2√(n·L_j) and L_(j+1) ≈ w_j·log₂(3n) give
  w_j = Θ(n^(1−2^(−j))·L^(2^(−j))·(log n)^(1−2^(1−j))). For L = log²n every level gives w_j = Θ_j(n^(1−2^(−j))·log n). With integer windows,
  total/(n^(1−2^(−d))·log₂n) = 2.00 (d = 1), 1.81–1.91 (d = 2) for n = 2^30 to 2^100, and 1.19–1.25 (d = 3) for n = 2^60 and 2^100.
  **Caveat (mine):** the total degree is first below n at n = 2^22, 2^47, 2^97 and 2^185 for d = 2, 3, 4 and 5.

## 3. Bit version

Induction: if every child Q_S is odd at every x, then mod 2 each child can be replaced by 1. Setting s ≡ 1 turns 2u_i into 0 or 2, so every
term from a nonempty K is even, and Q ≡ ±c₀ ≡ 1 (mod 2). The base case is a constant ±1. So (1 − Q)/2 is integer-valued on the cube. Möbius
inversion gives integer multilinear coefficients of the same degree, and (1 − Q)/2 = P wherever Q = (−1)^P. ✓ This was checked at every node and at the top.

## 4. Degree pn

λ = L/n. The post's relative recursion is ω = 2√λ and λ′ = λ + H₂(ω) + ω·log₂3 (valid for ω < 1/2). All λ_j and ω_j tend to 0 as λ → 0, so Σ_j ω_j < p
for small λ. ✓ Largest ε_(d,p), post / sharpened (mine: exact Hoeffding constant ω = √(2 ln2·λ), distinct children only, λ′ = λ + H₂(ω)):

| p | d = 1 | d = 2 | d = 3 | d = 4 |
|---|---|---|---|---|
| 0.5 | 0.0625 / 0.18 (optimum 0.189) | 8.5e−6 / 4.1e−4 | 3.0e−14 / 4.4e−10 | 8.1e−32 / 9.8e−23 |
| 0.1 | 0.0025 / 0.0072 (optimum 0.0072) | 6.3e−9 / 2.5e−7 | 8.0e−21 / 5.5e−17 | 2.9e−45 / 6.2e−37 |

## 5. Can the levels be reduced? (their ask)

**5a. Why the scheme needs d levels.** Each level removes exactly one GF(2) degree by assigning every monomial to one variable. That gives n summands and
width ≈ √(nL). Assigning monomials to h ≥ 2 variables gives up to C(n,h) summands, window ≈ n^(h/2)·√L and degree ≥ h·n^(h/2) > n, which is useless.
The grouping of 20352408 does not help in the worst case. Its consecutive d-runs are integer monomials and can be masked directly. Its r = 1 groups
still carry bottom-bit corrections of degree d − 1. The exponent comes from the union bound. For generic B_i (e.g. linearly independent linear
parts when d = 2) the Σ_(s≤w) C(n,s) child signs are distinct, so L′ ≈ w·log n and w′ ≈ √(n·w·log n). Correlated children are allowed.
At n = 10 with half-widths 2.5/2.5, shared masks lowered the worst-x failure from 0.357 to 0.167 (E4). Heuristically, for random B_i the shared-mask
failure event is still a maximum over n^(Θ(w)) nearly independent binomial deviations and needs the same window (not proved). **I found no way to
reduce the levels or the exponent within this scheme.**

**5b. Lower bound (mine, proved; exact in E5).** Let q be a real polynomial of degree D and S = {x : q(x) = (−1)^(|x|)}. In ±1 coordinates y, on S each
monomial y_A with |A| > (n+D)/2 equals q·y_(Ā), which has degree < (n+D)/2. So every function on S lies in the span of the monomials of degree ≤ ⌊(n+D)/2⌋, and
|S| ≤ Σ_(j≤⌊(n+D)/2⌋) C(n,j). A probabilistic polynomial with error 2^(−L) has a sample with |S| ≥ (1 − 2^(−L))·2^n, so
Pr[Bin(n,1/2) > (n+D)/2] ≤ 2^(−L), i.e. **D = Ω(√(nL)) for L ≤ n and every d ≥ 1** (linear P are included). The centred window of
width D fails with probability ≤ 2·Pr[Bin(n,1/2) > ⌊(n+D)/2⌋], so **D_low(L) ≤ w_opt(L) ≤ D_low(L+1)**: the d = 1 level is optimal up to one bit of
L. Exact values: n = 4096, L = 144: D_low = 884, w_opt = 887, D_low(L+1) = 888, post 1546. n = 1024, L = 100: 364, 365, 366, post 646.
All 21 (n, L) pairs satisfy the sandwich.

**5c. One-level subclasses (mine, proved; exact in E7).** (i) *Sparse P with M monomials:* mask each monomial. Then u_m = r_m + (1 − 2r_m)·x^m is an integer polynomial of degree
≤ d and T ~ Bin(M, 1/2), with no children, giving degree ≤ d·w = O(d·√(ML)). This beats the recursion when M ≪ n^(2−2^(1−d)).
(ii) *Symmetric P of degree d:* e_j(x) mod 2 = C(|x|, j) mod 2 depends only on |x| mod q, where q is the least power of 2 above d (Lucas). Put
v_i = (x_i + ρ_i) mod q with ρ_i uniform in ℤ_q. Each v_i is affine in x_i and uniform, and V = Σv_i ≡ |x| + Σρ_i (mod q). V stays within
(q−1)·√(n(L+1)·ln2/2) of its mean. Newton interpolation of the ±1 target on that window has integer differences Δ^k f, which are even for k ≥ 1, so the result is odd
everywhere, with degree O(d·√(nL)). So the exponent 1/2 is reachable for these classes. **Open (not resolved here):** do general quadratics
have integer probabilistic degree n^(1/2+o(1)), or even o(n^(3/4)), at error 2^(−L)? From memory: parity over ℝ has ε-error probabilistic degree
Θ(√(n·log(1/ε))) (Srinivasan–Tripathi–Venkitesh, ~2020). I know of no result for degree-d GF(2) polynomials over ℝ or ℤ that settles this.

## 6. Tests (sp240.py; generic recursive builder for any d; failing-check count 0)

- **E2, d = 1:** n = 10, 12, 14, 7 samples, w = 3, 4, 6 (up to 275,577 terms). Multilinear degree = w. For one P and all 2^m masks
  (m = 10, 10, 11; 1024, 1024, 2048 masks): at every x the failing masks are exactly the 'T outside' masks, 112, 22 and 134 = 2^m·tail.
- **E3, full recursion:** d = 2 at n = 10 (7 samples, 2 with shared masks) and n = 12 (2 samples, 644 children at the root, 1284 leaves);
  d = 3 at n = 10 (3521 level-3 nodes) and n = 9 (all levels generic). The checks were run at 21,841 nodes, constant leaves included. N1 (the expansion with exact signs equals (−1)^G on the window),
  N2, N3 (odd everywhere), N4 (counts) and N5 hold everywhere. The top multilinear degree is ≤ the tracked degree (8 = 4 + 4 for d = 2, 9 for d = 3). The bit version
  has the same degree. The 6566 fast-path linear nodes were checked for N1–N3.
- **E4, failure statistics** (d = 2, n = 10, one P). Children exact: worst-x failure 0.180 and mean 0.123, against tail 0.125 (400 samples).
  Half-widths 2.5/2.5: worst x 0.357 (independent) and 0.167 (shared) ≤ union bound 0.648.
- **E7:** e₂ and e₃ at n = 12, w = 6 and 10. Correct on the window and odd in 400 samples. Degree ≤ w. The mean outside fraction 0.159 matches the exact 0.1565.
  Sparse cubics (M = 12, 20): degree ≤ 3w.

**prob.py (earlier worker), reviewed and run:** I1–I5 pass. Its I4 equals my D_low (142, 364, 884) and its I5 matches E6. Weak spots:
I2's "(1−Q)/2 integral" check is vacuous, because Möbius inversion of an integer table is always integral; the real content is "Q odd", which it does check.
I3 reports the fraction of wrong x in one sample, not a per-x probability.

## Not covered

- No lower bound beyond Ω(√(nL)) for d ≥ 2: the true exponent for quadratics is open between 1/2 and 3/4. There is no proof that correlated children cannot beat the union bound.
- The post's parameters are vacuous at testable sizes. The tests use hand-picked narrow windows at n ≤ 14, and the asymptotics rest on the arithmetic in E6.
  d = 3 was tested only at n = 9 and 10, and d ≥ 4 was not tested.
- The deterministic exceptional-point enumeration of 20352408 (the post says it does not supply it). Nothing is machine-checked.

## Corrections (2026-12-13, reviews; public correction 20359220)

See comment 20359220 in #222676 for the full list. The main points:
- **"Optimal up to one bit"** holds for the narrowest window only. The post's width √(n(L+2)) is a constant factor above the lower bound (1546 vs 884 at n = 4096, L = 144; the ratio tends to √(2/ln2) ≈ 1.70).
- **The Ω(√(nL)) bound** is a worst-case bound through parity, not a bound for each P.
- **Shared masks** were tested only at n = 10.
- **Shifts** are taken mod q, the least power of 2 above d.
- **The node count** (21,841) includes constant leaves and fast-path linear nodes.
- **Concrete sizes** (Fable, DONE-fable.md in the workdir): for d = 1 the degree is n^0.93 at 2^10; d = 2 is vacuous through 2^20, and d = 3, 4 through 2^40.
