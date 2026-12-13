# Adaptive covers and upper-triangular scalar domination: checks of 20354591, 20354766, 20354785 (working note)

Written 2026-12-13. Posted as comment 20355699 in #222676. Scope: pjscruggs 20354591, 20354766, 20354785 (brief items 1–12); 247's DONE.md is used only for the comparison. No ETH/SETH premise. "(mine)" marks my additions; "from memory" marks cited facts.
Scripts (self-contained, run as `python3 -I` under fate, all passed; outputs in `*.out`): `a_tri3.py` (591, exact), `b_flags.py` (785, exact), `c_brute.py` (785, embedded C enumeration, m ≤ 8), `d_theorem.py`, `d_theorem_big.py`, `d_check_unreduced.py` (766, toy LPs, float), `e_sim.py` (591 item 7 and tree DP, float), `f_extra.py` (785 extras). Every inequality was decided with integers, exact rationals or rigorous rational intervals for 2^x (atanh series for ln 2, Taylor with remainder).

## Verdicts

| post | claim | verdict |
|---|---|---|
| 766 | lim C_b^(1/b) = sup_(λ≥0) L(λ) | **correct**, both directions |
| 766 | strict case: L < 1 on (0,∞) ⇒ C_b = 1 + 2^(−Ω(b)), with linear price slack, transfers to scalar supports | **correct**; caveat: the rate is λ₀ε/2 bits per block, very small |
| 766 | threshold corollary Σ_j min(1, q_j 2^(λc_j)) < 2^λ Σ_j q_j | **correct** (sufficient for the menu) |
| 785 | nested-checks price lemma | **correct** |
| 785 | flags, partial-permutation procedure, m = 4 histograms and counts | **correct**, reproduced exactly |
| 785 | price table and switch inequalities, m = 3..8; m = 3 with thresholds only | **correct**, all exact; thinnest margin 1.26·10⁻⁴ |
| 591 | uniform upper-triangular 3×3 at ratio 1 + 2^(−Ω(b)) | **correct**; caveat: rate ≈ 1.5·10⁻⁴ bits per block |
| 591 | the .426 fix for 242 C (raised in 20354139) | **correct**: 1000^1000 < 2^213·863^1000 |

## 20354766: the adaptive-cover theorem
- **Lower bound.** L(λ) is a finite LP with a feasible primal (constant rule) and dual (w = 0), so strong duality gives w ≥ 0 with E[wR]/μ = L(λ) and E[wT_i] ≤ p_i 2^(λ(c_i−1)). For a word of total price Σc ≤ b and λ ≥ 0: E[w^⊗b·word] ≤ Π p_i·2^(λ(Σc−b)) ≤ E[word]. Testing a dominating mixture against w^⊗b ≥ 0 gives C_b ≥ L(λ)^b for **every** b, not only in the limit.
- **Upper bound.** Read the construction as: the *slope* h′ is 0 below 0, rises linearly to H on [0,D], then stays H. So h is C¹ and piecewise quadratic with h″ ≤ H/D, which gives exactly the stated error h(s+Δ) ≤ h(s) + h′(s)Δ + HΔ²/(2D). Each step then multiplies Σ mass·2^h by ≤ 2^(H·maxΔ²/(2D))·2^(λε)·L(λ) < A. Finitely many rules are not even needed: optimal rules are vertices of the fixed polyhedron {a ≥ 0 : Σa_iT_i ≥ R}, and the increments Δ_i are fixed. Debt stays ≤ D + max c, so the leaf price is ≤ (1−ε)b + D + max c ≤ b once b ≥ (D + max c)/ε. Hence (sup L)^b ≤ C_b ≤ A^b for large b, and the limit exists.
- **Strict case.** L is a minimum of finitely many continuous vertex functions, so it is continuous; L(0) ≥ 1 by domination, so L(0) = 1. A vertex v that is optimal along λ_n → 0 has f_v(0) ≤ 1 by continuity and ≥ 1 by domination, so its mass is one and f_v(λ₀) < 1 for some λ₀ > 0. f_v is convex, so f_v < 1 on all of (0, λ₀] (mine).
  - (mine) Mass one with full support forces Σa_iT_i = R **pointwise**. So the strict case needs R to be an exact nonnegative combination of menu tests: the thresholds of 785, or 591's averaged rule 1.
  - On [λ₀, H], max L < 1 by compactness. A small ε and a large D keep a uniform contraction κ < 1 on the 2^h term, including below zero with h = λ₀s.
  - Vertex rules have bounded mass M, and 2^(h(s)) ≥ 1 for s ≥ 0. So B ≥ (M−1)/(1−κ) makes F = 1 + B·2^h a supermartingale.
  - Starting at −εb/2 gives mass ≤ 1 + B·2^(−λ₀εb/2) and leaf price ≤ (1−ε/2)b + D + max c. The wording "A = 1" in the post means this contraction, not A > sup L.
- **Scalar transfer.** Group each leaf's word by label. A label with n_i ≥ δb copies uses its hashed cover: degree ≤ (c_i+η)n_i + O(1) and mean ≤ (1 + 2^(−Ω(δb)))p_i^(n_i). Rarer labels use exact tests, adding ≤ K·d_max·δb degree. Choosing η, δ small inside the εb/2 slack gives 1 + 2^(−Ω(b)).
- **Corollary.** Use, per threshold, either T_j (mass q_j/μ, increment c_j − 1) or the constant (mass 1/μ, increment −1). Since R = Σ_j T_j, this is a rule, and L(λ) < 1 follows from the stated inequality. Necessity is menu-only, as the post says.
- **Rate (mine, rough).** The decay is 2^(−λ₀εb/2), and the price bound needs εb/2 ≥ D + max c with D ≳ H·maxΔ²/(2·log₂(1/κ)). For the m = 4 table, λ₀ = ε = .05 gives κ ≈ 2^(−.003), D ≈ 1.5·10³, b ≳ 6·10⁴ and a rate of about 1.3·10⁻³ bits per block. This is before any hashing overhead.
- **Toy LPs (mine, float).** For nested threshold menus, the exact C_b reduces by block symmetry to a word-type × class-type LP. It agrees with the unreduced LP for b ≤ 5 (3×3 toy).
  - Symmetric 2×2, menu {N at 3log₂(8/7), det at 2, 1}: sup L = 1.03534 (at λ = .333), and C_b^(1/b) = 1.0493, 1.0375, 1.03589 at b = 10, 30, 60, decreasing toward sup L. Also C_b ≥ max_λ L(λ)^b at every b ≤ 60.
  - 3×3 thresholds at the table prices (strict case): C_b = 1.615, 1.199, 1.178, 1.162 at b = 1, 10, 30, 48. The best adaptive tree, by DP over all 14 vertex rules, is much worse at finite b: 1.85 at b = 48 and 1.09 at b = 400. So the proof's trees lag general word mixtures at finite b.
- **Relation to 247.** 247's sketch (log F(w) = min_(λ≥0) max_i[log ρ_i − λ(c_i−1)] on this menu, so sup_w E_P w/F(w) = sup_λ L) agrees with this. 766's lower bound is 516's product-weight bound with w the dual of L(λ), for which F(w) ≤ 1 is immediate. 766 adds a one-block formula and a matching constructive upper bound, but only for its menu. 516 covers all degree-≤ b supports but has no finite formula. The symmetric 2×2 toy shows the gap: the menu's rate is 1.0353, while 244 C's non-product cover reaches rate 1 on the same ensemble (= the hub's, per 247).
- 766's last paragraph confirms our 244 D fix: .24 + 1 + .579 = 1.819 < 2.

## 20354785: upper-triangular m×m, m ≤ 8
- **Lemma.** Put r_h = ⌈n(log₂(u_(h−1)/u_h) + η)⌉ checks at each drop, with degree ≤ Σh·r_h. True positives pass. Exactly, mean = (u_D/N)^n + Σ_h[(u_(h−1)/N)^n − (u_h/N)^n]·Π_(h′≥h) 2^(−r_h′) ≤ (u_D/N)^n(1 + D·2^(−ηn)). Summation by parts gives price = Σ_(h<D) log₂(u_h/u_D), so degree upper bounds only raise it. No correlation property is used.
  - (mine) The same proof works when the copies carry different tests with the same u-profile (e.g. 591's B∘g for different g).
- **Flags.** Since UMV is upper triangular, f = Π_((i,j)∈I×J, i≤j)(1 + (UMV)_ij), which has degree ≤ #pairs. A zero I×J block forces rank ≤ (m−|I|) + (m−|J|) = m − s. The column reduction keeps earlier pivot columns (they are unit vectors off the new pivot row), and the conditional column uniformity holds.
- **Enumeration (exact).**
  - The literal reduction (explicit upper-unitriangular row/column operations, final matrix checked to be the partial permutation) over all matrices for m ≤ 5 reproduces the column-by-column counts.
  - An embedded-C enumeration of **all** matrices for m = 4..8 reproduces them too: 2^36 for m = 8, in 6.8 s on 16 threads. So m = 7, 8 rest on direct enumeration, not on the column distribution.
  - The class counts are 15, 52, 203, 877, 4140, 21147: the Bell numbers B_(m+1), as expected for staircase rook placements (from memory).
  - μ = 117/64 (m = 3), 2.583008, 3.374176, 4.192095, 5.030577, 5.885396 (m = 8).
- **m = 4** reproduces exactly: histograms {10:1}, {6:30, 7:20}, {3:312, 4:96, 5:32}, {1:960}; survivors 1023, 974, 584, 64. m = 3: {6:1}, {3:14, 4:4}, {1:56}.
- **Flag degrees.** Every flag [(UMV)_(I×J) = 0] has ANF degree ≤ #pairs: 1,408 flags for m = 3, 380,928 for m = 4. (mine) In fact every one has degree equal to #pairs.
- **Exact histograms, m ≤ 5 (mine).** The B×B orbits are exactly the partial-permutation classes. The least firing-flag bound over the whole coset equals the procedure's value for every class and threshold. So for this flag family the histograms are exact, not just upper bounds.
- **Single-flag alternative (mine).** One flag for the whole complement is worse, e.g. [rank ≤ 2] at m = 4 has degree 5, giving price 4.05 instead of 2.79.
- **Prices.** All 33 entries are valid. Each lemma-priced entry is the round-up to a thousandth of the lemma value, checked by integer 1000th-power comparisons. Examples:
  - m = 3: .136320, 1.549608;
  - m = 4: .014096, .462656, 2.793397;
  - m = 6: .158818, 1.713048;
  - m = 8: .025837, .561884, 3.683214.
  - The top threshold (det) and, for m ≥ 5, the next one use the exact minors cover at price i. Their lemma values (4.242, 5.838, 7.546, 9.334) exceed i.
- **Switches.** All interval endpoints pass, with rigorous intervals. The largest f_j/μ is .999235, .999874, .999701, .999721, .998834, .999520 for m = 3..8. The thinnest margins are 1.26·10⁻⁴ (m = 4, two replaced, λ = .12) and 1.38·10⁻⁴ (m = 4, three replaced, λ = .28).
  - (mine) The switch points are not the break-even points: at m = 3, T₁ is replaced at .08, but replacing pays only above log₂(64/63)/.137 = .166. This is harmless.
  - (mine) The optimal threshold/constant bound is largest at the left end on [λ₁, 3], so the thin margins come from the chosen switch points, not from the menu.
- **(12)** m = 3 passes with thresholds only (.137, 1.55, 3; switches .08, .29, .72), with no orbit mixture.

## 20354591: uniform upper-triangular 3×3
- **(1)** Supports 63, 8, 50, 50, 59; rank counts 1, 17, 38, 8; μ = 117/64. ANF degrees: N 6, A 3, B 4.
  - The complement of C is {d=e=f=0} ∪ {a=b′=d=0}: linear, codim 3, 3. The complement of D is span(8,16) ∪ span(30): codim 4, 5.
  - q ≥ p₁p₂: 25/32 ≥ 49/64 and 59/64 ≥ 465/512. The joint-hash mean bound holds exactly for n ≤ 3 and check counts ≤ 3.
  - Lemma values .136320, 1.424575, 1.068431, .493675 are each strictly below the stated price (and above it minus .001).
- **(2) Rule 1.** Three row operations, three column operations and the antidiagonal reflection are linear bijections that preserve the upper-triangular set and rank. They generate a group of order 128 with 11 orbits:
  - sizes 1 | 8, 4, 1, 4 | 16, 4, 8, 2, 8 | 8 for ranks 0 | 1 | 2 | 3;
  - representatives 1, 2, 4, 8, 9, 12, 17, 18, 33, 41 as stated.
  - Each orbit sum of 4A+B+3C+4D is 4|O|·rank, and the group average equals R at all 64 points.
- **(3)** N + A + C ≥ R pointwise, and C contains all 46 matrices of rank ≥ 2.
- **(4)** The degree control is correct. s < 30 + 2.001 < 33, so a leaf costs ≤ .9995b + 33. The induction and the label-only decisions are fine. Rare labels via exact tests work for any δ < (.0005 − η)/(6K), K the number of labels, once b is large.
- **(5)** The mass sums are 1, 121/117 and 192/117. Rigorous values at λ = 1/4 and 3/4, all below the post's pairs:
  - rule 1: .9981826, 1.0470495;
  - rule 2: .9930296, .9806700;
  - rule 3: 1.3801717, .9762671.
  - The post's method (powers rounded up to millionths, 4000th powers) also passes.
  - With t = 2^(s/4), Σm F(s+Δ) − F(s) = (M−1) + 1000(S₁−1)t + 10(S₃−1)t³. Rule 1 on t ≤ 1: coefficient sum −1.347 < 0. Rule 2 on t > 1: both coefficients negative, value ≤ −7.13. Rule 3 on t² ≥ 2^15: ≤ −7396.
  - (mine) Each rule works well beyond its range: rule 1 for s ≤ 3.8, rule 2 for s ≥ −30.6, rule 3 for s ≥ 21.3. The boundaries are safe.
- **(6)** 2log₂(1000/863) = .425135 < .426 exactly. This resolves the gap we raised in 20354139.
- **(7) The process as stated (mine, float DP over debt; abstract prices).** The normalized tree mass is:

  | b | 2·10³ | 10⁴ | 2·10⁴ | 4·10⁴ | 6·10⁴ | 8·10⁴ | 10⁵ | 2·10⁵ |
  |---|---|---|---|---|---|---|---|---|
  | mass | 2.312 | 1.557 | 1.190 | 1.0220 | 1.0026 | 1.0003 | 1 + 3.4·10⁻⁵ | 1 + 7·10⁻¹⁰ |
  | potential bound | 848 | 422 | 178 | 32.3 | 6.5 | 1.98 | 1.17 | 1.00003 |

  - The measured decay is 1.52·10⁻⁴ bits per block at b = 2·10⁵, approaching .0005·λ* = 1.55·10⁻⁴, with λ* = .3107 the Cramér root of rule 1 (drift −.0499 per block).
- **Caveat.** The leaf degree .9995b + 33 is ≤ b only for b ≥ 66,000. The scalar hashing at the stated prices has rate slacks of at most about 10⁻⁴ bits per copy: (1.425 − 1.424575)/4 = 1.06·10⁻⁴ for B, and about 3.6·10⁻⁵ for D. A label with n copies then adds a factor of about 1 + 2^(−3.6·10⁻⁵·n), so the scalar bound is informative only for b ≳ 10⁶ (rough, mine). Asymptotically nothing is affected.

## Not covered
- There are no formal (Lean) proofs. 766's theorem is checked by hand, with float toy LPs as consistency tests.
- m ≥ 9 is not covered, and neither is the analytic distribution of the partial-permutation costs (the post's open step).
- ANF degrees of flags are checked for m ≤ 4, and coset minima for m ≤ 5. The m = 6..8 histograms rely on the proven pair-count bound (valid upper bounds).
- The scalar hashing overheads are estimated, not simulated. Item (7) and the rate estimates are float or rough.
