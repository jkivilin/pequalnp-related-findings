# Symmetric m×m scalar domination: check of 20354266 (working note)

Written 2026-12-13. Posted as comment 20354819 in #222676. Scope: pjscruggs 20354266 (b uniform symmetric binary m×m matrices; degree-b scalar
supports dominate Π rank pointwise at cost ratio 1 + 2^(−Ω_m(b))). No ETH/SETH premises. Only literature: MacWilliams' count
of symmetric matrices by rank (from memory), used as a cross-check and confirmed by enumeration. "(mine)" marks my additions.
Inequalities were decided exactly: rationals, integer powers, or rigorous log intervals (300-bit atanh series, directed rounding, tail bound).

| script (side-project245_workdir/) | checks | status |
|---|---|---|
| a_mod4.py 7 | mod-4 lifts, ANF degree of every threshold, k-space equations, involution pairs, rank law; m ≤ 7 | ALL PASS (69 s) |
| c_ineq.py 300 | every numerical claim (3 ≤ m < 64, the m ≥ 64 chain); (mine) direct scan 64 ≤ m ≤ 300 | 740/741 (the fail is caveat 4b) |
| d_base.py | both full-rank bases; the code lemma on the actual 3×3 determinant | 13/13 (24 s) |

## Verdicts

| claim | verdict |
|---|---|
| (1) [rank ≥ m−1] has binary degree ≤ m+1 via (K+G)/2 mod 2 | **correct**; tight (exact degree m+1 for m = 3..7) |
| (2) D_2 = m+1; D_k = km − C(k,2), k ≥ 3 | **correct** as upper bounds; not tight for k ≥ 3 (mine) |
| (3) p(m), q_t, ratio and p recursions | **correct**, exact against enumeration for m ≤ 7 |
| (4a) both inequalities, 3 ≤ m < 64 | **correct**; thin (max I1 = .99570, max L = −3.8e−4) |
| (4b) m ≥ 64 chain | **correct with a caveat**: "adding k = 2 keeps it below .37(m−1)" fails at m = 64 with the post's own series log bound; it holds with the exact log, and the real B(64) = .3632 |
| (5) code-lemma price e + (m−e)·log₂(1+η/p); both bases | **correct** |
| layer test, pointwise domination, overall claim | **correct** (by hand); 2^(−Ω(b)) is very slow, ~1–3·10⁻⁶ bits/block at m = 8 and 63 |

## 1. The mod-4 degree saving (main): correct
- **Re-derivation.** K = Σ_v Π_i [(Sv)_i = 0]. Mod 4, parity(y) ≡ Σy + 2e₂(y), so each zero test is a_i + 2Q_i (deg ≤ 1, ≤ 2) and
  Π(a_i + 2Q_i) ≡ Πa_i + 2Σ_i Q_iΠ_(j≠i)a_j has degree ≤ m+1.
  - G: σ and σ⁻¹ give equal products on symmetric S, so mod 2 only involutions survive; their monomials m_σ are distinct.
    N − 2C(N,2) = N(2−N) ≡ [N odd] mod 4.
  - In an overlay, the degree-2 vertices form c alternating cycles or loop-ended paths, each with exactly 2 colourings; the common
    parts are forced. So each union comes from exactly 2^(c−1) unordered pairs, only c = 1 survives mod 4, and it uses ≤ (m−v)+(v+1) variables.
  - K+G ≡ 2, 2, 0 (mod 4) at rank m, m−1, ≤ m−2. Möbius coefficients of a pointwise-even function are even, so P/2 is integral.
- **Brute force (a_mod4.py, all 2^(m(m+1)/2) matrices).**
  - The unique multilinear lifts mod 4 (Z/4 Möbius) have degree m (K) and m+1 (G) for m = 3..7. Claim: ≤ m+1.
  - All Z/4 coefficients of K+G are even, and (K+G)/2 mod 2 equals the GF(2) ANF of [rank ≥ m−1], coefficientwise and pointwise.
  - ANF degree of [rank ≥ m−1]: exactly 4, 5, 6, 7, 8 for m = 3..7, so m+1 is tight.
  - The explicit lift Σm_σ + 2Σ_(c=1 unions) x^U equals the Möbius lift of G (m ≤ 6).
  - Every union has exactly 2^(c−1) pairs and c = 1 unions use ≤ m+1 variables, for m ≤ 8 (m = 8: 764 involutions, 184,786 unions).
    Unions with c ≥ 2 reach 12 > m+1 variables, so the mod-4 cancellation is needed.

## 2. k-space degrees: correct upper bounds
- For every k-subspace V ⊆ F₂^m (all, m ≤ 7), SV = 0 is exactly km − C(k,2) independent equations on the symmetric entries.
  [t,k]₂ is odd for 0 ≤ k ≤ t ≤ 64. So Σ_V [V ⊆ ker S] mod 2 = [nullity ≥ k] has degree ≤ km − C(k,2).
- **(mine) Exact ANF degrees of [nullity ≥ k], k = 1..m:** m=3: 3,4,6; m=4: 4,5,8,10; m=5: 5,6,10,12,15; m=6: 6,7,12,14,18,21;
  m=7: 7,8,14,16,21,24,28. They fit ⌈k/2⌉·m + [k even]·k/2 (observed for m ≤ 7, not proved).
  So D_2 = m+1 is exact, but D_k is loose for 3 ≤ k < m (e.g. 2m vs 3m − 3 at k = 3, m ≥ 4) and tight at k = m. Sharper prices would widen the margins below.

## 3. Probabilities: correct
- The rank counts (e.g. m = 5: 1, 31, 620, 4340, 13888, 13888) equal 2^(m(m+1)/2)·q_(m−r) for m = 3..7.
  p = 7/16, 7/16, 217/512, 217/512, 27559/65536.
- Exact for 0 ≤ m ≤ 64: Σq_t = 1, the ratio formula, p(m) = (p(m−1) + q₁(m−1))/2, q₁(m−1) = p(m−2)(1 − 2^(−(m−1))), and
  closed form = MacWilliams (from memory).
- The adjoin-a-row argument re-derives. Nonsingular S′: ½ over the corner. Nullity 1: nonsingular iff v ∉ w^⊥ (½). Nullity ≥ 2: singular.

## 4. Inequalities
**(4a) 3 ≤ m < 64 (c_ineq.py [A]): all 61 pass.**
- **Code price.** 4·7⁵ > 9⁵ (m = 3); 2 > (1 + 2^(−m)/p)⁴ (m ≥ 4).
- **I1.** Max .995701 at m = 8 (rigorous); .997313 with the post's log bound (< .998 ✓, margin .0007).
- **L(x) < 0.** Three ways: rigorous interval, exact integer powers (unrounded p, μ), and the post's 10⁻⁶ rounding.
  - (mine) Closed form: 2^L = m^x(m−1)^(1−x)·p^y·(x−y)^(x−y)/((1−y)^(1−y)·x^x·μ). With x = X/Q, y = Y/Q, test
    m^X(m−1)^(Q−X)p^Y(X−Y)^(X−Y)Q^Q < (Q−Y)^(Q−Y)X^Xμ^Q, Q ≤ 6225.
  - y < x and d < m, so L′ = log₂((m/(m−1))(1 − y/r)) < 0 on [x, 1].

  | m | x | d | d − code bound | B | I1 | L(x) |
  |---|---|---|---|---|---|---|
  | 3 | .75 | 2.4 | .0374 | .45345 | .94009 | −.02132 |
  | 4 | .75 | 3.25 | .0574 | .47027 | .99147 | −.02136 |
  | 8 | .67 | 7.25 | .2367 | .42403 | .99570 | −.00411 |
  | 9 | .64 | 8.25 | .2433 | .41630 | .97337 | −.00039 |
  | 63 | .64 | 62.25 | .2500 | .36329 | .99198 | −.00038 (max) |

**(4b) m ≥ 64 (c_ineq.py [B]).** Each item below checks ✓:
- p(63) = .419422442, so p ∈ (.4194224, .4194225) for all m ≥ 64. q₁ ≤ p(m−1) < .42, then ratios ≤ 1/3, 1/7, 1/15, 1/31.
- E[nullity] ≤ .765557, so μ > m − .77. Tails τ₂, τ₃, τ₄ ≤ .161378, .021378, .0013778. The k ≥ 3 price sum is ≤ .102522m < .104m.
- **Caveat.** The k = 2 step (m+1)·log₂(1/.838) + .104m < .37(m−1):
  - with the post's series bound .256362, 23.3195 > 23.31 at m = 64 (holds only for m ≥ 65);
  - with the exact log .254978, 23.2296 < 23.31 (holds for m > 56.7).
  - So B < .37 is true; (mine) the direct rigorous value is B(64) ≤ .363161.
- Prefixes: shorter ones ≤ .208, and tiny below m/2. I1 ≤ .66·.91 + .37 = .9706.
- Truncation: 2e+2−m > .8m; e^(−.18·64) < .001; the exact Bin(m,½) tail is ≤ .047·e^(−.18m) (64 ≤ m ≤ 400);
  price < .91m (log₂(1 + .001/.4) ≤ .003602).
- **Final display.** .972055 < .973 at m = 64 (thin), decreasing in m. (mine) Re-derivation:
  - (x−y)^(x−y)/(x^x(1−y)^(1−y)) ≤ (x−y)^(−y), since (1−y/x)^x ≤ e^(−y) ≤ (1−y)^(1−y);
  - (m/μ)^m ≤ exp(.77/(1−.77/m)) and (1−1/m)^(.34m) ≤ e^(−.34).
- **(mine) Direct rigorous scan, 64 ≤ m ≤ 300.** B ≤ .363161, I1 ≤ .960016 (both worst at m = 64); m·L(.66) ≤ −.0964 … −.1042.

## 5. Code-lemma price and bases: correct
- **The price.** The degree is en + (m−e)t. The mean error is ≤ 2^(−t)((p+η)^n − p^n) (union bound over T ∈ ker M∖0; independent blocks and bases).
  On an all-full input P_M = [Q-columns independent], so failure ≤ 2^(−t)(E 2^|Q| − 1) ≤ 2^(−t)((1+η)^n − 1).
  So t ≈ n·log₂(1+η/p) + εn gives any price above e + (m−e)log₂(1+η/p).
- **Brute force (d_base.py).**
  - Shifted diagonal, m = 3, 4, 5: for every shift, det + Π(S_ii+s_i) has ANF degree exactly m−1, and each S errs for exactly one shift (η = 2^(−m) pointwise).
  - Truncation, m = 4, 5, 6, every e < m: degree ≤ e, and max_S Pr_s[error] ≤ Pr[Bin(m,½) ≥ 2e+2−m] (equal except m = 6, e = 3, 4).
  - 3×3 determinant, n = 2, t = 1, 2, 3, all shifts and all M: degree ≤ 2n + t.
    All-full failure 1/8, 33/512, 67/2048 ≤ 17/128, 17/256, 17/512; mean error 1873/32768, 3921/131072, 8017/524288 ≤ 1/16, 1/32, 1/64.

## Layer test and domination (by hand): correct
- **Low layers.** A uniform successful threshold per block has mean price ≤ B (non-full) or ≤ ((m−1)B + d)/m (full), so the total is ≤ b·I1
  with ≤ xb full blocks. Hoeffding (bounded prices) keeps 1 − 2^(−Ω(b)) of the successful strings at each input.
  Hash tests pass deterministically on successful blocks; the code-lemma group fails with probability ≤ 2^(−εb) per all-full input and is rescaled.
  So domination is pointwise, not on average.
- **High layers.** The averaged ⌊yb⌋-position test is ≥ (1 − fail)·C(u,l)/C(b,l) on layer u, scaled to m^u(m−1)^(b−u) ≥ Π rank;
  the exponent is L(r) + o(1), with L decreasing. Zero-rank inputs need nothing.
- Symmetric ensembles were outside 20353424/20353462 (our 242); this post covers m ≥ 3.

## Rates (mine, float, c_ineq.py [D])
- **Low layers.** The margin 1 − I1 is .0599, .0085, .0043, .0080, .040 at m = 3, 4, 8, 63, 64. A Cramér estimate
  margin²/(2·Var price), before the slack δ, gives 3.7e−3, 4.0e−5, 3.4e−6, 1.1e−6, 3.0e−5 bits/block for the discarded mass.
  (1.1e−4 at m = 9, 4.2e−6 at m = 32.) The overhead only approaches 1 around b ≈ 10⁶–10⁷ at m = 8 and m ≈ 32..63.
- **Other rates.** High layers |L(x)|: .021 (m = 3, 4), 3.8e−4 to 1.0e−3 (9..63), 1.5e−3 (64). Code-lemma slack: .037 bits per full block (m = 3), .24–.25 (m ≥ 9).
- Better x values, or the exact D_k (m ≤ 7), would widen the margins. I did not optimize them.

## Not covered
- **m = 2 (outside the post).** The uniform symmetric 2×2 ensemble is the symmetric triple (three independent entries), settled separately by 20354035 (verified in project 244). This scheme alone does not reach it: D₂ = m+1 = 2m−1 saves nothing. (mine, float) With the shifted-diagonal base,
  d > 1.585 forces x < .838 from I1, while L(x) < 0 needs x > .860, so the scheme does not reach m = 2.
- No proof of the exact D_k pattern. No brute force beyond m = 7 (mod-4 lemma) or m = 8 (pair counts).
- Concentration and layer averaging are checked by hand only; no certified finite-b overhead.
- General affine dependencies and higher-degree matrix families (left open by the post too).
