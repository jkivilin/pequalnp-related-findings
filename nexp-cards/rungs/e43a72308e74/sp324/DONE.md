# Side project 324: the pair-plane chain in Lean, and C2 for the polynomial basis - results

Executor: Opus subagent, 2026-12-15, 12:13-12:55 UTC (Part B 12:32-12:50, inside its 2-hour cap). Nothing posted, no git, no third-party code; every job under
fate with at most 8G (peak RSS of any job 0.89 GB numerics, 6.77 GB Lean = Mathlib import).
Labels: [Lean] machine-checked; [hand] proof in NOTES.md; [num] numerics only.

## Part A: all nine targets proved in Lean
File lean/pairplane.lean (namespace SP324; Mathlib only; no sorry, no native_decide, no warnings). Check twin
lean/check_pairplane.lean prints the axioms of all 17 main theorems (A1-A9, five Part B lemmas, three for the
optional chain form): each is [propext, Classical.choice, Quot.sound].
Setting exactly as in PLAN section 2 (`K : Type`, `[Field K] [Fintype K] [DecidableEq K]`,
`e : K ≃+ (Fin n → ZMod 2)`, `wt`, `Disj`, `R`, `L`, `Q` verbatim); added only the instance
`instDecidableDisj` (needed for `if Disj ...`) and `R_le` for A9 (the sum of `R` restricted to `wt x + wt (t*x) ≤ w`).

| target | Lean name | status |
|---|---|---|
| A1 (L2 sum rule, R 0, R 1) | `SP324.A1` (conjunction; also `sum_R`, `R_zero`, `R_one`) | proved |
| A2 (unweighted sum rule) | `SP324.A2` | proved |
| A3 (subset-sum form) | `SP324.A3` | proved |
| A4 (L3 second moment and Q 1) | `SP324.A4` (conjunction; `Q_one`) | proved |
| A5 (L1 pair plane) | `SP324.A5` | proved |
| A6 (L5 without chains) | `SP324.A6` | proved |
| A7 (L6 counting) | `SP324.A7` | proved |
| A8 (L8 Markov) | `SP324.A8` | proved |
| A9 (L9 low weight) | `SP324.A9` | proved |

Statement changes: none. A1 and A4 are stated as conjunctions of the plan's two or three equalities.
Method: pair weights are products over coordinates (`W z u v = ∏ cw z (u i) (v i)` with `cw z` = 1, z, z, 0 on
00, 01, 10, 11), sums over F2^n factor (`Fintype.prod_sum`), and `t ↦ t x` is a bijection (`sum_t_all`). One master
identity `sum_t_W` (∑_t ∑_x W z (e x) (e (t x)) = 2^n + (1+2z)^n - (1+z)^n in any commutative ring) gives A1 (z = 1/2),
A2 (z = 1) and A9 (z = X in ℚ[X], then truncated evaluation at 1/2).
Optional chain form of L5, done: `SP324.L5_chain` (t ≠ 1, unit columns t b_k = b_(σ k) for k ∈ U ⟹
(6/5 : ℚ)^|U| ≤ R e t), from `SP324.R_ge_Zi` (R(t) ≥ independence polynomial at 1/4 of the graph {k, σ k} on U) and
`SP324.Zi_bound` (≥ (6/5)^|V| for σ injective on V without fixed points). The proof avoids the path/cycle
decomposition of 321 L5: induction on |V| with the stronger claim Zi ≥ (26/25)(6/5)^|V| when some vertex has at most
one neighbour (1/c + 1/(4c^2) ≥ 1 and 26/25·(1/c) + 1/(4c^3) ≥ 1 for c = 6/5).

## Part B: C2 for the polynomial basis of F2[x]/(x^n + x^k + 1) - not proved; exact reduction and numerics
Proved (any basis unless stated):
- [Lean `sum_sq_sub_one`] Sigma := ∑_(t≠0) (R(t) - 1)^2 = ∑_(c≠0) Q(c); C2 ⟺ Sigma = O(2^n).
- [Lean `R_le_five_fourths`] R(t) ≤ (5/4)^n for t ≠ 0 (Cauchy-Schwarz). Any class S of multipliers adds < |S| (25/16)^n.
  The plan's B1 family x^(±j) therefore adds at most 2n (25/16)^n = o(2^n); no closed form was derived (not needed).
- [Lean `R_sform`] s-form: R(t) = ∑_s 2^(-|s|) [supp((1+t)^-1 s) ⊆ supp s] for t ≠ 1; so R(t) - 1 = ∑_(s≠0) 2^(-|s|)
  [r ∈ V_s], V_s = s^-1 B_supp(s), r = 1/(1+t), and Sigma = ∑_(s,s'≠0) 2^(-|s|-|s'|) (|V_s ∩ V_s'| - 2).
- [Lean `B3`, `card_Slow_le`; asymptotics by hand] multipliers with a disjoint pair of weight ≤ w: Sigma ≤
  |S_w| (5/4)^(2n) + ∑_t R_(>w)(t)^2 and |S_w| ≤ 2^w (A9 right side). With w = 0.05 n the first term is O(n 2^(0.981n)):
  all of 321 F1's heavy families (x^(±j), x^a(1+x^b), inverses) are negligible. C2 ⟺ ∑_t R_(>0.05n)(t)^2 = O(2^n).
- [hand, NOTES B4] per-level reduction: with N_j(t) = #points of level j on the line of t and D_j = C(n,j)(2^j - 2),
  (LB) ∑_(t≠0) N_j(t)^2 ≤ C D_j^2/2^n + C n^c D_j for 0.2n < j < 0.76n implies Sigma ≤ C 2^n (1 + o(1)), i.e. C2.
  The levels j ≤ 0.2n and j ≥ 0.76n are negligible for every basis (max_t N_j ≤ 2(j/2+1) C(n, j/2); entropy check
  F(d) = H(d/2) + H(d) - d < 1 there).
Remaining exact statement (not proved; no tool found): (LB) for 0.2n < j < 0.76n, equivalently a bound
∑ over |s| = |s'| = j of (|V_s ∩ V_s'| - 2) ≤ C D_j^2/2^n + C n^c D_j for the polynomial basis. Why the tried tools stop:
the weight is self-dual under the trace Fourier transform (gives only R_B = R_B*), per-level Krawtchouk transforms lead
back to a signed collinearity count, and counting/shift arguments control only the extreme levels (NOTES B5).
Numerics [num] (num/lev.c enumerates the 3^n disjoint pairs; brute-force check num/check.py ALL PASS n = 6, 7, 9, 10;
every irreducible trinomial with k ≤ n/2 for n = 9..21, k = 1 for n = 22, k = 5 for n = 23; num/out/summary_allk.txt):
- Sigma/2^n: 1.06 (9), 1.14 (10), 1.18 (11), 1.22 (12, 14), 1.20-1.21 (15), 1.17 (17), 1.15-1.16 (18), 1.10 (20),
  1.08 (21), 1.06 (22), 1.054 (23); M2/2^n = 4.049 at n = 23. Different k at equal n agree within 0.014.
- Share of Sigma from x^(±j): 0.25 (10), 0.106 (14), 0.050 (17), 0.023 (20), 0.010 (23); from t or 1/t with ≤ 4 terms:
  0.77 (10), 0.41 (14), 0.081 (20), 0.041 (22). Max R: R(x) = 72.6 at n = 23 against (5/4)^23 = 169.4.
- (LB): at the levels with mass ≥ 1% and j ≥ 0.45 n, |rho_j - 1| ≤ 0.28 (n=11) falling to 0.012 (n=23), where
  rho_j = (∑_t N_j^2 - D_j)/(D_j^2/(q-2)) is 1 in the random model; the excess same-level partners per point
  E_j ≤ 0.692 n (maximum at j = 2, exactly (2n-1)/3 - D_2/(q-2) from shifts when ord(x) > 2n - 2).

## Files (bytes)
NOTES.md, PROGRESS.md, DONE.md; lean/pairplane.lean 51,089 (1,154 lines, sha256 0e3cdd66...), lean/check_pairplane.lean
51,540 (1,172 lines, sha256 a226ba02...); num/lev.c 4,645 (+ binary num/lev), num/check.py 1,976, num/analyze.py 4,976,
num/summary.py 1,537, num/run_lev.sh 436, num/run_allk.sh 301; outputs num/out/ (polyN[_kK].bin per-t data and .lev
per-level sums, analysis_*.txt, summary_allk.txt, run21_23.log, allk.log; 250 MB, mostly n = 22, 23 .bin files).

## Measurements
Lean (`lake env lean` in pequalnp-proofs/lean, /usr/bin/time -v under fate): pairplane.lean 3.53 s wall, 9.20 s user,
peak RSS 6,682,280 kB; check_pairplane.lean 3.67 s, 9.26 s user, 6,678,700 kB (earlier runs of the same file 3.80 s;
the A1-A9 part alone 2.89 s, 6,740,608 kB; the RSS is the Mathlib import).
Numerics: lev n = 20 10.7 s, n = 21 37 s, n = 22 131 s, n = 23 443 s (4 threads, peak RSS 0.89 GB); all-k n = 9..21
95 s, 0.21 GB; brute-force check n = 10 under fate.

## Open points
- C2 for the polynomial basis: open; the exact remaining statement is (LB) for 0.2n < j < 0.76n (or any of the
  equivalent forms in NOTES B5).
- B4 (Minkowski reduction) and B4 (d) (extreme levels) are by hand, not in Lean; the entropy bounds are hand plus a
  0.001-grid check.
- No closed form for R(x^j) (the plan's B1); not needed for C2 because of the (5/4)^n bound.
