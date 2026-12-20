# SP365 notes

Source: Xiao, arXiv 2612.22450 v1, local copy `side-project349_workdir/papers/arxiv_2612.22450.txt`
(page numbers are the printed pdf pages; Appendix B is pp. 14-15, text lines 666-778).
No repository and no web source was opened. 364's Lean files are used read-only.

## Appendix B as a list of claims (read completely before formalizing)

Setting: A is the normalized complex Hermitian Gaussian matrix of Section 5 (364's `gueLaw b`),
λ1 ≥ λ2 ≥ ... its eigenvalues, η = b^(-0.48).

- **B0** (p. 14, Prop. B.1). Pr{λ1 ≥ 1, ‖A‖op ≤ 4, λ1 − λ2 ≥ b^(-0.77)} = 1 − o(1).
  The first two parts are proved in 364 (`hypNorm_holds`); only the gap is open here.
- **B1** (p. 14, "unitary tridiagonalization", [8, Cor. 2.3]). The eigenvalues of A have the law of the
  eigenvalues of a real symmetric tridiagonal matrix T with independent entries: diagonal N(0, 1/b),
  subdiagonal sqrt(Y_j / b), Y_j a sum of j mean-one exponentials ("in reverse order").
  Construction: expose the first column, rotate its tail onto the first coordinate of the remaining
  block; the remaining block is independent of the column and invariant under the rotation; repeat.
  Depends on: unitary invariance of the law, independence of first row/column and minor (364:
  `conjL_preserving`, `splitL_preserving`).
- **B2** (p. 14). Pr{|sqrt(Y_j) − sqrt(j)| > t} ≤ 2 e^(−t²); "the Chernoff exponent at j u² is
  j(u² − 1 − 2 log u) ≥ j(u − 1)²".
- **B3** (p. 14, (B.1)). With J the zero-diagonal tridiagonal matrix with off-diagonals sqrt(j/b),
  j = 1..b−1, and μ_i its eigenvalues in decreasing order: max_i |λ_i − μ_i| ≤ η except on an event
  of probability smaller than any inverse polynomial. Proof: t = η sqrt(b)/3 in B2, Gaussian tail on
  the diagonal, absolute row sums of T − J at most η, "the eigenvalue variational principle"
  (Weyl's inequality for all eigenvalues). Depends on B1, B2.
- **B4** (p. 14). Subdiagonal entries positive a.s., so T has a simple spectrum. (Not needed by the
  rest of the proof; we do not use it.)
- **B5** (p. 14). ‖J‖ ≤ 2; a unit vector constant on the last ⌊b/4⌋ positions has Rayleigh
  quotient > 3/2. (Gives the two norm statements; 364 already proved them another way.)
- **B6** (p. 14). E λ1 ≤ 2 + O(η), "using E tr(A²) = b and Cauchy–Schwarz on the exceptional
  event". Depends on B3, B5.
- **B7** (p. 14-15). p_j = monic char. polynomial of the leading j×j block of J: p_0 = 1, p_1 = z,
  p_j = z p_{j−1} − ((j−1)/b) p_{j−2}, p_j' = j p_{j−1}; hence p_b'' − b z p_b' + b² p_b = 0.
- **B8** (p. 15). m(z) = p_b'/(b p_b) = (1/b) Σ 1/(z − μ_i) (z > 2) satisfies m² − z m + 1 = −m'/b
  and −m' ≤ m/(z − 2); at z = 2 + 2η: (m − 1)² ≤ (2η + 1/(2bη)) m, so m ≥ 1 − O(sqrt η).
  Depends on B5, B7.
- **B9** (p. 15). On the event (B.1): λ1 − λ_i ≤ 2 + 2η − μ_i, so
  Σ_{i≥3} (λ1 − λ_i)^(-1) ≥ b m(2 + 2η) − 1/η ≥ b − O(b^0.76); also in expectation (nonnegativity on
  the exceptional event). Depends on B3, B5, B8.
- **B10** (p. 15). In a Hilbert–Schmidt orthonormal basis H_a, A = Σ x_a H_a with x_a i.i.d.
  N(0, 1/b); f = λ1 is convex, positively homogeneous, Lipschitz; at a simple spectrum
  ∂_a f = v1* H_a v1, ∂_a² f = 2 Σ_{i≥2} |v_i* H_a v1|² / (λ1 − λ_i), and Σ_a |v_i* H_a v1|² = 1.
- **B11** (p. 15). E ∂_a² f ≤ b E(x_a ∂_a f) (second differences, Fatou, one integration by parts);
  Σ_a x_a ∂_a f = f a.s. (Euler); hence E Σ_{i≥2} (λ1 − λ_i)^(-1) ≤ [2b] E λ1 ≤ b + O(bη).
  Depends on B10, B6.
- **B12** (p. 15). Subtracting B9 from B11: E (λ1 − λ2)^(-1) = O(b^0.76); Markov gives
  Pr{λ1 − λ2 < b^(-0.77)} = O(b^(-0.01)). Depends on B9, B11.

## Checks of the claims (by hand, before formalizing)

All claims check by hand except one printed constant:

- **B11, p. 15, display "E Σ_{i≥2} (λ1 − λ_i)^(-1) ≤ 2b Eλ1 ≤ b + O(bη)"**: with
  Σ_a ∂_a² f = 2 Σ_{i≥2} (λ1 − λ_i)^(-1) and Σ_a E ∂_a² f ≤ b E f, the middle term is (b/2) E λ1,
  not 2b E λ1; with 2b the second inequality (b + O(bη)) fails, since E λ1 ≈ 2. The right-hand side
  b + O(bη) that the proof uses is what (b/2) E λ1 gives, so the conclusion is unaffected. Reading:
  misprint. Marked for a second reader; no conclusion about the paper drawn from it.
- B2: u² − 1 − 2 log u − (u − 1)² = 2(u − 1 − log u) ≥ 0. Correct.
- B7: p_j' = j p_{j−1} by induction; then (b − 1) p_{b−2} = b (z p_{b−1} − p_b) gives the ODE.
- B8: (m − 1)² = (z − 2) m + S2/b² with S2 = Σ (z − μ_i)^(-2) ≤ b m/(z − 2). Correct.
- B9: Σ_{i≥3} 1/(2 + 2η − μ_i) = b m − 1/(2+2η−μ1) − 1/(2+2η−μ2) ≥ b m − 1/η. Correct.
- B12: Markov: Pr{λ1 − λ2 < g} ≤ g E(λ1 − λ2)^(-1). The rate is b^(-0.01): explicit δG is only
  small for astronomically large b (see Part N).

## How the formalization deviates from the paper's route (same structure, different tools)

- B10/B11 (upper estimate, `upper_estimate`) are proved without derivatives or Euler's identity:
  for independent Gaussian noises ξ, ξ' with the same law, ξ + τξ' has the law of sqrt(1+τ²) ξ, so
  by homogeneity E[f(ξ+τξ') + f(ξ−τξ') − 2f(ξ)] = 2(sqrt(1+τ²) − 1) E f ≤ τ² E f. Pointwise, the
  Rayleigh quotients of v1 ± τ y (y = Σ_{i≥2} c_i v_i, c_i = v_i* H v1 /(λ1 − λ_i + ε)) give the
  exact bound f(A+τH) + f(A−τH) − 2f(A) ≥ 2τ² S_ε/(1 + τ² Y_ε) (`second_diff`), S_ε =
  Σ_{i≥2} |v_i*Hv1|²/(λ1−λ_i+ε), Y_ε = Σ_{i≥2} |c_i|²; E_H |v_i* H v1|² = 1/b (`bilin_sq_integral`),
  and τ → 0 by dominated convergence and Fatou (`Gq_tendsto`). No fourth moments, no simple-spectrum
  assumption, no eigenvector measurability. Result: 2s E Σ_{i≥2} 1/(λ1 − λ_i + ε) ≤ E λ1, i.e.
  (b/2) E λ1 for s = 1/b.
- B1 (`coupling`): for every measurable F ≥ 0 on matrices invariant under conjugation by unitaries
  fixing e0 (`Inv0`), ∫ F(A) = ∫ F(T(ξ)) over the same Gaussian noise, T(ξ) the recursive arrow matrix
  with corner ξ_00 and arrow entry the norm of the rest of the first row. Proof by induction with
  364's `splitL_preserving`, a rotation of the first row onto e0 and unitary invariance of the minor.
- B2/B3: the norm of the rest of row k is the square root of a sum of 2k squared N(0, s/2) variables;
  `chi_dev`: P(|sqrt(Σ) − sqrt(k s)| > t) ≤ 2 exp(−t²/s) (Chernoff, both tails), diagonal
  `gauss_abs_tail`. Good event (`GoodSet`, δ = η/3 per row): failure ≤ b(2e^(−bη²/18) + 2e^(−bη²/9))
  (`good_prob`). On it |x*(T − J)x| ≤ 3δ|x|² (`qf_tri_sub`, a recursive row-sum bound for arrows), and
  Weyl's inequality both ways (`ev_close`) gives |λ_k(T) − μ_k| ≤ η for all k.
- B5: |x*Jx| ≤ 2|x|² by the same recursion (`qf_Kmat`), so μ_k ≤ 2 (`ev_Kmat_le`). The 3/2 statement is
  not needed.
- B6 (`ftop_bound`): E λ1 ≤ 2 + η + η/2 + (b/(2η)) P(λ1 > 2+η), from |λ1| ≤ ‖A‖_F,
  sqrt(x) ≤ x/(2K) + K/2 with K = b/η, E ‖A‖_F² = b (`frob_integral`) instead of Cauchy–Schwarz.
- B7/B8: charpoly(J) is the scaled Hermite polynomial q_b (`charpoly_Kmat`, by Laplace expansion of
  the arrow, `det_arrowR`); q_{n+1}' = (n+1) q_n, s q_n'' = X q_n' − n q_n (`hq_deriv`, `hq_ode`).
  The Riccati identity s(S1² − S2) = t S1 − n (`riccati`) comes from evaluating q', q'' of the product
  formula at t (no derivative of m in t is used). With S2 ≤ S1/(t−2): S1 ≥ b(1 − sqrt(c)),
  c = (t−2) + 1/(b(t−2)) (`S1_lower`).
- B9 with ε > 0 (`rest_good`): on the good event λ1 − λ_k + ε ≤ z − μ_k, z = 2 + 2η + ε, and the two
  dropped terms are each ≤ 1/(2η + ε). In expectation (`rest_integral`): ≥ X − b P(bad).
- B12 (`markov_gap`, `gap_core`, `hypGap`): with ε = gap, P(λ1 − λ2 < gap) ≤ 2 gap E[1/(λ1−λ2+gap)],
  giving `gapDelta b gap η` = 2 gap (3bη/4 + b sqrt(2η + gap + 1/(b(2η+gap))) + 2/(2η+gap)
  + b pBad + b² pBad/(4η)), pBad = b(2e^(−bη²/18) + 2e^(−bη²/9)). Valid for every b ≥ 2, gap > 0,
  η > 0. Main term 2√2 b^(1 − γ − θ/2) for gap = b^(−γ), η = b^(−θ).
- The a.s. simple top eigenvalue (needed for HypHaar) follows from the upper estimate:
  1/ε ≤ Σ_{i≥2} 1/(λ1 − λ_i + ε) on {λ1 = λ2}, so Pr{λ1 = λ2} ≤ ε (b/2) E λ1 for all ε > 0.

## Part N: the parameter family (N1)

y = b^(1/80), b ≥ 10^160 (y ≥ 100). gap = y^-63 = b^-0.7875, η = y^-38 = b^-0.475,
mu = y^-71, eps0 = 1/(15y), r1 = 1, r2 = y, t1 = 1/10, t3 = 1/200, β = π/(60q), h0 = 1/10,
t0 = 1/100, K = ⌈b/100⌉, L = ⌊y^7/(2·10^11)⌋ = ⌊b^(7/80)/(2·10^11)⌋ (= 500 at b = 10^160).
The paper's exponents (gap b^-0.77, η = b^-0.48) also fit GbNum and DelocNum (any gap exponent
γ < 1 does, with L ~ sqrt(gap·b)/log b); powers of y = b^(1/80) were chosen so that every condition
is a polynomial inequality in y. How crude: log y ≤ y and r2 = y (instead of sqrt(2 log b)) cost
about a factor b^(1/80)·log b in L; the constant 2·10^11 in L comes from sin(π/120) ≥ 1/60 and
h0 = 1/10; the budget is proved as ≤ 0.14 (topFail + normFail ≤ 10^5/b, gapDelta ≤ 0.11,
delocBound ≤ 0.011, δF ≤ 0.011), far from tight (gapDelta is really ≈ 4/y² ≤ 4·10^-4).

## Findings

- B11 misprint (above), marked for a second reader.
- Lean technicality: elaborating `hypGap` at gap = 1/y^63 exceeds the default `maxRecDepth`
  (unfolding of `y ^ 63` during unification); `tseitin_Gb_lower` is compiled with
  `set_option maxRecDepth 10000 in`, and the linter `constructorNameAsVariable` (which overflows on
  the same terms) is switched off in parts N2/N3. Neither affects what is proved.

## Erratum (nightly review 2026-12-20)
The remark that Xiao p. 15 (B11) misprints "2b E lambda_1" for (b/2) E lambda_1 is withdrawn. The PDF prints (b/2) E lambda_1 as a small stacked fraction; "2b" came from text extraction (pdftotext). Nothing else changes.
