# 360 DONE, part 1 (q = 2): Lemma 0, Theorem A, Proposition 1 in Lean (2026-12-18 15:22)

Executed by Fable. Start 2026-12-18 15:13 (PROGRESS.md), part 1 finished 2026-12-18 15:22. Nothing posted.
File: lean/DecoderQ2.lean (namespace SP360, imports Mathlib only), log lean/DecoderQ2.log (exit 0),
sha256 in lean/DecoderQ2.lean.sha256. No sorry, no native_decide, no axiom declarations; every theorem
below prints [propext, Classical.choice, Quot.sound].
The statements are deterministic. The spectral hypotheses are explicit hypotheses on one matrix; nothing
is proved about random graphs or random signings, and nothing about proof complexity.

## Statements (by-hand source: side-project352_workdir/THEOREMS.md Sections 0-1; 351 NOTES Section 1)
- lemma0: Lemma 0, real symmetric case, conclusion (i). qf, del, mass, Phi, IsMaximiser are defined in
  the file. Hypotheses: A symmetric, A v = lam1 v, |v| = 1, lam1 > 0, Delta >= 0, the form is at least
  -Delta |x|^2, the form is at most lam1 (v.x)^2 + lam2 (|x|^2 - (v.x)^2), mass of every 4L coordinates
  of v at most mu, E0 = (2 lam1 + Delta) mu < lam1, A' = A off I x I, |I| <= 2L, w a unit maximiser of
  Phi_{A'} with 2L deletions. Conclusion: a sign omega with v.x >= 0 and lam1 a + (lam1 - lam2) b <= E0.
- dist_bound, far_count, lemma0_count: conclusion (ii) in counting form.
- theoremA_core: sign patterns of the two maximisers agree, after one global sign, outside at most n/20
  coordinates, under condition (A) in the form |Small| + 2L + 2 n rho E0 / eps0^2 <= n/20.
- small_of_cond: condition (A) implies E0 < lam1 (the first lines of the by-hand proof).
- theoremA: on a SimpleGraph G, for every spectral decoder s, the labeling c is L-good
  (LGood: for every a supported on at most L edges, s(c + a) - s(c) is constant outside n/20 vertices).
- signedAdj_low: (F1) from a degree bound. ends_card, signedAdj_agree: (F4). signedAdj_gauge: (F2).
  const_of_edges: (F3).
- exists_maximiser: maximisers exist (compactness), for a nonempty vertex set.
- eqDecoder: the decoder of 351 Section 10 (chosen maximiser on a chosen representative of each gauge
  class, labels shifted by the gauge). eqDecoder_spectral: it is a spectral decoder.
  eqDecoder_equivariant: on a connected graph, s(c + B^T h) = s(c) + h up to a constant (Xiao (4.1)).
  theoremA_eqDecoder: Theorem A for it.
- prop1: Proposition 1 of 351 in matrix form: representatives g_e of support <= sigma with
  sum_{e at w} g_e = 1_w + k_w 1 for all w, and at most Delta edges per vertex, force
  Delta sigma >= n - 1. The step from "additive and equivariant s" to these equations is one line by
  hand and is not formalized.

## Findings from the formalization (differences from the by-hand statements)
1. Zero coordinates. A decoder that "reads labels off a maximiser" must be left free on zero
   coordinates: the equivariant decoder s(c0 + B^T g) = a + g does not equal the sign labels of
   D_g w(c0) where w(c0)_i = 0. IsSpectralDecoder is stated accordingly, and the theorem still holds
   because zero coordinates are in the counted set. The by-hand proof says this in its last sentence;
   the formal statement makes it a hypothesis shape.
2. Unnecessary: lam1 >= 1 in (S1). Only lam1 > 0, lam2 < lam1, rho lam1 >= 1 and rho (lam1 - lam2) >= 2
   are used.
3. Unnecessary: tau. The condition uses the number of small coordinates directly.
4. Unnecessary: any property of A' other than agreeing with A off I x I (not even symmetry), as the
   by-hand remark already says.
5. The second eigenvalue enters only through one inequality for the quadratic form (Spectral.top), which
   is equivalent to "the form is at most lam2 on the orthogonal complement of v". No spectral theorem is
   used.
6. Goodness holds for every perturbation a whose support has at most 2L endpoints (theoremA_ends), a
   weaker hypothesis on a than "at most L edges"; LGood is stated with edges, as in Xiao.

## Added after the Opus review of part 1 (2026-12-18 15:29)
The review (by an Opus xhigh reviewer, reported by the coordinator) found nothing blocking: it compiled
the file under autoImplicit false, confirmed the definitions against 352 Sections 0-1 and 351 Section 10,
LGood against Xiao (4.2) at q = 2, findings 1-5, and non-vacuity (K_n with all signs +, n >= 1000 L).
- theoremA_ends: finding 6 as a theorem.
- theoremA_cond: Theorem A with condition (A) as the only smallness hypothesis: E0 < lam1 from
  small_of_cond, lam2 < lam1 from 2 <= rho (lam1 - lam2), the lower bound of the form from the degree
  bound. Remaining hypotheses: unit top eigenvector, lam1 > 0, degree bound, Spectral.top, the mass bound.
- Spectral.top is equivalent by hand to "lam2 is at least the second eigenvalue", so it is a weaker
  hypothesis than naming lam2 the second eigenvalue. No lemma links it to Mathlib's eigenvalues.
- Labeling is Sym2 -> Bool, so labelings also have values off the edges; these are ignored by signedAdj
  and by supp. To plug into Xiao's Lemma 4.2, which lives on (Z/2)^E, a restriction lemma is still needed.

## Part 2 (q >= 3): Theorem B, deterministic part (state of 2026-12-18 15:39, after the second Opus review)
File: lean/DecoderQ.lean (namespace SP360C, Mathlib only), log lean/DecoderQ.log (exit 0), sha256 file.
Standard axioms only; no sorry, no native_decide. The second review (Opus xhigh, reported by the
coordinator) confirmed the core, lemma0, arg_close, QLab as a form of (Z/q)^E with Xiao's orientation,
IsPhaseDecoder against (B1)-(B4), and non-vacuity (K_n, c = 0, q = 3, n = 2700, L = 1); its fixes 1, 2
and 4 are applied below.
- lemma0: Lemma 0 for Hermitian matrices, conclusion (i), with a unit complex scalar omega making
  v^* x real and nonnegative. dist_bound, far_count, lemma0_count: conclusion (ii) in counting form.
- arg_near_one, arg_close, arg_mul3: the argument lemmas.
- theoremB_core: Steps 4 and 5, with NO rounding rule: outside at most n/20 coordinates both
  phase-fixed vectors are nonzero and strictly inside sectors k and k' with k' - k = t.
- phase_step: Step 3; it produces the phase hypotheses of theoremB_core.
- Graph form: QLab (functions on ordered pairs with values in Z/q), Anti, phaseAdj, phaseAdj_herm, suppQ,
  endsQ, endsQ_card, phaseAdj_agree; Jq z = |z| (z/|z|)^q, H, H_smul.
- IsPhaseDecoder now takes an explicit selection W of a maximiser for every labeling. W is a parameter,
  so it cannot depend on (alpha, e). Labels are read from gamma_c * W c.
- LGoodQ (Xiao (4.2)); theoremB_graph: under the spectral hypotheses, condition (D) in counted form and
  the three events as hypotheses, c is L-good for every phase decoder. The event E_U (hypothesis hU) is
  stated only for the selected maximiser W(c + a) and only for perturbations a on at most L edges
  (and a = 0), which is the family the by-hand union bound runs over.
- phaseAdj_low (F1), small_of_condD (E0 < lam1 from (D)), theoremB_cond: Theorem B with (D) as the only
  smallness hypothesis; the gap follows from 2 <= rho (lam1 - lam2).

## Part 2, the decoder itself (2026-12-18 15:44)
- exists_maximiser (complex sphere), gaugeQ, flipQ, phaseAdj_gauge (F2), qf_gauge, Phi_gauge,
  isMaximiser_gauge, H_gauge (H(D_g w) = H(w)), const_of_edges (F3).
- root_arg_small, sector_unique: sectors are unique modulo q (for q >= 2).
- exists_phase, gammaSel: the phase of (B2). roundQ: the rounding rule of (B3), with roundQ_eq.
- gaugeSetoidQ, repQ, wselQ, gaugeOfQ; Wsel: the selection of a maximiser for every labeling, built from
  the chosen maximiser on the representative of the gauge class; it does not involve (alpha, e).
- phaseDecoder: the decoder of 352 Section 2.1, (B1)-(B4).
  phaseDecoder_isPhaseDecoder: it is a phase decoder with selection Wsel (q >= 2).
  phaseDecoder_equivariant: on a connected graph, s(c + B^T h) = s(c) + h up to a constant, on every
  input (Xiao (4.1)).
  theoremB_phaseDecoder: Theorem B for it, with condition (D) as the only smallness hypothesis and the
  three events as hypotheses; E_U now refers to Wsel.

## Theorem B: status of the probabilistic steps
They are all formalized in Part 3 below (final statement: theoremB_uniform). The items of this list that
remain by hand:
- A restriction lemma between QLab with Anti and (Z/q)^E, needed to plug into Xiao's Lemma 4.2.
- Corollaries A, B1, C, Proposition B'.
- Strict inequality: the event E_U uses "<" where the by-hand Step 2 has "<="; both readings are valid
  with the same probability bound (second review).

## Part 3, the probabilistic part: state of 2026-12-18 15:47 (started 15:44 by PROGRESS.md)
File: lean/ProbB.lean (namespace SP360P, Mathlib only), log lean/ProbB.log (exit 0), sha256 file.
Standard axioms only; no sorry.
Proved, as statements about product probability measures only:
- count_tail (Hoeffding count, for E_B): if independent coordinates fall into measurable sets B_i with
  probability at most p each, then P(#{i : x_i in B_i} >= (p + t) n) <= exp(-2 n t^2). From Mathlib's
  hasSubgaussianMGF_of_mem_Icc and measure_sum_ge_le_of_iIndepFun.
- subG_gaussian: a centred real Gaussian has a sub-Gaussian moment generating function.
- gaussian_linear_tail (for E_U): for independent centred real Gaussians of variance v and real
  coefficients c_k, P(sum c_k g_k >= eps) <= exp(-eps^2 / (2 v sum c_k^2)).
- U1, complex_tail (ProbB.lean): for alpha with independent N(0, 1/2) real and imaginary parts
  (gaussMeasure, alphaOf) and any fixed y, P(|sum alpha_i y_i| >= s) <= 4 exp(-s^2 / (2 |y|^2)). The
  by-hand text has exp(-s^2 / |y|^2) from the exact law; the constants of (P) change accordingly.
- U2, Jq_lipschitz and norm_Jq (DecoderQ.lean): |J_q(z) - J_q(z')| <= (1 + 2q) |z - z'|, |J_q(z)| = |z|.
- U3, dist_whole (DecoderQ.lean): Lemma 0 (iii) in the form
  |omega w - v|^2 <= 2 (a + b) + 2 sqrt(mu a). Its combination with (i) into a bound in E0 is not yet
  written.
- U4, EU_one and EU_union (DecoderQ.lean, which now also contains the probability lemmas of ProbB.lean):
  for a finite family u_a with |u_a - v|^2 <= eta2,
  P(exists a, |H(u_a) - H(v)| >= s) <= #family * 4 exp(-s^2 / (2 (1+2q)^2 eta2)).
State of 2026-12-18 15:52. Not yet done, by named step:
- U5 done in part (2026-12-18 15:57): alignPhase, the explicit aligning phase of Lemma 0 (conj z / |z| for
  z = v^* w_{-I}, and 1 at z = 0). lemma0, lemma0_count, theoremB_core, theoremB_graph, theoremB_cond and
  theoremB_phaseDecoder are restated with it, so hU no longer quantifies over phases and no uniqueness
  argument is needed. aligned_close: |alignPhase w - v|^2 <= 2 rho' E0 + 2 sqrt(mu E0 / lam1) for
  rho' lam1 >= 1 and rho' (lam1 - lam2) >= 1 (Lemma 0 (iii) in terms of E0).
- U5 still open: the count of perturbations on at most L edges (by hand: at most (1 + (q-1) m)^L), with
  the reviewer's remark that Wsel depends only on the edge values of a labeling.
- F, the assembly (2026-12-18 16:00), in DecoderQ.lean:
  - gammaExp: the explicit measurable phase exp(-i arg H(alpha, v) / q) of H(v); gammaExp_pow.
  - Pert: the perturbations on at most L edges; uSel: the aligned multiple of the selected maximiser;
    BndSet: the boundary coordinates; GoodEvent: the three events for one (alpha, e), with the E_H
    threshold h0 (the by-hand h0) and the boundary count bound pt n.
  - good_of_events: on GoodEvent, c is L-good for phaseDecoder, under the spectral hypotheses and
    condition (D) with the boundary count replaced by pt n.
  - probB: the product of the Gaussian law of alpha and independent offsets with any law nu.
    prob_bound: P(not GoodEvent) <= pH + #Pert * 4 exp(-(h0 sin(q beta/2))^2 / (2 (1+2q)^2 eta2))
    + exp(-2 n t0^2), where pt = p + t0. The complement of GoodEvent is covered by three measurable
    sets; the left side is the measure of an arbitrary set, i.e. an outer measure.
  So Theorem B is formal as: P*(c is not L-good) is at most that bound, GIVEN two hypotheses that are
  stated explicitly and not proved in Lean:
  - hSB (step H1): P(|H(v)| < h0) <= pH. By hand pH = 1 - exp(-h0^2) <= h0^2 (H(v) is a standard
    complex Gaussian since |J_q(v)| = |v| = 1).
  - hARC (step B1): for every fixed complex u, one offset puts e u within beta of a sector boundary
    with probability at most p. By hand p = q beta / pi for uniform angles.
  and given hclose (|uSel a - v|^2 <= eta2), which aligned_close supplies; that last link is not yet
  written as a corollary.
- Differences from the by-hand (P): the union term has the factor 4 and the 2 in the exponent's
  denominator (U1), and #Pert in place of exp(L Lambda); Pert counts all antisymmetric functions on
  ordered pairs, including values off the edges, so it is larger than the by-hand family until the count
  (U5) is done with the reviewer's remark that Wsel depends only on edge values.
- theoremB_prob (2026-12-18 16:01): the combined statement. For a labeling c with the spectral hypotheses and
  condition (D) with boundary fraction p + t0, and eta2 >= 2 rho' E0 + 2 sqrt(mu E0 / lam1):
  P*(c is not L-good for phaseDecoder) <= pH + #Pert * 4 exp(-(h0 sin(q beta/2))^2 / (2 (1+2q)^2 eta2))
  + exp(-2 n t0^2). At that stage hSB and hARC were hypotheses; both are proved further down.
- U5, the count (2026-12-18 16:04): prob_bound and theoremB_prob now take any finite family (S, u) covering the
  vectors uSel a. Wsel_edge_congr, endsQ_edge_congr, uSel_edge_congr: the selected maximiser and the
  aligned vector depend only on the edge values of a labeling. OPair (ordered adjacent pairs), decode
  (the labeling of a code of length L), exists_code (every perturbation on at most L edges agrees on the
  edges with some code), CodeSet, CodeSet_card (at most (1 + 2m q)^L codes, 2m = number of ordered
  adjacent pairs), CodeSet_cover.
- theoremB_final: Theorem B with that count:
  P*(c is not L-good for phaseDecoder) <= pH
     + (1 + 2m q)^L * 4 exp(-(h0 sin(q beta/2))^2 / (2 (1+2q)^2 eta2)) + exp(-2 n t0^2).
  The by-hand count is (1 + (q-1) m)^L; the code count is larger by using ordered pairs and all q
  values, so Lambda becomes ln(1 + 2 m q) in place of ln(1 + (q-1) m).
- H1 (2026-12-18 16:11): ProbH.lean (namespace SP360H, also merged into DecoderQ.lean): cov_lin, mean_lin, var_lin,
  gauss_pair, law_lin (a linear functional with unit coefficient vector has law N(0, v)), indep_lin
  (orthogonal linear functionals of the product Gaussian are independent, from Mathlib's
  HasGaussianLaw.indepFun_of_covariance_eq_zero), gauss_interval (P(|g| < h) <= 2h / sqrt(2 pi v)).
  small_ball_lin and small_ball_H: P(|H(alpha, v)| < h0) <= 4 h0^2 / pi when |v| = 1. The by-hand value
  is 1 - exp(-h0^2) <= h0^2; the Lean constant is 4/pi times larger.
- theoremB_smallball: theoremB_final with hSB discharged, pH = 4 h0^2 / pi. Its ONLY unproved input is
  hARC, the arc bound for the law nu of one offset. hARC holds with p = q beta / pi for offsets uniform
  on the unit circle (by hand); it fails for laws concentrated on the q-th roots of unity, where the
  theorem is empty (fourth review). The law nu must therefore be taken uniform on the circle.
- B1 (2026-12-18 16:14): ProbArc.lean (namespace SP360A, also merged into DecoderQ.lean): eOf theta = exp(i theta);
  good_angle (if theta + arg u is at distance at least beta from every boundary angle (2j+1) pi / q,
  then e u is at least beta inside some sector); unifAngle, the uniform law on (-pi, pi];
  arc_bound: P(e u is not at least beta inside a sector) <= (q + 1) beta / pi for every fixed u.
  The exact value is q beta / pi; the extra beta / pi comes from counting the arcs that meet (-pi, pi]
  without using periodicity. I used the interval model, not AddCircle.
- theoremB_uniform: THEOREM B WITH NO PROBABILISTIC HYPOTHESIS LEFT. For alpha with independent
  N(0, 1/2) real and imaginary parts and offsets exp(i theta_i), theta_i independent uniform on
  (-pi, pi], and a labeling c with the spectral hypotheses and condition (D) with boundary fraction
  (q+1) beta / pi + t0:
    P*(c is not L-good for phaseDecoder) <= 4 h0^2 / pi
       + (1 + 2m q)^L * 4 exp(-(h0 sin(q beta/2))^2 / (2 (1+2q)^2 eta2)) + exp(-2 n t0^2).
  Remaining hypotheses are those of the by-hand theorem: the unit top eigenvector, lam1 > 0, the degree
  bound, the quadratic-form inequality with lam2 (Spectral.top), the mass bound (C2), the parameters
  rho, rho', eps0, beta, h0, t0, eta2 with their inequalities, and (D).

## Differences between the Lean bound and the by-hand (P), all making the Lean bound weaker
| term | by hand | Lean | where |
|---|---|---|---|
| small ball | h0^2 | 4 h0^2 / pi | small_ball_lin |
| union, prefactor | 1 | 4 | complex_tail |
| union, exponent | s^2 / ((1+2q)^2 eta_H^2) | s^2 / (2 (1+2q)^2 eta2) | complex_tail |
| union, count | (1 + (q-1) m)^L | (1 + 2 m q)^L | CodeSet_card |
| boundary fraction in (D) | q beta / pi + t0 | (q+1) beta / pi + t0 | arc_bound |
The exponents and the structure are unchanged. The fourth reviewer recomputed 352's table with the U1
constants (L shrinks by about sqrt 2, first L >= 1 unchanged); that rerun did not include 4/pi, the code
count or the (q+1) of the arc bound.

Not done in 360:
- sharper constants: the union tail (exact circular law, or K rotations), the small ball
  (1 - exp(-h^2) in place of 4 h^2 / pi), the arc bound (q in place of q + 1, by periodicity), the count
  ((1 + (q-1) m)^L in place of (1 + 2mq)^L);
- a lemma linking Spectral.top to Mathlib's IsHermitian.eigenvalues;
- the restriction lemma between QLab with Anti and (Z/q)^E;
- Corollary B1 and the corollaries of 352 Section 3, Proposition B'.

## Final review and constants (reported by the coordinator; computed by the fifth Opus reviewer)
The final review found no correctness or blocking issue. It confirmed that the measure is the product
law and the left side an outer measure, that no hypothesis goes beyond by-hand Theorem B (lam1 >= 1,
connectedness and regularity, h0 <= 1, t0 > 0 are not needed), and non-vacuity (K_n, n = 10^9, q = 3,
L = 1, beta = 0.03, h0 = 1/2 gives a right side of about 0.318).
The largest admissible L of 352's table, recomputed by the reviewer with all four Lean constants (its
table file; I did not rerun the script):
| n = 10^k | q | L by hand | L with the Lean constants |
|---|---|---|---|
| 42 | 3 | 24 | 11 |
| 42 | 5 | 13 | 7 |
| 48 | 3 | 260 | 121 |
| 48 | 5 | 158 | 83 |
| 60 | 3 | 22203 | 10368 |
| 60 | 5 | 14069 | 7306 |
| 72 | 3 | 1865866 | 872257 |
| 72 | 5 | 1183127 | 615023 |
| 90 | 3 | 1505640636 | 704649919 |
| 90 | 5 | 955375707 | 497100667 |
The first L >= 1 moves from n = 10^36.8 to 10^37.5 (q = 3) and from 10^38.1 to 10^38.6 (q = 5); the
slope 1/6 is unchanged. The largest losses are the union term (factor 0.706) and the q + 1 arcs (0.749).

## Measured time
Start 2026-12-18 15:13; Theorem B complete at 2026-12-18 16:14 (from date). Both by PROGRESS.md.
Files: lean/DecoderQ2.lean (q = 2), lean/DecoderQ.lean (q >= 3, everything), and the standalone copies
lean/ProbB.lean, lean/ProbH.lean, lean/ProbArc.lean of the probability lemmas. Each has a .log (exit 0)
and a .sha256.

## Posted and archived

Archived 2026-12-18 in pathfinding/sp360 (watermarked, recompiled, SHA256SUMS). Hub note 7b843b7f on 1e446bfdea06 (texts/note.txt).
