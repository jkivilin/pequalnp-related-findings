# 361 notes: Lean definitions next to the by-hand text

Sources: 352 THEOREMS.md (by hand, `pequalnp-related-findings/pathfinding/sp352/THEOREMS.md`), 360
DecoderQ.lean / DecoderQ2.lean (copied verbatim into lean/TheoremBCor.lean and lean/TheoremACor.lean).
Lean names below are in namespace `SP361` (q >= 3, TheoremBCor.lean) or `SP361A` (q = 2,
TheoremACor.lean). Everything is conditional on unproved spectral hypotheses about most labelings.

## T1. Corollary B1 (averaging)

By hand (THEOREMS.md 2.4): "Let Omega be a set of labelings, |Omega| >= (1 - delta_S) q^m, on which
(C1)-(C3) and (D) hold with common parameters, and let delta_F bound the right side of (P) uniformly on
Omega. Then some fixed (alpha, theta) makes at least (1 - delta_S - delta_F) q^m labelings L-good:
E_(alpha,theta)[#not good] <= delta_S q^m + delta_F q^m."

Lean:
- `exists_point_few_bad`: for any probability measure and any finite family of sets `Bad c` (no
  measurability needed) with `μ (Bad c) <= ofReal δ` and `δ >= 0`, some point lies in at most `δ |Ω|` of
  them. Proof: measurable hulls (`toMeasurable`) and `exists_le_lintegral` on the sum of indicators.
- `HypB G q L δ c`: `Anti c` and the 21 hypotheses of 360's `theoremB_uniform` for some choice of
  `v lam1 lam2 Delta mu ρ ρ' eps0 β h0 t0 η2`, and `boundB ... <= δ` (`boundB` = the right side of
  `theoremB_uniform`). `prob_bad_le`: `HypB` gives `P*(not L-good) <= δ`.
- `corollaryB1`: `∀ c ∈ Ω, HypB G q L δ c` ⇒ some `ω` has `#{c ∈ Ω | not L-good} <= δ |Ω|`.
- `corollaryB1_common`: the same with common `β h0 t0 η2` and `δ` the literal right side.

Finding: "common parameters" is not needed. The decoder depends only on `L` (and the random point), so
`v, lam1, ..., η2` may differ from labeling to labeling; only `δ` must be common. Uniformity is not
needed either: `exists_point_few_bad` works with the average, so `∑_c P(Bad c) <= δ |Ω|` suffices (the
Lean corollaries use the uniform form, which is what (P) gives).

## T2. Edge labelings (Z/q)^E

By hand (360 DONE.md part 2): "QLab as a form of (Z/q)^E with Xiao's orientation"; Xiao's (4.1):
s(x + B^T g) = s(x) + g up to a global constant; (4.2): x is L-good if for every a supported on at most L
edges, s(x + a) - s(x) is constant outside at most n/20 vertices.

Lean (q >= 3):
- `Orient ι`: a tournament on `ι` (any orientation; `stdOrient` from `Fintype.equivFin`).
- `ELab G q := G.edgeSet → ZMod q`; `toQ G q o x` puts `x e` on the oriented pair, `-x e` on the
  reverse, `0` off the edges; `ofQ` reads the oriented value.
- (i) `elabEquiv : ELab G q ≃ {c // Anti q c ∧ ∀ i j, ¬ G.Adj i j → c i j = 0}`;
  (ii) `card_ELab : Fintype.card (ELab G q) = q ^ #edges`;
  (iii) `phaseDecoder_edge_congr`, `LGoodQ_edge_congr`: decoder output and goodness depend only on
  the values on adjacent pairs; (iv) `suppQ_toQ`, `esupp_ofQ`: supports have the same number of edges.
- `cob G q o g` = B^T g (`cob_tail`: value `g tail - g head`, Xiao's sign); `XEquiv` = (4.1);
  `XGood` = (4.2) with threshold `n/20`; `edgeDecoder` = `phaseDecoder ∘ toQ`.
- `edgeDecoder_equivariant` (needs `G.Connected`), `XGood_iff` (XGood ↔ LGoodQ of `toQ x`).

Lean (q = 2): `ELab2 G := G.edgeSet → ZMod 2`, `toLab`/`ofLab`, `elabEquiv2` (labelings that are
`false` off the edges), `card_ELab2 = 2^m`, `supp_toLab`, `esupp2_ofLab`, `eqDecoder_edge_congr`,
`LGood_edge_congr`, `cob2` (g i + g j), `XEquiv2`, `XGood2`, `edgeDecoder2`,
`edgeDecoder2_equivariant`, `XGood2_iff`.

## T3. Counting form: the premise of Xiao's Lemma 4.2

- `corollaryB1_count`: `(1-δS) q^m <= |Ω|`, `∀ x ∈ Ω, HypB G q L δF (toQ x)`, `0 <= δF` ⇒ some `ω` makes
  at least `(1 - δS - δF) q^m` edge labelings `XGood` for `edgeDecoder ... ω`.
- `premise_lemma42`: with `G.Connected` and `δS + δF <= 1/2`: `XEquiv` and `q^m <= 2 #{XGood}`.
- q = 2: `HypA G L c` (hypotheses of 360's `theoremA_cond`), `premise_lemma42_q2` (deterministic: at
  least `(1-δS) 2^m` good), `premise_lemma42_q2_half` (at least half satisfy `HypA` ⇒ at least half good).
- `0 <= δF` is needed: with `Ω = ∅` and `δF < 0` the conclusion can fail.

## T4. Corollaries A and C (NOTES only, not formalized)

Quoted from THEOREMS.md Section 3:

Corollary A (q = 2; 351 Corollary 4 with Theorem A). "Conditional on Xiao's Proposition 3.2 and
Lemma 4.2 (the latter's proof uses only (4.1), (4.2), connectivity and the fraction 1/2 of good
labelings [349, 351]). Let p be an odd prime, G_n connected 3-regular, and suppose at least half of all
signings c satisfy (S1)-(S3) and (A) with some L. Then every depth-d refutation of size S of Tseitin
mod 2 on G_n (any charge of odd total) in Xiao's calculus satisfies
L < 100(p+1)((p-1) ceil(4 log(4S+4)))^d. Number of variables N = 2m = 3n."

Corollary C (q >= 3 prime, q != p). "... Let G_n be connected 3-regular. Suppose a set Omega of at least
(1 - delta_S) q^m labelings satisfies (C1)-(C3) and (D) with common parameters, and (P) is at most
delta_F on Omega, delta_S + delta_F <= 1/2. Then every depth-d refutation of size S of Tseitin mod q on
G_n (charge with nonzero total) satisfies L < 100(p+1)((p-1) ceil(4 log(4S+4)))^d, with N = qm = 3qn/2
variables."

Remaining by-hand step (one line): apply Xiao's Lemma 4.2 (with Proposition 3.2) to the decoder
`edgeDecoder G q o L (alphaOf ω.1) (eOf ∘ ω.2)` from `premise_lemma42` (q >= 3; or `_sharp`, `_exact`)
or `edgeDecoder2 G L` from `premise_lemma42_q2_half` (q = 2), which is equivariant ((4.1)) on the
connected G_n with at least half of all labelings L-good ((4.2)), exactly the premise of Lemma 4.2.

The hypotheses of the Lean premise are the Lean forms of (S1)-(S3)+(A) (`HypA`) and (C1)-(C3)+(D)+(P)
(`HypB`, `HypBs`, `HypBe`). That at least half of all labelings of a 3-regular graph satisfy them is NOT
shown anywhere: it is the open spectral statement about random signings / random q-phase labelings.

## T5. Sharper constants

| term | 360 `theoremB_uniform` | 361 | Lean |
|---|---|---|---|
| arc (in (D)) | (q+1) β/π | q β/π | `arc_bound_q` |
| small ball | 4 h0²/π | h0² ; exact 1 - exp(-h0²) | `small_ball_sq`, `small_ball_exact`, `gauss2_disc` |
| one tail | 4 exp(-s²/(2\|y\|²)) | K exp(-s² cos²(π/K)/\|y\|²), K >= 2 ; exact exp(-s²/\|y\|²) | `complex_tail_K`, `complex_tail_exact` |
| count | (1 + 2mq)^L | (1 + (q-1)m)^L | `card_EPert` |

- (a) The bad set of angles is 2π-periodic; `IsAddFundamentalDomain.measure_set_eq` moves the window
  `(-π, π]` to `(a, a + 2π]` with `a` the left end of an arc, which meets exactly `q` arcs of width `2β`.
- (b) `disc_law`: for `∑|y_i|² = 1`, real and imaginary parts are independent `N(0, 1/2)`
  (360's `indep_lin`, `law_lin`), so `P(|Z| < h)` is the product Gaussian measure of the disc.
  `small_ball_sq`: density `<= 1/π`, disc area `π h²`. `gauss2_disc`: polar coordinates
  (`lintegral_comp_polarCoord_symm`) and `∫_0^h 2r e^{-r²} dr = 1 - e^{-h²}`.
- (c) `exists_rot`: some `k < K` has `Re(e^{-2πik/K} z) >= |z| cos(π/K)`; then 360's
  `gaussian_linear_tail` on each rotation. `complex_tail_exact` follows from (b) by scaling and
  complement, and is better than every `K`.
- (d) Codes `Fin L → Option (edge × nonzero value)` with a fixed orientation.
- Theorems: `theoremB_gen` (three probabilities as hypotheses), `theoremB_tail` (edge family, per-family
  tail as hypothesis), `theoremB_sharp` (a)-(d) with `K`, `theoremB_exact` (a), (d), exact (b), exact tail.
  Old theorems are kept unchanged. Corollaries: `HypBs`/`corollaryB1_sharp`/`premise_lemma42_sharp`,
  `HypBe`/`corollaryB1_exact`/`premise_lemma42_exact`, `count_of_bad_bound`.
- Instance used by the 360 reviewers (by hand, K_n, c = 0, n = 1e9, q = 3, L = 1, β = 0.03, h0 = 1/2):
  small-ball term 0.318 → 0.250 (h0²) → 0.221 (exact); union term 1e-40 → 1e-100 (exact); arc fraction
  0.0382 → 0.0286. [computed, floating point, η2 = 2ρ'E0 + 2 sqrt(μ E0/λ1) with ρ' = 1/(n-1), μ = 4L/n]

## T6. Proposition B' (NOTES only, not formalized)

What it assumes: (C1)-(C3), (D), and (C4) rigidity at the top edge: for some K >= 1 and
0 < g_2 <= ... <= g_(K+1), lam1 - lam_k >= g_k for 2 <= k <= K+1 (lam_k the eigenvalues of the
labeled adjacency matrix, u_k orthonormal eigenvectors). For the exponent 1/4 it further assumes
Kesten-McKay rigidity g_k >= c (k/n)^(2/3) n^(-o(1)); THEOREMS.md says this is known for unsigned
graphs ([HMY] Thm 1.1 via [HHY] Thm 2.14) and not for signings.

Which steps are unproved:
1. Dudley's entropy bound, "cited from memory", with an unnamed universal constant C_D:
   E sup_Ell |F| <= C_D (1+2q) ∫_0^diam sqrt(ln N(Ell, e)) de. F is complex-valued, so it must be applied
   to real and imaginary parts (or a complex version stated), with the canonical metric bounded by
   (1+2q)|z - z'|. Mathlib (this checkout) has covering numbers (`Topology/MetricSpace/CoveringNumbers`)
   and the chaining pair-reduction lemma (`Topology/EMetricSpace/PairReduction`), but no Dudley bound.
2. The entropy integral of the ellipsoid, "O((log K)^(3/2)) Sig", is a by-hand sketch (covering-number
   estimate ln N(Ell, e) <= 2 #{k : s_k > e/2} ln(1 + 4 s_max/e), split at e = 2 Sig/sqrt(K)); it is
   marked "not reviewed". The `<u_1, z>` interval of Ell must also be covered.
3. (C4) itself for most labelings (and Kesten-McKay rigidity for signings) is not known.
Routine and checkable from what is already in Lean: (*) and ||(I - P) x_a||^2 <= E0/g_(K+1) (Lemma 0,
Step 2, with lam1 - lam_k >= g_(K+1) for k > K), ||(w~_a)_(I_a)||^2 = a <= E0/lam1 (Lemma 0 (i)), the
per-a Gaussian tail of the first term with its union bound (as in Theorem B's Step 2) and Markov's
inequality. A later project could formalize Proposition B' with
Dudley's bound as an explicit hypothesis, or first prove a Dudley bound for finite-dimensional Gaussian
processes from Mathlib's covering numbers.

## Checks

- Non-vacuity: the pointwise hypotheses hold for K_n with c = 0 (360 reviewers, by hand, numbers above).
  Non-vacuity of "at least half of all labelings satisfy the hypotheses" is NOT shown; for 3-regular
  graphs it is the open spectral statement (S1)-(S3) / (C1)-(C3) about random labelings.
- Every hypothesis is explicit in the theorem statements; nothing about random graphs appears as proved.
- Unchanged 360 statements: the 360 code is byte-identical in the copies (`diff` of the copy's line
  range against the 360 file minus its `import Mathlib` line); all new material is below the
  `END OF VERBATIM COPY` marker, so every 360 declaration elaborates in the same environment as in 360.
