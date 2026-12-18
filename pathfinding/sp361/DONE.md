# 361 DONE: Corollary B1, edge labelings, the premise of Xiao's Lemma 4.2, sharper constants

Start 2026-12-18 16:25:53 EET, end 2026-12-18 16:59:32 EET (PROGRESS.md). Executor: Opus. Plan: PLAN.md (Fable).

Everything here is conditional on unproved spectral hypotheses about most labelings and, for proof
complexity, on Xiao's unrefereed paper (arXiv 2612.22450).

## Files
| file | lines | compile | `#print axioms` | of them new (361) |
|---|---|---|---|---|
| lean/TheoremBCor.lean (q >= 3, namespace SP361) | 5056 | exit 0, 8.4 s | 65 | 38 |
| lean/TheoremACor.lean (q = 2, namespace SP361A) | 1388 | exit 0, 4.4 s | 22 | 10 |

Logs lean/TheoremBCor.log, lean/TheoremACor.log (last line `exit 0`); lean/*.lean.sha256; logs of the
unchanged copies lean/copyB.log, lean/copyA.log. Every printed axiom list is
`[propext, Classical.choice, Quot.sound]`; no sorry, native_decide, axiom declarations or opaque
hypotheses. Both files also compile with `-DautoImplicit=false` (exit 0). Mathlib only.

Unchanged 360 statements: lines 13-3198 of TheoremBCor.lean are byte-identical to lines 2-3187 of
360's DecoderQ.lean (sha256 ba3c25dd...d487), lines 13-1079 of TheoremACor.lean to lines 2-1068 of
DecoderQ2.lean (sha256 e9262969...37de), checked with `diff` at the start and again at the end; all
new material is below the `END OF VERBATIM COPY` marker. The 360 sources were only read.

## Done
- T1 Corollary B1: `exists_point_few_bad`, `HypB`, `prob_bad_le`, `corollaryB1`, `corollaryB1_common`.
- T2 edge labelings: `Orient`, `ELab`, `toQ`/`ofQ`, `elabEquiv` (i), `card_ELab` (ii),
  `phaseDecoder_edge_congr`/`LGoodQ_edge_congr` (iii), `suppQ_toQ`/`esupp_ofQ` (iv), `cob` (B^T g),
  `XEquiv` (4.1), `XGood` (4.2), `edgeDecoder_equivariant`, `XGood_iff`; q = 2: `ELab2`, `elabEquiv2`,
  `card_ELab2`, `supp_toLab`, `LGood_edge_congr`, `XEquiv2`, `XGood2`, `edgeDecoder2_equivariant`,
  `XGood2_iff`.
- T3: `corollaryB1_count`, `premise_lemma42`; q = 2: `HypA`, `premise_lemma42_q2`,
  `premise_lemma42_q2_half` (deterministic).
- T4: NOTES.md (Corollaries A and C quoted; the remaining by-hand step: apply Xiao's Lemma 4.2 with
  Proposition 3.2 to the decoder of `premise_lemma42*`).
- T5 (a)-(d) all done, plus the exact law: `arc_bound_q`, `small_ball_sq`, `gauss2_disc`,
  `small_ball_exact`, `exists_rot`, `complex_tail_K`, `complex_tail_exact`, `card_EPert`;
  `theoremB_gen`, `theoremB_tail`, `theoremB_sharp`, `theoremB_exact`; corollaries
  `corollaryB1_sharp`/`_exact`, `premise_lemma42_sharp`/`_exact`. Old theorems kept.
- T6: NOTES.md (Proposition B': assumptions (C1)-(C4), (D); unproved: Dudley's bound cited from memory,
  the ellipsoid entropy integral, (C4) for most labelings).

New constants (q >= 3): arc fraction q beta/pi (was (q+1) beta/pi); small ball 1 - exp(-h0^2) (was
4 h0^2/pi; h0^2 also proved); one Gaussian tail exp(-s^2/|y|^2) (was 4 exp(-s^2/(2|y|^2)); K-rotation
form K exp(-s^2 cos^2(pi/K)/|y|^2) also proved); count (1 + (q-1)m)^L (was (1 + 2mq)^L).
Final bound (`theoremB_exact`):
P*(not L-good) <= (1 - exp(-h0^2)) + (1 + (q-1)m)^L exp(-(h0 sin(q beta/2))^2 / ((1+2q)^2 eta2))
+ exp(-2 n t0^2), with (D) at boundary fraction q beta/pi + t0.

## Findings
1. "Common parameters" in Corollary B1 is unnecessary: only L (and hence the decoder) must be common;
   v, lam1, ..., eta2 may vary per labeling. Only a common bound delta on each right side is used, and
   the average would suffice (`exists_point_few_bad`).
2. T1 needs no measurable version of the bad event: the outer-measure bound of 360 suffices, via
   measurable hulls.
3. `0 <= delta_F` must be assumed in T3 (fails for Omega empty and delta_F < 0). G connected is needed
   only for (4.1). Any orientation works for (Z/q)^E.
4. With the exact law the K-rotation bound is dominated for every K; at the 360 reviewers' K_n instance
   (by hand, n = 1e9, q = 3, L = 1, beta = 0.03, h0 = 1/2) the right side drops from about 0.318 to
   about 0.221 [computed].
5. Non-vacuity: the pointwise hypotheses hold for K_n with c = 0 (360 reviewers, by hand). That at least
   half of all labelings of a 3-regular graph satisfy them is NOT shown: it is the open spectral
   statement (S1)-(S3) / (C1)-(C3) about random labelings.

## Not done
- No Lean instance for non-vacuity (stated plainly above instead).
- Xiao's Lemma 4.2 and Proposition 3.2, Corollaries A and C, Proposition B' are not formalized (by plan).
- The largest-L table of 352/360 was not recomputed with the new constants.

## Exact statements
Context: `ι : Type` with `[Fintype ι] [DecidableEq ι]`, `G : SimpleGraph ι` with
`[DecidableRel G.Adj]`, `q : ℕ` with `[NeZero q]`, `o : Orient ι`. `HypB`/`HypBe` are the hypotheses of
`theoremB_uniform`/`theoremB_exact` with the right side at most δ (definitions in TheoremBCor.lean).

```lean
theorem corollaryB1 [Nonempty ι] (hq : 3 ≤ q) (L : ℕ) (Ω : Finset (QLab ι q)) {δ : ℝ}
    (hΩ : ∀ c ∈ Ω, HypB G q L δ c) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
      ((Ω.filter (fun c => ¬ LGoodQ G q L
          (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c)).card : ℝ)
        ≤ δ * Ω.card
```
```lean
theorem corollaryB1_count [Nonempty ι] (hq : 3 ≤ q) (L : ℕ) (Ω : Finset (ELab G q))
    {δS δF : ℝ} (hδF : 0 ≤ δF) (hcard : (1 - δS) * (q : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, HypB G q L δF (toQ G q o x)) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
      (1 - δS - δF) * (q : ℝ) ^ G.edgeFinset.card
        ≤ ((univ.filter (fun x => XGood G q L
            (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) x)).card : ℝ)
```
```lean
theorem premise_lemma42 [Nonempty ι] (hq : 3 ≤ q) (hG : G.Connected) (L : ℕ)
    (Ω : Finset (ELab G q)) {δS δF : ℝ} (hδF : 0 ≤ δF) (hδ : δS + δF ≤ 1 / 2)
    (hcard : (1 - δS) * (q : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, HypB G q L δF (toQ G q o x)) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
      XEquiv G q o (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) ∧
      (Fintype.card (ELab G q) : ℝ)
        ≤ 2 * ((univ.filter (fun x => XGood G q L
            (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) x)).card : ℝ)
```
```lean
theorem theoremB_sharp [Nonempty ι] (hq : 3 ≤ q)
    {L : ℕ} {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ ρ' eps0 β h0 t0 η2 : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2))
    (hρ : 0 ≤ ρ) (hρ'1 : 1 ≤ ρ' * lam1) (hρ'2 : 1 ≤ ρ' * (lam1 - lam2)) (hρ' : 0 ≤ ρ')
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0) (ht0 : 0 ≤ t0)
    (hη : 0 < η2)
    (hη2 : 2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (q * β / Real.pi + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20)
    (K : ℕ) (hK : 2 ≤ K) :
    probB unifAngle {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c}
      ≤ ENNReal.ofReal (h0 ^ 2 + ((1 + G.edgeFinset.card * (q - 1)) ^ L : ℕ) *
          (K * Real.exp (-(h0 * Real.sin (q * β / 2) * Real.cos (Real.pi / K)) ^ 2
            / ((1 + 2 * (q : ℝ)) ^ 2 * η2)))
        + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2))
```
```lean
theorem theoremB_exact [Nonempty ι] (hq : 3 ≤ q)
    {L : ℕ} {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ ρ' eps0 β h0 t0 η2 : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2))
    (hρ : 0 ≤ ρ) (hρ'1 : 1 ≤ ρ' * lam1) (hρ'2 : 1 ≤ ρ' * (lam1 - lam2)) (hρ' : 0 ≤ ρ')
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0) (ht0 : 0 ≤ t0)
    (hη : 0 < η2)
    (hη2 : 2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (q * β / Real.pi + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20) :
    probB unifAngle {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c}
      ≤ ENNReal.ofReal ((1 - Real.exp (-h0 ^ 2)) + ((1 + G.edgeFinset.card * (q - 1)) ^ L : ℕ) *
          Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2 / ((1 + 2 * (q : ℝ)) ^ 2 * η2))
        + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2))
```
```lean
theorem premise_lemma42_exact [Nonempty ι] (hq : 3 ≤ q) (hG : G.Connected) (L : ℕ)
    (Ω : Finset (ELab G q)) {δS δF : ℝ} (hδF : 0 ≤ δF) (hδ : δS + δF ≤ 1 / 2)
    (hcard : (1 - δS) * (q : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, HypBe G q L δF (toQ G q o x)) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
      XEquiv G q o (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) ∧
      (Fintype.card (ELab G q) : ℝ)
        ≤ 2 * ((univ.filter (fun x => XGood G q L
            (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) x)).card : ℝ)
```
```lean
theorem small_ball_exact (y : ι → ℂ) (hy : ∑ i, ‖y i‖ ^ 2 = 1) {h : ℝ} (hh : 0 ≤ h) :
    (gaussMeasure ι).real {ω | ‖∑ i, alphaOf ω i * y i‖ < h} = 1 - Real.exp (-h ^ 2)
```
```lean
theorem complex_tail_exact (y : ι → ℂ) (hN : 0 < ∑ i, ‖y i‖ ^ 2) {s : ℝ} (hs : 0 ≤ s) :
    (gaussMeasure ι).real {ω | s ≤ ‖∑ i, alphaOf ω i * y i‖}
      = Real.exp (-s ^ 2 / ∑ i, ‖y i‖ ^ 2)
```
```lean
theorem arc_bound_q {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (u : ℂ) :
    unifAngle.real {θ | ¬ ∃ k : ℕ,
      |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ≤ q * β / Real.pi
```
```lean
theorem card_EPert (L : ℕ) :
    (EPert G q L).card ≤ (1 + G.edgeFinset.card * (q - 1)) ^ L
```
```lean
theorem card_ELab : Fintype.card (ELab G q) = q ^ G.edgeFinset.card
```
```lean
theorem edgeDecoder_equivariant [Nonempty ι] (hG : G.Connected) (L : ℕ) (α e : ι → ℂ) :
    XEquiv G q o (edgeDecoder G q o L α e)
```
```lean
theorem XGood_iff [Nonempty ι] (L : ℕ) (α e : ι → ℂ) (x : ELab G q) :
    XGood G q L (edgeDecoder G q o L α e) x
      ↔ LGoodQ G q L (phaseDecoder G q L α e) (toQ G q o x)
```
```lean
theorem premise_lemma42_q2 [Nonempty ι] (hG : G.Connected) (L : ℕ) (Ω : Finset (ELab2 G))
    {δS : ℝ} (hcard : (1 - δS) * (2 : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, HypA G L (toLab G x)) :
    XEquiv2 G (edgeDecoder2 G L) ∧
      (1 - δS) * (2 : ℝ) ^ G.edgeFinset.card
        ≤ ((univ.filter (fun x => XGood2 G L (edgeDecoder2 G L) x)).card : ℝ)
```
```lean
theorem premise_lemma42_q2_half [Nonempty ι] (hG : G.Connected) (L : ℕ) (Ω : Finset (ELab2 G))
    (hcard : (Fintype.card (ELab2 G) : ℝ) ≤ 2 * Ω.card)
    (hΩ : ∀ x ∈ Ω, HypA G L (toLab G x)) :
    XEquiv2 G (edgeDecoder2 G L) ∧
      (Fintype.card (ELab2 G) : ℝ)
        ≤ 2 * ((univ.filter (fun x => XGood2 G L (edgeDecoder2 G L) x)).card : ℝ)
```
```lean
theorem card_ELab2 : Fintype.card (ELab2 G) = 2 ^ G.edgeFinset.card
```

## Posted and archived

Archived 2026-12-18 in pathfinding/sp361 (watermarked, recompiled, SHA256SUMS). Hub note aa415b76 on 1e446bfdea06 (texts/note.txt).
