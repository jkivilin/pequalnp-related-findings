import Mathlib

/-
  pathfinding/sp360/lean/ProbB.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_4c467266.
-/

/-!
# SP360, file 3: the boundary count of Theorem B (event E_B), by Hoeffding's inequality

A statement about product probability measures only: if independent coordinates fall into sets
`B i` with probability at most `p` each, the number of coordinates in their set exceeds
`(p + t) n` with probability at most `exp(-2 n t^2)`.
-/

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace SP360P

variable {ι : Type} [Fintype ι]

/-- **Hoeffding count.** -/
theorem count_tail {X : ι → Type} [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (ν i)] (B : ∀ i, Set (X i)) (hB : ∀ i, MeasurableSet (B i))
    (p t : ℝ) (hp : ∀ i, (ν i).real (B i) ≤ p) (ht : 0 ≤ t) :
    (Measure.pi ν).real {x | (p + t) * (Fintype.card ι : ℝ)
        ≤ ∑ i, (B i).indicator (fun _ => (1 : ℝ)) (x i)}
      ≤ Real.exp (-2 * (Fintype.card ι : ℝ) * t ^ 2) := by
  classical
  set μ := Measure.pi ν with hμ
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  let Y : ∀ i, X i → ℝ := fun i => (B i).indicator (fun _ => (1 : ℝ))
  have hYm : ∀ i, Measurable (Y i) := fun i => measurable_const.indicator (hB i)
  let m : ι → ℝ := fun i => ∫ ω, Y i (ω i) ∂μ
  have hm : ∀ i, m i = (ν i).real (B i) := by
    intro i
    have h1 : ∫ ω, Y i (ω i) ∂μ = ∫ y, Y i y ∂(ν i) := by
      have hmp := (measurePreserving_eval ν i).map_eq
      have := integral_map (μ := μ) (measurable_pi_apply i).aemeasurable
        (f := Y i) (hYm i).aestronglyMeasurable
      rw [hmp] at this
      exact this.symm
    show ∫ ω, Y i (ω i) ∂μ = _
    rw [h1]
    show ∫ y, (B i).indicator (fun _ => (1 : ℝ)) y ∂(ν i) = _
    rw [integral_indicator_const _ (hB i)]
    simp
  -- sub-Gaussian centered coordinates
  have hsub : ∀ i ∈ (univ : Finset ι),
      HasSubgaussianMGF (fun ω : (∀ i, X i) => Y i (ω i) - m i)
        ((fun _ : ι => ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal)) i) μ := by
    intro i _
    have hae : AEMeasurable (fun ω : (∀ i, X i) => Y i (ω i)) μ :=
      ((hYm i).comp (measurable_pi_apply i)).aemeasurable
    have hb : ∀ᵐ ω ∂μ, (fun ω : (∀ i, X i) => Y i (ω i)) ω ∈ Set.Icc (0 : ℝ) 1 := by
      refine ae_of_all _ (fun ω => ?_)
      show (B i).indicator (fun _ => (1 : ℝ)) (ω i) ∈ Set.Icc (0 : ℝ) 1
      by_cases h : ω i ∈ B i <;> simp [h]
    exact hasSubgaussianMGF_of_mem_Icc hae hb
  have hindep : iIndepFun (fun i (ω : ∀ i, X i) => Y i (ω i) - m i) μ :=
    iIndepFun_pi (X := fun i y => Y i y - m i)
      (fun i => ((hYm i).sub measurable_const).aemeasurable)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hε : 0 ≤ t * n := mul_nonneg ht hn0
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsub hε
  -- the event is contained in the centered one
  have hsubset : {x : (∀ i, X i) | (p + t) * n ≤ ∑ i, (B i).indicator (fun _ => (1 : ℝ)) (x i)}
      ⊆ {ω | t * n ≤ ∑ i ∈ (univ : Finset ι), (Y i (ω i) - m i)} := by
    intro x hx
    have hx' : (p + t) * n ≤ ∑ i, Y i (x i) := hx
    have hsum : ∑ i, m i ≤ p * n := by
      calc ∑ i, m i ≤ ∑ _i : ι, p := Finset.sum_le_sum (fun i _ => by rw [hm i]; exact hp i)
        _ = p * n := by simp [hn, mul_comm]
    show t * n ≤ ∑ i, (Y i (x i) - m i)
    rw [Finset.sum_sub_distrib]
    linarith
  have hmono : μ.real {x : (∀ i, X i) | (p + t) * n
      ≤ ∑ i, (B i).indicator (fun _ => (1 : ℝ)) (x i)}
      ≤ μ.real {ω | t * n ≤ ∑ i ∈ (univ : Finset ι), (Y i (ω i) - m i)} :=
    measureReal_mono hsubset (measure_ne_top _ _)
  refine le_trans hmono (le_trans hH ?_)
  -- the exponent
  have hc : ((∑ _i ∈ (univ : Finset ι), ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : NNReal) : ℝ)
      = n / 4 := by
    simp [hn]; ring
  rw [hc]
  by_cases hn1 : n = 0
  · rw [hn1]; simp
  · have hnpos : 0 < n := lt_of_le_of_ne hn0 (Ne.symm hn1)
    apply Real.exp_le_exp.2
    have : -(t * n) ^ 2 / (2 * (n / 4)) = -2 * n * t ^ 2 := by field_simp; ring
    rw [this]

/-! ### Gaussian tails for linear functionals (event E_U) -/

open scoped NNReal

/-- A centred real Gaussian has a sub-Gaussian moment generating function. -/
theorem subG_gaussian (v : ℝ≥0) : HasSubgaussianMGF (id : ℝ → ℝ) v (gaussianReal 0 v) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by
    rw [mgf_id_gaussianReal]
    simp

/-- **Gaussian tail.** For independent centred Gaussians `g_k` of variance `v` and real
coefficients `c_k`: `P(∑ c_k g_k ≥ ε) ≤ exp(-ε^2 / (2 v ∑ c_k^2))`. -/
theorem gaussian_linear_tail {κ : Type} [Fintype κ] (v : ℝ≥0) (c : κ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : κ => gaussianReal 0 v)).real {ω | ε ≤ ∑ k, c k * ω k}
      ≤ Real.exp (-ε ^ 2 / (2 * (v * ∑ k, c k ^ 2))) := by
  classical
  set μ := Measure.pi (fun _ : κ => gaussianReal 0 v) with hμ
  let cc : κ → ℝ≥0 := fun k => ‖c k‖₊ ^ 2 * v
  have hsub : ∀ k ∈ (univ : Finset κ),
      HasSubgaussianMGF (fun ω : κ → ℝ => c k * ω k) (cc k) μ := by
    intro k _
    have hmap : μ.map (fun ω : κ → ℝ => ω k) = gaussianReal 0 v :=
      (measurePreserving_eval (fun _ : κ => gaussianReal 0 v) k).map_eq
    have h1 : HasSubgaussianMGF (id ∘ fun ω : κ → ℝ => ω k) v μ :=
      HasSubgaussianMGF.of_map (measurable_pi_apply k).aemeasurable
        (by rw [hmap]; exact subG_gaussian v)
    convert h1.const_mul (c k) using 1
    · rfl
    · apply NNReal.eq
      simp [cc]
      rfl
  have hindep : iIndepFun (fun k (ω : κ → ℝ) => c k * ω k) μ :=
    iIndepFun_pi (X := fun k y => c k * y)
      (fun k => (measurable_const.mul measurable_id).aemeasurable)
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsub hε
  have hsum : ((∑ k ∈ (univ : Finset κ), cc k : ℝ≥0) : ℝ) = v * ∑ k, c k ^ 2 := by
    rw [NNReal.coe_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [cc]; ring
  rw [hsum] at hH
  exact hH

/-! ### U1: the tail of a complex Gaussian linear functional -/

/-- The complex vector with real parts `ω (inl i)` and imaginary parts `ω (inr i)`. -/
def alphaOf (ω : ι ⊕ ι → ℝ) : ι → ℂ := fun i => ⟨ω (Sum.inl i), ω (Sum.inr i)⟩

/-- The law of `α`: independent real and imaginary parts, each `N(0, 1/2)`. -/
def gaussMeasure (ι : Type) [Fintype ι] : Measure (ι ⊕ ι → ℝ) :=
  Measure.pi (fun _ : ι ⊕ ι => gaussianReal 0 (1 / 2))

instance : IsProbabilityMeasure (gaussMeasure ι) := by
  unfold gaussMeasure; infer_instance

/-- **U1.** For `α` with independent `N(0, 1/2)` real and imaginary parts and any fixed `y`:
`P(|∑ α_i y_i| ≥ s) ≤ 4 exp(-s^2 / (2 |y|^2))`. (The exact law gives `exp(-s^2 / |y|^2)`; this
weaker form comes from four one-sided real tails.) -/
theorem complex_tail (y : ι → ℂ) {s : ℝ} (hs : 0 ≤ s) :
    (gaussMeasure ι).real {ω | s ≤ ‖∑ i, alphaOf ω i * y i‖}
      ≤ 4 * Real.exp (-s ^ 2 / (2 * ∑ i, ‖y i‖ ^ 2)) := by
  classical
  set μ := gaussMeasure ι with hμ
  set ε : ℝ := s / Real.sqrt 2 with hε
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hε0 : 0 ≤ ε := div_nonneg hs hsqrt.le
  have hε2 : ε ^ 2 = s ^ 2 / 2 := by
    rw [hε, div_pow, Real.sq_sqrt (by norm_num)]
  -- coefficient vectors
  let cRe : ι ⊕ ι → ℝ := Sum.elim (fun i => (y i).re) (fun i => -(y i).im)
  let cIm : ι ⊕ ι → ℝ := Sum.elim (fun i => (y i).im) (fun i => (y i).re)
  have hRe : ∀ ω : ι ⊕ ι → ℝ, (∑ i, alphaOf ω i * y i).re = ∑ k, cRe k * ω k := by
    intro ω
    rw [Complex.re_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [alphaOf, cRe, Complex.mul_re]; ring
  have hIm : ∀ ω : ι ⊕ ι → ℝ, (∑ i, alphaOf ω i * y i).im = ∑ k, cIm k * ω k := by
    intro ω
    rw [Complex.im_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [alphaOf, cIm, Complex.mul_im]; ring
  have hnormRe : ∑ k, cRe k ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [cRe, Sum.elim_inl, Sum.elim_inr]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnormIm : ∑ k, cIm k ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [cIm, Sum.elim_inl, Sum.elim_inr]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  -- four one-sided tails
  have tail : ∀ c : ι ⊕ ι → ℝ, ∑ k, c k ^ 2 = ∑ i, ‖y i‖ ^ 2 →
      μ.real {ω | ε ≤ ∑ k, c k * ω k} ≤ Real.exp (-s ^ 2 / (2 * ∑ i, ‖y i‖ ^ 2)) := by
    intro c hc
    have h := gaussian_linear_tail (κ := ι ⊕ ι) (1 / 2) c hε0
    rw [hc, hε2] at h
    refine le_trans h (le_of_eq ?_)
    congr 1
    push_cast
    by_cases hN : ∑ i, ‖y i‖ ^ 2 = 0
    · rw [hN]; simp
    · field_simp
  have hneg : ∀ c : ι ⊕ ι → ℝ, (fun k => -c k) = fun k => -c k := fun _ => rfl
  have t1 := tail cRe hnormRe
  have t2 := tail (fun k => -cRe k) (by simpa using hnormRe)
  have t3 := tail cIm hnormIm
  have t4 := tail (fun k => -cIm k) (by simpa using hnormIm)
  have hsub : {ω : ι ⊕ ι → ℝ | s ≤ ‖∑ i, alphaOf ω i * y i‖}
      ⊆ (({ω | ε ≤ ∑ k, cRe k * ω k} ∪ {ω | ε ≤ ∑ k, (-cRe k) * ω k})
        ∪ {ω | ε ≤ ∑ k, cIm k * ω k}) ∪ {ω | ε ≤ ∑ k, (-cIm k) * ω k} := by
    intro ω hω
    have hω' : s ≤ ‖∑ i, alphaOf ω i * y i‖ := hω
    set Z := ∑ i, alphaOf ω i * y i with hZ
    have hsq : s ^ 2 ≤ Z.re ^ 2 + Z.im ^ 2 := by
      have h1 : s ^ 2 ≤ ‖Z‖ ^ 2 := pow_le_pow_left₀ hs hω' 2
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      nlinarith
    have hneg1 : ∑ k, (-cRe k) * ω k = -Z.re := by
      rw [hRe ω, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
    have hneg2 : ∑ k, (-cIm k) * ω k = -Z.im := by
      rw [hIm ω, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rw [← hRe ω, ← hIm ω, hneg1, hneg2]
    by_contra hnot
    simp only [not_or, not_le] at hnot
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    have hre : Z.re ^ 2 < ε ^ 2 := sq_lt_sq' (by linarith) h1
    have him : Z.im ^ 2 < ε ^ 2 := sq_lt_sq' (by linarith) h3
    rw [hε2] at hre him
    linarith
  have hfin : ∀ S : Set (ι ⊕ ι → ℝ), μ S ≠ ⊤ := fun S => measure_ne_top _ _
  calc μ.real {ω | s ≤ ‖∑ i, alphaOf ω i * y i‖}
      ≤ μ.real ((({ω | ε ≤ ∑ k, cRe k * ω k} ∪ {ω | ε ≤ ∑ k, (-cRe k) * ω k})
        ∪ {ω | ε ≤ ∑ k, cIm k * ω k}) ∪ {ω | ε ≤ ∑ k, (-cIm k) * ω k}) :=
        measureReal_mono hsub (hfin _)
    _ ≤ μ.real {ω | ε ≤ ∑ k, cRe k * ω k} + μ.real {ω | ε ≤ ∑ k, (-cRe k) * ω k}
        + μ.real {ω | ε ≤ ∑ k, cIm k * ω k} + μ.real {ω | ε ≤ ∑ k, (-cIm k) * ω k} := by
        refine le_trans (measureReal_union_le _ _) ?_
        gcongr
        refine le_trans (measureReal_union_le _ _) ?_
        gcongr
        exact measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-s ^ 2 / (2 * ∑ i, ‖y i‖ ^ 2)) := by linarith

end SP360P

end

#print axioms SP360P.count_tail
#print axioms SP360P.gaussian_linear_tail
#print axioms SP360P.complex_tail

-- End of pathfinding/sp360/lean/ProbB.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_4c467266
