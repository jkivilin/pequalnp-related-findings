import Mathlib

/-
  pathfinding/sp360/lean/ProbH.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_cc5cb9f0.
-/

/-!
# SP360, file 4: the small-ball bound of Theorem B (event E_H, step H1)

For `α` with independent `N(0, 1/2)` real and imaginary parts and a fixed unit vector `y`:
`P(|∑ α_i y_i| < h) ≤ 4 h^2 / π`. The real and imaginary parts of the sum are independent
centred Gaussians of variance `1/2`; each lies in `(-h, h)` with probability at most `2 h / √π`.
(The exact value is `1 - exp(-h^2) ≤ h^2`.)
-/

open MeasureTheory ProbabilityTheory Finset

open scoped NNReal

noncomputable section

namespace SP360H

variable {κ : Type} [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- The standard product Gaussian with variance `v` per coordinate. -/
abbrev gpi (κ : Type) [Fintype κ] (v : ℝ≥0) : Measure (κ → ℝ) :=
  Measure.pi (fun _ : κ => gaussianReal 0 v)

theorem hasLaw_eval (v : ℝ≥0) (k : κ) :
    HasLaw (fun ω : κ → ℝ => ω k) (gaussianReal 0 v) (gpi κ v) :=
  ⟨(measurable_pi_apply k).aemeasurable,
    (measurePreserving_eval (fun _ : κ => gaussianReal 0 v) k).map_eq⟩

theorem indep_eval (v : ℝ≥0) : iIndepFun (fun (k : κ) (ω : κ → ℝ) => ω k) (gpi κ v) :=
  iIndepFun_pi (X := fun _ y => y) (fun _ => measurable_id.aemeasurable)

theorem gauss_id (v : ℝ≥0) : HasGaussianLaw (fun ω : κ → ℝ => ω) (gpi κ v) :=
  iIndepFun.hasGaussianLaw (X := fun (k : κ) (ω : κ → ℝ) => ω k)
    (fun k => (hasLaw_eval v k).hasGaussianLaw) (indep_eval v)

theorem memLp_eval (v : ℝ≥0) (k : κ) : MemLp (fun ω : κ → ℝ => ω k) 2 (gpi κ v) :=
  (hasLaw_eval v k).hasGaussianLaw.memLp_two

theorem cov_eval (v : ℝ≥0) (k l : κ) :
    cov[fun ω : κ → ℝ => ω k, fun ω : κ → ℝ => ω l; gpi κ v] = if k = l then (v : ℝ) else 0 := by
  classical
  by_cases h : k = l
  · subst h
    rw [if_pos rfl, covariance_self (memLp_eval v k).aemeasurable]
    have := variance_map (μ := gpi κ v) (X := fun x : ℝ => x) (Y := fun ω : κ → ℝ => ω k)
      measurable_id.aemeasurable (measurable_pi_apply k).aemeasurable
    rw [(hasLaw_eval v k).map_eq, variance_fun_id_gaussianReal] at this
    rw [this]; rfl
  · rw [if_neg h]
    exact ((indep_eval v).indepFun h).covariance_eq_zero (memLp_eval v k) (memLp_eval v l)

/-- Covariance of two linear functionals. -/
theorem cov_lin (v : ℝ≥0) (c d : κ → ℝ) :
    cov[fun ω : κ → ℝ => ∑ k, c k * ω k, fun ω : κ → ℝ => ∑ k, d k * ω k; gpi κ v]
      = v * ∑ k, c k * d k := by
  classical
  rw [covariance_fun_sum_fun_sum (fun k => (memLp_eval v k).const_mul (c k))
    (fun k => (memLp_eval v k).const_mul (d k))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_eq_single k]
  · rw [covariance_const_mul_left, covariance_const_mul_right, cov_eval, if_pos rfl]; ring
  · intro l _ hl
    rw [covariance_const_mul_left, covariance_const_mul_right, cov_eval, if_neg (Ne.symm hl)]
    ring
  · intro h; exact absurd (Finset.mem_univ k) h

/-- The mean of a linear functional is zero. -/
theorem mean_lin (v : ℝ≥0) (c : κ → ℝ) : ∫ ω, (∑ k, c k * ω k) ∂(gpi κ v) = 0 := by
  rw [integral_finsetSum _ (fun k _ => ((memLp_eval v k).integrable one_le_two).const_mul (c k))]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [integral_const_mul]
  have h := (hasLaw_eval (κ := κ) v k).integral_eq
  rw [integral_id_gaussianReal] at h
  rw [h, mul_zero]

/-- The variance of a linear functional. -/
theorem var_lin (v : ℝ≥0) (c : κ → ℝ) :
    Var[fun ω : κ → ℝ => ∑ k, c k * ω k; gpi κ v] = v * ∑ k, c k ^ 2 := by
  have hm : AEMeasurable (fun ω : κ → ℝ => ∑ k, c k * ω k) (gpi κ v) :=
    (Finset.measurable_sum _ (fun k _ =>
      (measurable_const (a := c k)).mul (measurable_pi_apply k))).aemeasurable
  rw [← covariance_self hm, cov_lin]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- A pair of linear functionals is jointly Gaussian. -/
theorem gauss_pair (v : ℝ≥0) (c d : κ → ℝ) :
    HasGaussianLaw (fun ω : κ → ℝ => (∑ k, c k * ω k, ∑ k, d k * ω k)) (gpi κ v) := by
  let Lc : (κ → ℝ) →L[ℝ] ℝ := ∑ k, c k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k
  let Ld : (κ → ℝ) →L[ℝ] ℝ := ∑ k, d k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k
  have h := (gauss_id (κ := κ) v).map_fun (Lc.prod Ld)
  have heq : (fun ω : κ → ℝ => (Lc.prod Ld) ω)
      = fun ω : κ → ℝ => (∑ k, c k * ω k, ∑ k, d k * ω k) := by
    funext ω
    simp [Lc, Ld]
  rw [heq] at h
  exact h

/-- The law of a linear functional with `∑ c_k^2 = 1` is `N(0, v)`. -/
theorem law_lin (v : ℝ≥0) (c : κ → ℝ) (hc : ∑ k, c k ^ 2 = 1) :
    (gpi κ v).map (fun ω : κ → ℝ => ∑ k, c k * ω k) = gaussianReal 0 v := by
  have hg : HasGaussianLaw (fun ω : κ → ℝ => ∑ k, c k * ω k) (gpi κ v) := (gauss_pair v c c).fst
  rw [hg.map_eq_gaussianReal, mean_lin, var_lin, hc, mul_one]
  simp

/-- Orthogonal linear functionals are independent. -/
theorem indep_lin (v : ℝ≥0) (c d : κ → ℝ) (hcd : ∑ k, c k * d k = 0) :
    IndepFun (fun ω : κ → ℝ => ∑ k, c k * ω k) (fun ω : κ → ℝ => ∑ k, d k * ω k) (gpi κ v) :=
  (gauss_pair v c d).indepFun_of_covariance_eq_zero (by rw [cov_lin, hcd, mul_zero])

/-- A centred Gaussian of variance `v > 0` lies in `(-h, h)` with probability at most
`2 h / sqrt(2 π v)`. -/
theorem gauss_interval (v : ℝ≥0) (hv : v ≠ 0) {h : ℝ} (hh : 0 ≤ h) :
    (gaussianReal 0 v).real (Set.Ioo (-h) h) ≤ 2 * h / Real.sqrt (2 * Real.pi * v) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hsq : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
      (fun x _ => gaussianPDFReal_nonneg 0 v x))]
  have hbound : ∀ x ∈ Set.Ioo (-h) h, ‖gaussianPDFReal 0 v x‖ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    intro x _
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 v x), gaussianPDFReal]
    have : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith [sq_nonneg (x - 0)]
    calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * v))
        ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.2 hsq.le)
      _ = (Real.sqrt (2 * Real.pi * v))⁻¹ := mul_one _
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioo (-h) h)
    (f := gaussianPDFReal 0 v) (by simp) hbound
  have h2 : (volume : Measure ℝ).real (Set.Ioo (-h) h) = 2 * h := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [h2] at h1
  have h3 : ∫ x in Set.Ioo (-h) h, gaussianPDFReal 0 v x
      ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * (2 * h) :=
    le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact h1)
  calc ∫ x in Set.Ioo (-h) h, gaussianPDFReal 0 v x
      ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * (2 * h) := h3
    _ = 2 * h / Real.sqrt (2 * Real.pi * v) := by rw [div_eq_mul_inv]; ring

end SP360H

end

#print axioms SP360H.cov_lin
#print axioms SP360H.law_lin
#print axioms SP360H.indep_lin
#print axioms SP360H.gauss_interval

-- End of pathfinding/sp360/lean/ProbH.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_cc5cb9f0
