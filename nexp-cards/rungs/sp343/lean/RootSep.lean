import Mathlib

/-
  nexp-cards/rungs/sp343/lean/RootSep.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_de17c239.
-/

open Finset

/-- If a probability vector `p` puts its largest mass `p a0` on one point and the values
`z a` are unit complex numbers with pairwise squared distance at least `c`, then the mean
`∑ p a * z a` has squared modulus at most `1 - (c/2) (1 - p a0)`. -/
theorem one_sub_normSq_mean_ge {m : ℕ} (p : Fin m → ℝ) (z : Fin m → ℂ) (c : ℝ)
    (hc : 0 ≤ c) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (hz : ∀ a, Complex.normSq (z a) = 1)
    (hsep : ∀ a b, a ≠ b → c ≤ Complex.normSq (z a - z b))
    (a0 : Fin m) (hmax : ∀ a, p a ≤ p a0) :
    c / 2 * (1 - p a0) ≤ 1 - Complex.normSq (∑ a, (p a : ℂ) * z a) := by
  set d : Fin m → Fin m → ℝ := fun a b => Complex.normSq (z a - z b) with hd
  have hre : ∀ a b, (z a * (starRingEnd ℂ) (z b)).re = 1 - d a b / 2 := by
    intro a b
    have h := Complex.normSq_sub (z a) (z b)
    rw [hz a, hz b] at h
    simp only [hd]
    linarith
  have hC : ((Complex.normSq (∑ a, (p a : ℂ) * z a) : ℝ) : ℂ)
      = ∑ a, ∑ b, ((p a * p b : ℝ) : ℂ) * (z a * (starRingEnd ℂ) (z b)) := by
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hexp : Complex.normSq (∑ a, (p a : ℂ) * z a)
      = ∑ a, ∑ b, p a * p b * (1 - d a b / 2) := by
    have := congrArg Complex.re hC
    simp only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] at this
    rw [this]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [hre]
  have hsq : ∑ a, ∑ b, p a * p b = 1 := by
    rw [← Finset.sum_mul_sum, hsum, one_mul]
  have hdiag : ∑ a, p a * p a ≤ p a0 := by
    calc ∑ a, p a * p a ≤ ∑ a, p a * p a0 :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hmax a) (hp a))
      _ = p a0 := by rw [← Finset.sum_mul, hsum, one_mul]
  have hlow : ∀ a b, p a * p b * (c * (1 - if a = b then 1 else 0)) ≤ p a * p b * d a b := by
    intro a b
    have hab : 0 ≤ p a * p b := mul_nonneg (hp a) (hp b)
    by_cases h : a = b
    · subst h
      simp only [ite_true, sub_self, mul_zero]
      exact mul_nonneg hab (Complex.normSq_nonneg _)
    · simp only [h, ite_false, sub_zero, mul_one]
      exact mul_le_mul_of_nonneg_left (hsep a b h) hab
  have hsumlow : ∑ a, ∑ b, p a * p b * (c * (1 - if a = b then 1 else 0))
      = c * (1 - ∑ a, p a * p a) := by
    have : ∀ a, ∑ b, p a * p b * (c * (1 - if a = b then 1 else 0))
        = c * (p a * ∑ b, p b) - c * (p a * p a) := by
      intro a
      have e : ∀ b, p a * p b * (c * (1 - if a = b then 1 else 0))
          = c * (p a * p b) - c * (p a * p b * (if a = b then 1 else 0)) := by
        intro b; ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      simp [Finset.sum_ite_eq]
    simp only [this, hsum, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hmain : c * (1 - ∑ a, p a * p a) ≤ ∑ a, ∑ b, p a * p b * d a b := by
    rw [← hsumlow]
    exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hlow a b))
  have hval : 1 - Complex.normSq (∑ a, (p a : ℂ) * z a)
      = (∑ a, ∑ b, p a * p b * d a b) / 2 := by
    rw [hexp]
    have e : ∀ a b, p a * p b * (1 - d a b / 2) = p a * p b - p a * p b * d a b / 2 := by
      intro a b; ring
    simp only [e, Finset.sum_sub_distrib, hsq, ← Finset.sum_div]
    ring
  rw [hval]
  nlinarith [hmain, hdiag, hc]

#print axioms one_sub_normSq_mean_ge

-- End of nexp-cards/rungs/sp343/lean/RootSep.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_de17c239
