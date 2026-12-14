import Mathlib

/-
  nexp-cards/c442ce7acca94.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_dce52e99.
-/

/-- Card 442ce7acca94, the author's statement `interpolation_misses`: if every guess fits all earlier feature
vectors and each step misses on its own feature vector, the number of steps is at most the dimension. -/
theorem X {K : Type} [Field K] {n d r : ℕ}
    (x : Fin n → Fin d → K) (actual : Fin r → Fin d → K)
    (guess : Fin n → Fin r → Fin d → K)
    (prior : ∀ i j, i < j → ∀ b,
      (∑ a, x i a * guess j b a) = ∑ a, x i a * actual b a)
    (miss : ∀ i, ∃ b, (∑ a, x i a * guess i b a) ≠ ∑ a, x i a * actual b a) :
    n ≤ d := by
  classical
  have hli : LinearIndependent K x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    rw [not_forall] at hne
    have hnon : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    set j := (Finset.univ.filter fun i => g i ≠ 0).max' hnon with hj
    have hgj : g j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hnon)).2
    have hgt : ∀ i, j < i → g i = 0 := by
      intro i hi
      by_contra h
      have := Finset.le_max' (Finset.univ.filter fun i => g i ≠ 0) i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact absurd (lt_of_lt_of_le hi this) (lt_irrefl _)
    obtain ⟨b, hb⟩ := miss j
    have h0 : ∑ a, (∑ i, g i • x i) a * (guess j b a - actual b a) = 0 := by rw [hg]; simp
    have h1 : ∑ a, (∑ i, g i • x i) a * (guess j b a - actual b a)
        = ∑ i, g i * ∑ a, x i a * (guess j b a - actual b a) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => by ring))
    rw [h1, Finset.sum_eq_single j] at h0
    · have hin : ∑ a, x j a * (guess j b a - actual b a) ≠ 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        exact sub_ne_zero.mpr hb
      exact (mul_ne_zero hgj hin) h0
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt'
      · have := prior i j hlt b
        simp only [mul_sub, Finset.sum_sub_distrib, this, sub_self, mul_zero]
      · rw [hgt i hgt', zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have := hli.fintype_card_le_finrank
  simpa using this

#print axioms X

-- End of nexp-cards/c442ce7acca94.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_dce52e99
