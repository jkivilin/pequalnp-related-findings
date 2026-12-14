import Mathlib

/-
  ma-advice-route/lean/Concentrate.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_83baf971.
-/

theorem concentrate {ι : Type} (s : Finset ι) (H B : ℕ)
    (cost : ℕ → Finset ι → ℝ) (good : ℕ → Finset ι → Prop)
    (a m : ℝ) (ha : 0 < a) (hs : s.Nonempty)
    (floorCost : ∀ u : Finset ι, u ⊆ s → u.Nonempty → m ≤ cost H u)
    (start : a^H * cost 0 s < m)
    (step : ∀ j < H, ∀ u : Finset ι, u ⊆ s → u.Nonempty → ¬ good j u →
      ∃ v : Finset ι, v ⊆ u ∧ u.card ≤ B * v.card ∧
        cost (j+1) v ≤ a * cost j u) :
    ∃ j < H, ∃ u : Finset ι, u ⊆ s ∧ u.Nonempty ∧
      s.card ≤ B^j * u.card ∧ good j u := by
  by_contra hne
  push Not at hne
  have key : ∀ j ≤ H, ∃ u : Finset ι, u ⊆ s ∧ u.Nonempty ∧
      s.card ≤ B^j * u.card ∧ cost j u ≤ a^j * cost 0 s := by
    intro j
    induction j with
    | zero => intro _; exact ⟨s, subset_rfl, hs, by simp, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨u, hus, hun, hcard, hcost⟩ := ih (by omega)
      have hng : ¬ good j u := hne j (by omega) u hus hun hcard
      obtain ⟨v, hvu, hc, hcv⟩ := step j (by omega) u hus hun hng
      have hvn : v.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        subst h
        have h1 : 0 < u.card := Finset.card_pos.mpr hun
        have h2 : u.card ≤ B * 0 := by simpa using hc
        omega
      refine ⟨v, hvu.trans hus, hvn, ?_, ?_⟩
      · calc s.card ≤ B^j * u.card := hcard
          _ ≤ B^j * (B * v.card) := Nat.mul_le_mul_left _ hc
          _ = B^(j+1) * v.card := by ring
      · calc cost (j+1) v ≤ a * cost j u := hcv
          _ ≤ a * (a^j * cost 0 s) := mul_le_mul_of_nonneg_left hcost ha.le
          _ = a^(j+1) * cost 0 s := by ring
  obtain ⟨u, hus, hun, _, hcost⟩ := key H le_rfl
  have := floorCost u hus hun
  linarith

#print axioms concentrate

-- End of ma-advice-route/lean/Concentrate.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_83baf971
