import Mathlib

/-
  nexp-cards/c63120a178ad2.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_ebce8063.
-/

/-- Card 63120a178ad2, the author's statement: the filtered inverse keeps the true minimum `u`, admits nothing
below it, and leaves at most `B + 1` labels. -/
theorem X : ∀ (n B : ℕ) (F : Finset (Fin n)) (u : Fin n) (p : Fin n → ℕ), u ∈ F → (∀ v ∈ F, u ≤ v) → (∀ v ∈ F, p v ≤ p u + B) → let C := F.filter (fun v => ∃ S ∈ F.powerset, v ∈ S ∧ (∀ t ∈ S, v ≤ t) ∧ S.card + p v = F.card + p u)
u ∈ C ∧ (∀ v ∈ C, u ≤ v) ∧ C.card ≤ B + 1 := by
  intro n B F u p hu hmin hp C
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨hu, F, Finset.mem_powerset.mpr (Finset.Subset.refl F), hu, hmin, rfl⟩
  · intro v hv
    exact hmin v (Finset.mem_filter.mp hv).1
  · have hsmall : ∀ v ∈ C, (F.filter fun t => t < v).card ∈ Finset.range (B + 1) := by
      intro v hv
      obtain ⟨hvF, S, hS, hvS, hSmin, hcard⟩ := Finset.mem_filter.mp hv
      have hsub : S ⊆ F.filter fun t => ¬ t < v := by
        intro t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hS ht, not_lt.mpr (hSmin t ht)⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_filter_add_card_filter_not (s := F) (fun t => t < v)
      have h3 := hp v hvF
      rw [Finset.mem_range]
      omega
    have hinj : Set.InjOn (fun v => (F.filter fun t => t < v).card) (C : Set (Fin n)) := by
      intro v hv v' hv' heq
      by_contra hne
      have hvF := (Finset.mem_filter.mp hv).1
      have hv'F := (Finset.mem_filter.mp hv').1
      have key : ∀ w w' : Fin n, w ∈ F → w < w' →
          (F.filter fun t => t < w).card < (F.filter fun t => t < w').card := by
        intro w w' hw hlt
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨w, Finset.mem_filter.mpr ⟨hw, hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
        · intro t ht
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨h1, lt_trans h2 hlt⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd heq (ne_of_lt (key v v' hvF h))
      · exact absurd heq.symm (ne_of_lt (key v' v hv'F h))
    have := Finset.card_le_card_of_injOn _ hsmall hinj
    simpa using this

#print axioms X

-- End of nexp-cards/c63120a178ad2.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_ebce8063
