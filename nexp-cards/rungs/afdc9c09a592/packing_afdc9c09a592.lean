import Mathlib

/-
  nexp-cards/rungs/afdc9c09a592/packing_afdc9c09a592.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_77e1468e.
-/

open Finset

/-- Card 4c343f9fd7f0, the author's statement verbatim (origin proposal). The map `(S, e) ↦ Σ_S a + e` is
injective on `F × E`: cancel the common indices and look at the largest index of the symmetric difference. -/
theorem trigger_packing {G : Type} [AddCommGroup G] {n h : ℕ}
    (a : Fin n → G) (E U : Finset G) (F : Finset (Finset (Fin n)))
    (small : ∀ S ∈ F, S.card ≤ h)
    (inside : ∀ S ∈ F, ∀ e ∈ E, (∑ j ∈ S, a j) + e ∈ U)
    (blocked : ∀ i (P Q : Finset (Fin n)), P.card < h → Q.card ≤ h →
      (∀ j ∈ P ∪ Q, j < i) → ∀ e ∈ E, ∀ f ∈ E,
      a i ≠ (∑ j ∈ Q, a j) + f - ((∑ j ∈ P, a j) + e)) :
    F.card * E.card ≤ U.card := by
  classical
  have key : ∀ (S S' : Finset (Fin n)) (e e' : G), S.card ≤ h → S'.card ≤ h → e ∈ E → e' ∈ E →
      (∑ j ∈ S, a j) + e = (∑ j ∈ S', a j) + e' → ∀ i, i ∈ S \ S' →
      (∀ j, j ∈ S \ S' ∨ j ∈ S' \ S → j ≤ i) → False := by
    intro S S' e e' hS hS' he he' heq i hi hmax
    have h1 := Finset.sum_inter_add_sum_sdiff S S' a
    have h2 := Finset.sum_inter_add_sum_sdiff S' S a
    have h3 := Finset.add_sum_erase (S \ S') a hi
    rw [Finset.inter_comm S' S] at h2
    rw [← h1, ← h2, ← h3] at heq
    rw [add_assoc, add_assoc, add_assoc] at heq
    have h5 := add_left_cancel heq
    refine blocked i ((S \ S').erase i) (S' \ S) ?_ ?_ ?_ e he e' he' (eq_sub_of_add_eq h5)
    · exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem hi)
        (le_trans (Finset.card_le_card Finset.sdiff_subset) hS)
    · exact le_trans (Finset.card_le_card Finset.sdiff_subset) hS'
    · intro j hj
      rcases Finset.mem_union.mp hj with hjP | hjQ
      · exact lt_of_le_of_ne (hmax j (Or.inl (Finset.mem_of_mem_erase hjP))) (Finset.ne_of_mem_erase hjP)
      · refine lt_of_le_of_ne (hmax j (Or.inr hjQ)) ?_
        intro hji
        rw [hji] at hjQ
        exact (Finset.mem_sdiff.mp hjQ).2 (Finset.mem_sdiff.mp hi).1
  have hinj : Set.InjOn (fun q : Finset (Fin n) × G => (∑ j ∈ q.1, a j) + q.2) (↑(F ×ˢ E)) := by
    rintro ⟨S, e⟩ hSe ⟨S', e'⟩ hSe' heq
    have hSe : S ∈ F ∧ e ∈ E := by simpa using hSe
    have hSe' : S' ∈ F ∧ e' ∈ E := by simpa using hSe'
    have heq' : (∑ j ∈ S, a j) + e = (∑ j ∈ S', a j) + e' := heq
    have hSS : S = S' := by
      by_contra hne
      have hT : ((S \ S') ∪ (S' \ S)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        rw [Finset.union_eq_empty] at h0
        exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h0.1)
          (Finset.sdiff_eq_empty_iff_subset.mp h0.2))
      have hmax : ∀ j, j ∈ S \ S' ∨ j ∈ S' \ S → j ≤ ((S \ S') ∪ (S' \ S)).max' hT :=
        fun j hj => Finset.le_max' _ j (Finset.mem_union.mpr hj)
      rcases Finset.mem_union.mp (Finset.max'_mem _ hT) with hi | hi
      · exact key S S' e e' (small S hSe.1) (small S' hSe'.1) hSe.2 hSe'.2 heq' _ hi hmax
      · exact key S' S e' e (small S' hSe'.1) (small S hSe.1) hSe'.2 hSe.2 heq'.symm _ hi
          (fun j hj => hmax j hj.symm)
    subst hSS
    have hee : e = e' := add_left_cancel heq'
    rw [hee]
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn _ ?_ hinj
  intro q hq
  have hq' : q.1 ∈ F ∧ q.2 ∈ E := by simpa using hq
  exact inside q.1 hq'.1 q.2 hq'.2

/-- **Explicit history cutoff.** If every sum of at most `h` of the labels, shifted by any element of `E`, lies
in `U`, then `C(n, h) · |E| ≤ |U|` for a history of `n` labels. -/
theorem history_cutoff {G : Type} [AddCommGroup G] {n h : ℕ}
    (a : Fin n → G) (E U : Finset G)
    (inside : ∀ S : Finset (Fin n), S.card ≤ h → ∀ e ∈ E, (∑ j ∈ S, a j) + e ∈ U)
    (blocked : ∀ i (P Q : Finset (Fin n)), P.card < h → Q.card ≤ h →
      (∀ j ∈ P ∪ Q, j < i) → ∀ e ∈ E, ∀ f ∈ E,
      a i ≠ (∑ j ∈ Q, a j) + f - ((∑ j ∈ P, a j) + e)) :
    n.choose h * E.card ≤ U.card := by
  have h1 := trigger_packing a E U ((Finset.univ : Finset (Fin n)).powersetCard h)
    (fun S hS => le_of_eq (Finset.mem_powersetCard.mp hS).2)
    (fun S hS e he => inside S (le_of_eq (Finset.mem_powersetCard.mp hS).2) e he) blocked
  rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1

/-- The same with sets of size at most one: `(n + 1) · |E| ≤ |U|` whenever `h ≥ 1`. -/
theorem history_cutoff_linear {G : Type} [AddCommGroup G] {n h : ℕ} (hh : 1 ≤ h)
    (a : Fin n → G) (E U : Finset G)
    (inside : ∀ S : Finset (Fin n), S.card ≤ h → ∀ e ∈ E, (∑ j ∈ S, a j) + e ∈ U)
    (blocked : ∀ i (P Q : Finset (Fin n)), P.card < h → Q.card ≤ h →
      (∀ j ∈ P ∪ Q, j < i) → ∀ e ∈ E, ∀ f ∈ E,
      a i ≠ (∑ j ∈ Q, a j) + f - ((∑ j ∈ P, a j) + e)) :
    (n + 1) * E.card ≤ U.card := by
  classical
  have hcard : (insert (∅ : Finset (Fin n)) ((Finset.univ : Finset (Fin n)).powersetCard 1)).card = n + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.choose_one_right]
    intro hmem
    have := (Finset.mem_powersetCard.mp hmem).2
    simp at this
  have hsmall : ∀ S ∈ insert (∅ : Finset (Fin n)) ((Finset.univ : Finset (Fin n)).powersetCard 1),
      S.card ≤ h := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · simp
    · rw [(Finset.mem_powersetCard.mp hS).2]; exact hh
  have h1 := trigger_packing a E U _ hsmall (fun S hS e he => inside S (hsmall S hS) e he) blocked
  rwa [hcard] at h1

-- End of nexp-cards/rungs/afdc9c09a592/packing_afdc9c09a592.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_77e1468e
