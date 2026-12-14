import Mathlib

/-
  nexp-cards/c7ff1ce81505b.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_845352e7.
-/

/-- Card 7ff1ce81505b: a finite family of events `E i` with integer charges `c i ≥ 2 |E i|`. Then
`Σ c i = 2 |⋃ E i| + Σ (c i - 2 |E i|) + 2 Σ_{x ∈ ⋃ E i} (mult x - 1)`, where `mult x` is the number of events
containing `x`. So `2^p - 2 |⋃ E i|` splits exactly into unused total charge `2^p - Σ c i`, the per-event
overcharges, and twice the excess multiplicities, the last written as a sum over points. -/
theorem X {α ι : Type} [DecidableEq α] [Fintype ι] (E : ι → Finset α) (c : ι → ℕ)
    (hc : ∀ i, 2 * (E i).card ≤ c i) :
    ∑ i, c i = 2 * (Finset.univ.biUnion E).card + ∑ i, (c i - 2 * (E i).card)
      + 2 * ∑ x ∈ Finset.univ.biUnion E, ((Finset.univ.filter fun i => x ∈ E i).card - 1) := by
  have hmult : ∀ x ∈ Finset.univ.biUnion E, 1 ≤ (Finset.univ.filter fun i => x ∈ E i).card := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hdouble : ∑ i, (E i).card = ∑ x ∈ Finset.univ.biUnion E, (Finset.univ.filter fun i => x ∈ E i).card := by
    have h1 : ∀ i, (E i).card = ∑ x ∈ Finset.univ.biUnion E, (if x ∈ E i then 1 else 0) := by
      intro i
      rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨⟨i, h⟩, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => (Finset.card_filter _ _).symm)
  have hsplit : ∑ x ∈ Finset.univ.biUnion E, (Finset.univ.filter fun i => x ∈ E i).card
      = (Finset.univ.biUnion E).card
        + ∑ x ∈ Finset.univ.biUnion E, ((Finset.univ.filter fun i => x ∈ E i).card - 1) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => by have := hmult x hx; omega)
  have hover : ∑ i, c i = ∑ i, (c i - 2 * (E i).card) + 2 * ∑ i, (E i).card := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by have := hc i; omega)
  rw [hover, hdouble, hsplit]; ring

#print axioms X

-- End of nexp-cards/c7ff1ce81505b.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_845352e7
