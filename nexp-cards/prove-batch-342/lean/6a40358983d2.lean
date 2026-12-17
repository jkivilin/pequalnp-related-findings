import Mathlib

/-- Task og-6a40358983d2: the statement is copied from the task. -/
theorem X :
∀ a m b : ℕ, ∀ U : Finset (Fin m), ∀ E : Fin m → Finset (Fin a), (∀ x ∈ U, (E x).card ≤ b) → U.card*b + 1 ≤ a → ∃ i, ∀ x ∈ U, i ∉ E x
 := by
  intro a m b U E hE h
  by_contra hc
  push_neg at hc
  have hsub : (Finset.univ : Finset (Fin a)) ⊆ U.biUnion E := by
    intro i _
    obtain ⟨x, hx, hi⟩ := hc i
    exact Finset.mem_biUnion.mpr ⟨x, hx, hi⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (U.biUnion E).card ≤ U.card * b := by
    calc (U.biUnion E).card ≤ ∑ x ∈ U, (E x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ U, b := Finset.sum_le_sum hE
      _ = U.card * b := by simp
  simp at h1
  omega

