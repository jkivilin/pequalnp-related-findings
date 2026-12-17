import Mathlib

/-- Task og-d253c3c08970: the statement is copied from the task. -/
theorem X :
∀ (n m d : ℕ) (z : Fin n) (S : Finset (Fin n)) (A : Fin m → Finset (Fin n)), (∀ i, z ∈ A i ∧ (A i).card ≤ d) → (∀ x ∈ S, x ≠ z ∧ ∃ i, x ∈ A i) → S.card ≤ m*(d-1)
 := by
  intro n m d z S A hA hS
  have hsub : S ⊆ Finset.univ.biUnion (fun i => (A i).erase z) := by
    intro x hx
    obtain ⟨hxz, i, hi⟩ := hS x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_erase.mpr ⟨hxz, hi⟩⟩
  calc S.card ≤ (Finset.univ.biUnion (fun i => (A i).erase z)).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin m, ((A i).erase z).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, (d - 1) := Finset.sum_le_sum (fun i _ => by
        rw [Finset.card_erase_of_mem (hA i).1]
        have := (hA i).2
        omega)
    _ = m * (d - 1) := by simp

