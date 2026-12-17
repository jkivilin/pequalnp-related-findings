import Mathlib

/-- Task og-3580e7c1cdd7: the statement is copied from the task. -/
theorem X :
∀ n m d : ℕ, ∀ S : Fin (3*n) → Finset (Fin m), (∀ i, (S i).card + 1 ≤ 2^d) → (Finset.univ.biUnion S).card ≤ 3*n*(2^d-1)
 := by
  intro n m d S h
  calc (Finset.univ.biUnion S).card ≤ ∑ i : Fin (3 * n), (S i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin (3 * n), (2 ^ d - 1) := Finset.sum_le_sum (fun i _ => by have := h i; omega)
    _ = 3 * n * (2 ^ d - 1) := by simp

