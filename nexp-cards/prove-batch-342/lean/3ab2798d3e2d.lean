import Mathlib

/-- Task og-3ab2798d3e2d: the statement is copied from the task. -/
theorem X :
∀ m r : ℕ, ∀ a : Fin (m * (m-1) * (m-2)) → Fin (2^r-1) → ℕ, (∀ i, (2^((r+1)/2)-1) ≤ ∑ j, a i j) → (m * (m-1) * (m-2)) * (2^((r+1)/2)-1) ≤ ∑ j, ∑ i, a i j
 := by
  intro m r a h
  rw [Finset.sum_comm]
  calc (m * (m - 1) * (m - 2)) * (2 ^ ((r + 1) / 2) - 1)
      = ∑ _i : Fin (m * (m - 1) * (m - 2)), (2 ^ ((r + 1) / 2) - 1) := by simp
    _ ≤ ∑ i, ∑ j, a i j := Finset.sum_le_sum (fun i _ => h i)

