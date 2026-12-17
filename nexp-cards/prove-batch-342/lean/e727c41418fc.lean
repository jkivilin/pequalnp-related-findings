import Mathlib

/-- Task og-e727c41418fc: the statement is copied from the task. -/
theorem X :
∀ (n : ℕ) (S : Finset (Fin n)), ∀ (z : Fin n) (d : ℕ), z ∈ S → S.card ≤ d → (S.filter (fun x ↦ x ≠ z)).card ≤ d-1
 := by
  intro n S z d hz hd
  rw [Finset.filter_ne', Finset.card_erase_of_mem hz]
  omega

