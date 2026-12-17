import Mathlib

/-- Task og-f656038b4497: the statement is copied from the task. -/
theorem X :
open Finset Classical in
let F := ZMod 2
∀ (n : ℕ) (T : Finset (Fin n → F)) (a b : (Fin n → F) → F), (∀ t ∈ T, ¬ (a t = 1 ∧ b t = 0)) ↔ (∀ t ∈ T, a t * (1 + b t) = 0)
 := by
  intro F n T a b
  have key : ∀ x y : ZMod 2, ¬ (x = 1 ∧ y = 0) ↔ x * (1 + y) = 0 := by decide
  constructor
  · intro h t ht; exact (key _ _).mp (h t ht)
  · intro h t ht; exact (key _ _).mpr (h t ht)

