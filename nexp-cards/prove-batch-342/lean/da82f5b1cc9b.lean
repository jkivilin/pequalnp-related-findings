import Mathlib

/-- Task og-da82f5b1cc9b: the statement is copied from the task. -/
theorem X :
∀ (k : ℕ), let W := Fin (k+1) → Fin 2; let V := W × W × W; ∀ f : V ≃ V, (∀ x y, f (x+y) = f x + f y) → f 0 = 0
 := by
  intro k W V f hf
  have h := hf 0 0
  simpa using h

