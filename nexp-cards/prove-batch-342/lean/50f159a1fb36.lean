import Mathlib

/-- Task og-50f159a1fb36: the statement is copied from the task. -/
theorem X :
∀ x y z : Fin 2, z = x*y ∧ z = 1 ↔ x = 1 ∧ y = 1 ∧ z = 1
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

