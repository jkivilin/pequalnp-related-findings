import Mathlib

/-- Task og-e2f6ad8ea82d: the statement is copied from the task. -/
theorem X :
∀ n t : ℕ, ∀ e : Fin (2*t) → Fin n, ∀ i : Fin (2*t), ∀ x y z : Fin n → Fin 2, z (e i) = 1 → (∀ j, z j = x j*y j) → x (e i) = 1 ∧ y (e i) = 1 ∧ ∀ j, z (e j) = x (e j)*y (e j)
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

