import Mathlib

/-- Task og-7950b4ff7e37: the statement is copied from the task. -/
theorem X :
∀ m : ℕ, let I := Fin m; ∀ U : Finset I, ∀ bad : Finset I → Prop, ∀ i j k : I, i ≠ j → j ≠ k → i ≠ k → i ∉ U → j ∉ U → k ∉ U → bad {i,j,k} → (U ∪ {i,j,k}).card = U.card + 3
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

