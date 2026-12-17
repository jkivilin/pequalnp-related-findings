import Mathlib

/-- Task og-d11a70ea232c: the statement is copied from the task. -/
theorem X :
∀ m : ℕ, let I := Fin m; ∀ U : Finset I, ∀ bad : Finset I → Prop, ∀ L : Finset (Finset I), (∀ A ∈ L, A ⊆ U) → (∀ A : Finset I, A.card = 3 → bad A → ∃ B ∈ L, ∃ i ∈ A, i ∈ B) → ∀ A : Finset I, A.card = 3 → (∀ i ∈ A, i ∉ U) → ¬bad A
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

