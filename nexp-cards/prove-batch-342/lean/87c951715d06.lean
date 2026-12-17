import Mathlib

/-- Task og-87c951715d06: the statement is copied from the task. -/
theorem X :
∀ a m : ℕ, ∀ q : Fin a → Fin m, ∀ g : Fin m → Fin m, ∀ S : Finset (Fin a), ∀ B : Finset (Fin m), ∀ z : Fin m, g z = z → z ∉ B → (∀ y ∈ (S.image q).filter (fun x ↦ x ≠ z), g y ∉ B) → ∀ x ∈ S, g (q x) ∉ B
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

