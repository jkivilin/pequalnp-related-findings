import Mathlib

/-- Task og-299b75ff6b05: the statement is copied from the task. -/
theorem X :
∀ (k : ℕ), let W := Fin (k+1) → Fin 2; let V := W × W × W; (0 : V) ∉ (Finset.univ.filter (fun p : V ↦ p.2.2 0 = 1 ∧ ∀ i, p.2.2 i = p.1 i * p.2.1 i))
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

