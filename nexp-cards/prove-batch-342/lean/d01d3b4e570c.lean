import Mathlib

/-- Task og-d01d3b4e570c: the statement is copied from the task. -/
theorem X :
∀ n : ℕ, ∀ Y : (Fin n → ℕ) → (Fin n → ℕ) → ZMod 2, ∀ (a b c d : (Fin n → ℕ)) (L : (Fin n → ℕ) → ZMod 2), Y (a+c) (b+c) = L c → Y (a+d) (b+d) = L d → Y (a+c) (b+c) + Y (a+c) (b+d) + Y (a+d) (b+c) + Y (a+d) (b+d) = L c + L d → Y (a+c) (b+d) = Y (a+d) (b+c)
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

