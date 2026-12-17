import Mathlib

/-- Task og-ac1072942f77: the statement is copied from the task. -/
theorem X :
∀ t a b c : ZMod 2, t = 0 → t+a+b+c = 0 → a+b+c = 0
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

