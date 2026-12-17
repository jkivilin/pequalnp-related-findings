import Mathlib

/-- Task og-feb95de8efa5: the statement is copied from the task. -/
theorem X :
∀ a b c d e f g h : ZMod 2, a+b+c = 0 → d+e+f = 0 → a+d+(b+e)+(c+f+g+h) = 0 → g = h
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

