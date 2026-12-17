import Mathlib

/-- Task og-f1a3d071562a: the statement is copied from the task. -/
theorem X :
open Finset Classical in
let F := ZMod 2
∀ a b c d : F, (∀ x y : F, a*x+b*y+c*(x*y) = d) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

