import Mathlib

/-- Task og-0accc9251e4a: the statement is copied from the task. -/
theorem X :
open Finset Classical in
let F := ZMod 2
∀ a b c d : F, (∀ y : F, a+b*y+c*y = d) ↔ a = d ∧ b = c
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

