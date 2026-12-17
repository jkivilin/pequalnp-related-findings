import Mathlib

/-- Task og-102b0485b5df: the statement is copied from the task. -/
theorem X :
open Finset Classical in
let F := ZMod 2
∀ a b c : F, (c ≠ a*b ∧ c+a ≠ a*b) ↔ (a = 0 ∧ c = 1)
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

