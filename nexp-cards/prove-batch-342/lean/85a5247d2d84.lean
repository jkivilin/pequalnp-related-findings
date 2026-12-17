import Mathlib

/-- Task og-85a5247d2d84: the statement is copied from the task. -/
theorem X :
open Finset Classical in
let F := ZMod 2
∀ a b c : F, (c ≠ a*b ∧ a ≠ b*c) ↔ (b = 1 ∧ a ≠ c) ∨ (b = 0 ∧ a = 1 ∧ c = 1)
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

