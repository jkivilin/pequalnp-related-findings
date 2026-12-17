import Mathlib

/-- Task og-749c4a600acd: the statement is copied from the task. -/
theorem X :
open Finset Classical in
let F := ZMod 2
∀ x y z : F, (x = 1 ∧ z = x*y) ↔ (x = 1 ∧ y + z = 0)
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

