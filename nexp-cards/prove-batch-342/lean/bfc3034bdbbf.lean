import Mathlib

/-- Task og-bfc3034bdbbf: the statement is copied from the task. -/
theorem X :
open Finset Classical in
let F := ZMod 2
let E := Fin 3 → F
let good := fun t : E ↦ t 2 = t 0 * t 1
∀ t : E, ¬ good t ↔ (t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 1) ∨ (t 2 = t 0 + t 1 ∧ t ≠ 0)
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

