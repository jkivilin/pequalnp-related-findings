import Mathlib

/-- Task og-fa6b0cfab639: the statement is copied from the task. -/
theorem X :
∀ m n r k : ℕ, 512*n^3 ≤ 27*(m * (m-1) * (m-2)) → (m * (m-1) * (m-2)) ≤ 2*2^(r/2)*k^3 → (2*n)^3 ≤ 2^(r/2)*k^3
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

