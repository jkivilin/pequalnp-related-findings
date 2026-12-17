import Mathlib

/-- Task og-70404e01f0ab: the statement is copied from the task. -/
theorem X :
∀ r e : ℕ, r ≤ 2*e → (2^((r+1)/2)-1) ≤ 2^e-1
 := by
  intro r e h
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1

