import Mathlib

/-- Task og-7d49930f0d5a: the statement is copied from the task. -/
theorem X :
∀ n : ℕ, ∀ t : ℕ, 2^n ≤ t → 3*t*3^n + 2^n*2^n ≤ 4*t*3^n
 := by
  intro n t h
  have h3 : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have h4 : 2 ^ n * 2 ^ n ≤ t * 3 ^ n := Nat.mul_le_mul h h3
  nlinarith

