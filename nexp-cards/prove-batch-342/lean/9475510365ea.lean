import Mathlib

/-- Task og-9475510365ea: the statement is copied from the task. -/
theorem X :
∀ n m : ℕ, m ≤ 2^n → m * 2^n ≤ 4^n
 := by
  intro n m h
  calc m * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h
    _ = 4 ^ n := by rw [← mul_pow]; norm_num

