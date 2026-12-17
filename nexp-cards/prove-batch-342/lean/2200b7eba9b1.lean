import Mathlib

/-- Task og-2200b7eba9b1: the statement is copied from the task. -/
theorem X :
∀ n k P m : ℕ, k ≤ n → m*2^(n-k) ≤ P*4^n → m ≤ P*2^(n+k)
 := by
  intro n k P m hk h
  have e : 2 ^ (n + k) * 2 ^ (n - k) = 4 ^ n := by
    rw [← pow_add, show n + k + (n - k) = 2 * n by omega, pow_mul]; norm_num
  have h' : m * 2 ^ (n - k) ≤ P * 2 ^ (n + k) * 2 ^ (n - k) := by rw [mul_assoc, e]; exact h
  exact Nat.le_of_mul_le_mul_right h' (by positivity)

