import Mathlib

/-- Task og-c792ca1b4669: the statement is copied from the task. -/
theorem X :
∀ n k P m : ℕ, k ≤ n → m ≤ P*2^(n+k) → m*2^(n-k) ≤ P*4^n
 := by
  intro n k P m hk h
  have e : 2 ^ (n + k) * 2 ^ (n - k) = 4 ^ n := by
    rw [← pow_add, show n + k + (n - k) = 2 * n by omega, pow_mul]; norm_num
  calc m * 2 ^ (n - k) ≤ P * 2 ^ (n + k) * 2 ^ (n - k) := Nat.mul_le_mul_right _ h
    _ = P * 4 ^ n := by rw [mul_assoc, e]

