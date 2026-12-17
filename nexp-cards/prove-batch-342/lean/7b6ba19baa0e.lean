import Mathlib

/-- Task og-7b6ba19baa0e: the statement is copied from the task. -/
theorem X :
∀ n s k r m : ℕ, k ≤ n → s ≤ k+r → m ≤ 2^(n+s) → m*2^(n-k) ≤ 2^r*4^n
 := by
  intro n s k r m hk hs h
  calc m * 2 ^ (n - k) ≤ 2 ^ (n + s) * 2 ^ (n - k) := Nat.mul_le_mul_right _ h
    _ = 2 ^ (n + s + (n - k)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (r + 2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ r * 4 ^ n := by rw [pow_add, pow_mul]; norm_num

