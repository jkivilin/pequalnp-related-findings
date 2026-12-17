import Mathlib

/-- Task og-5299cc3e9643: the statement is copied from the task. -/
theorem X :
∀ n D : ℕ, 2 * 101^n ≤ 50^n * D → (101^n / 100^n + 1) * 2^n ≤ D
 := by
  intro n D h
  have h100 : (100 : ℕ) ^ n = 50 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hq := Nat.div_mul_le_self (101 ^ n) (100 ^ n)
  have h1 : (100 : ℕ) ^ n ≤ 101 ^ n := Nat.pow_le_pow_left (by norm_num) n
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 50 ^ n by positivity)
  calc 50 ^ n * ((101 ^ n / 100 ^ n + 1) * 2 ^ n)
      = 101 ^ n / 100 ^ n * 100 ^ n + 100 ^ n := by rw [h100]; ring
    _ ≤ 101 ^ n + 101 ^ n := add_le_add hq h1
    _ = 2 * 101 ^ n := by ring
    _ ≤ 50 ^ n * D := h

