import Mathlib

/-- Task og-aefe7c54b7b6: the statement is copied from the task. -/
theorem X :
∀ n k r : ℕ, 1 ≤ n → 2^(5*r) ≤ n^7 → n^2 ≤ 4*k*2^r → n^3 ≤ (4*k)^5
 := by
  intro n k r hn h2 h3
  have h1 : (n ^ 2) ^ 5 ≤ (4 * k * 2 ^ r) ^ 5 := Nat.pow_le_pow_left h3 5
  have e : (4 * k * 2 ^ r) ^ 5 = (4 * k) ^ 5 * 2 ^ (5 * r) := by
    rw [mul_pow, ← pow_mul, mul_comm r 5]
  have h4 : (4 * k) ^ 5 * 2 ^ (5 * r) ≤ (4 * k) ^ 5 * n ^ 7 := Nat.mul_le_mul_left _ h2
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < n ^ 7 by positivity)
  calc n ^ 3 * n ^ 7 = (n ^ 2) ^ 5 := by ring
    _ ≤ (4 * k * 2 ^ r) ^ 5 := h1
    _ = (4 * k) ^ 5 * 2 ^ (5 * r) := e
    _ ≤ (4 * k) ^ 5 * n ^ 7 := h4

