import Mathlib

/-- Task og-3fde022e494d: the statement is copied from the task. -/
theorem X :
∀ n k e r : ℕ, 1 ≤ k → e ≤ r → n ≤ 2^(e+1) → n ≤ k * 2^(r-e+1) → n^2 ≤ 4*k*2^r
 := by
  intro n k e r hk he h3 h4
  have hp : 2 ^ (e + 1) * 2 ^ (r - e + 1) = 4 * 2 ^ r := by
    rw [← pow_add, show e + 1 + (r - e + 1) = r + 2 by omega, pow_add]; ring
  calc n ^ 2 = n * n := sq n
    _ ≤ 2 ^ (e + 1) * (k * 2 ^ (r - e + 1)) := Nat.mul_le_mul h3 h4
    _ = k * (2 ^ (e + 1) * 2 ^ (r - e + 1)) := by ring
    _ = k * (4 * 2 ^ r) := by rw [hp]
    _ = 4 * k * 2 ^ r := by ring

