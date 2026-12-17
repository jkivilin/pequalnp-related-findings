import Mathlib

/-- Task og-20b5bc53e606: the statement is copied from the task. -/
theorem X :
∀ n t : ℕ, 1 ≤ t → 3*n ≤ 2^t → 2*(3*n*2^(t+1)*2^(4*t-2)) ≤ 2^(6*t)
 := by
  intro n t ht h
  have hp : 2 * (2 ^ t * 2 ^ (t + 1) * 2 ^ (4 * t - 2)) = 2 ^ (6 * t) := by
    rw [← pow_add, ← pow_add, ← pow_succ']; congr 1; omega
  have hm : 3 * n * 2 ^ (t + 1) * 2 ^ (4 * t - 2) ≤ 2 ^ t * 2 ^ (t + 1) * 2 ^ (4 * t - 2) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
  omega

