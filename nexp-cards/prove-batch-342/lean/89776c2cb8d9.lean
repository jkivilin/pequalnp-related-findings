import Mathlib

/-- Task og-89776c2cb8d9: the statement is copied from the task. -/
theorem X :
∀ m n : ℕ, 8*n ≤ 3*(m-2) → 512*n^3 ≤ 27*(m * (m-1) * (m-2))
 := by
  intro m n h
  by_cases hm : 2 ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have e1 : 2 + d - 2 = d := by omega
    have e2 : 2 + d - 1 = d + 1 := by omega
    rw [e1] at h
    rw [e1, e2]
    have h3 : (8 * n) ^ 3 ≤ (3 * d) ^ 3 := Nat.pow_le_pow_left h 3
    nlinarith [h3, Nat.zero_le d, Nat.zero_le (d * d)]
  · have e : m - 2 = 0 := by omega
    rw [e] at h
    have hn : n = 0 := by omega
    subst hn
    simp

