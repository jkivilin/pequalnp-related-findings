import Mathlib

/-- Task og-ba72787cfb63: the statement is copied from the task. -/
theorem X :
∀ (t : ℕ), 1 ≤ t → 2^t * (2^(t+2)-1) * 2^(4*t-2) + 2 ≤ (2:ℕ)^(6*t)
 := by
  have key : ∀ t : ℕ, 1 ≤ t → 2 ^ t * (2 ^ (t + 2) - 1) * 2 ^ (4 * t - 2) + 2 ≤ 2 ^ (6 * t) := by
    intro t ht
    have hp : 2 ^ t * 2 ^ (t + 2) * 2 ^ (4 * t - 2) = 2 ^ (6 * t) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hAC : 2 ≤ 2 ^ t * 2 ^ (4 * t - 2) := by
      have h1 : 2 ≤ 2 ^ t := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
      have h2 : 1 ≤ 2 ^ (4 * t - 2) := Nat.one_le_two_pow
      nlinarith
    have hB : 1 ≤ 2 ^ (t + 2) := Nat.one_le_two_pow
    rw [← hp]
    generalize 2 ^ t = A at *
    generalize 2 ^ (t + 2) = B at *
    generalize 2 ^ (4 * t - 2) = C at *
    obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  exact key

