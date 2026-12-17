import Mathlib

/-- Task og-9f6f7240bf4e: the statement is copied from the task. -/
theorem X :
∀ t n u b r : ℕ, 1 ≤ r → u ≤ 3*n*(2^(t+2)-1) → b ≤ 2^(4*t-2) → 3*n*(2^(t+2)-1)*2^(4*t-2)+2 ≤ 2^(6*t) → u*(b*r)+1 ≤ (2^(6*t)-1)*r
 := by
  intro t n u b r hr hu hb h
  have hub : u * b ≤ 3 * n * (2 ^ (t + 2) - 1) * 2 ^ (4 * t - 2) := Nat.mul_le_mul hu hb
  generalize 3 * n * (2 ^ (t + 2) - 1) * 2 ^ (4 * t - 2) = X at *
  generalize 2 ^ (6 * t) = Y at *
  obtain ⟨e, rfl⟩ : ∃ e, Y = X + 2 + e := ⟨Y - (X + 2), by omega⟩
  have e1 : X + 2 + e - 1 = X + 1 + e := by omega
  rw [e1]
  have h2 : u * b * r ≤ X * r := Nat.mul_le_mul_right _ hub
  nlinarith

