import Mathlib

/-- Task og-799c97bb3ebc: the statement is copied from the task. -/
theorem X :
∀ r : ℕ, 1 ≤ r → (2^r-1) ≤ 2*2^(r/2)*(2^((r+1)/2)-1)
 := by
  intro r hr
  have hab : r / 2 + (r + 1) / 2 = r := by omega
  have hb : 1 ≤ (r + 1) / 2 := by omega
  have hpow : 2 ^ (r / 2) * 2 ^ ((r + 1) / 2) = 2 ^ r := by rw [← pow_add, hab]
  have hB : 2 ≤ 2 ^ ((r + 1) / 2) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hb
  have hA : 1 ≤ 2 ^ (r / 2) := Nat.one_le_two_pow
  rw [← hpow]
  generalize 2 ^ (r / 2) = A at *
  generalize 2 ^ ((r + 1) / 2) = B at *
  obtain ⟨c, rfl⟩ : ∃ c, B = c + 2 := ⟨B - 2, by omega⟩
  have e : c + 2 - 1 = c + 1 := by omega
  rw [e]
  apply Nat.sub_le_of_le_add
  nlinarith

