import Mathlib

/-- Task og-a58edf8a2529: the statement is copied from the task. -/
theorem X :
∀ m : ℕ, ∀ e : Fin m → Fin m → Fin m → ℕ, (∀ i j k, i ≠ j → j ≠ k → i ≠ k → 2^(e i j k) ≤ (2:ℕ)^0) → ∀ i j k, i ≠ j → j ≠ k → i ≠ k → e i j k = 0
 := by
  intro m e h i j k hij hjk hik
  have h1 := h i j k hij hjk hik
  have h2 : e i j k ≤ 0 := (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
  omega

