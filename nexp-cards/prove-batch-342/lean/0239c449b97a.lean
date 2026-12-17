import Mathlib

/-- Task og-0239c449b97a: the statement is copied from the task. -/
theorem X :
∀ (m n D : ℕ) (S : Finset (Fin m)) (e z : Fin m → ℕ), 1 ≤ D → (∑ x ∈ S, z x) ≤ D → (∀ x ∈ S, D * 2^(e x) ≤ 4^n * z x) → (∑ x ∈ S, 2^(e x)) ≤ 4^n
 := by
  intro m n D S e z hD h2 h3
  have h4 : D * ∑ x ∈ S, 2 ^ (e x) ≤ D * 4 ^ n := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ S, D * 2 ^ (e x) ≤ ∑ x ∈ S, 4 ^ n * z x := Finset.sum_le_sum h3
      _ = 4 ^ n * ∑ x ∈ S, z x := by rw [Finset.mul_sum]
      _ ≤ 4 ^ n * D := Nat.mul_le_mul_left _ h2
      _ = D * 4 ^ n := mul_comm _ _
  exact Nat.le_of_mul_le_mul_left h4 hD

