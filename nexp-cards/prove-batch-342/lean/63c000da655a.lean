import Mathlib

/-- Task og-63c000da655a: the statement is copied from the task. -/
theorem X :
∀ x y u v : ℕ, x ≤ 1 → y ≤ 1 → u ≤ 1 → v ≤ 1 → x+y = u+v → ∃ a b k l : ℕ, a ≤ 1 ∧ b ≤ 1 ∧ k ≤ 1 ∧ l ≤ 1 ∧ x=a+k ∧ y=b+l ∧ u=a+l ∧ v=b+k
 := by
  intro x y u v hx hy hu hv h
  interval_cases x <;> interval_cases y <;> interval_cases u <;> interval_cases v <;>
    first
    | omega
    | (refine ⟨0, 0, 0, 0, ?_⟩; decide)
    | (refine ⟨0, 0, 0, 1, ?_⟩; decide)
    | (refine ⟨0, 0, 1, 0, ?_⟩; decide)
    | (refine ⟨0, 0, 1, 1, ?_⟩; decide)
    | (refine ⟨0, 1, 0, 0, ?_⟩; decide)
    | (refine ⟨0, 1, 0, 1, ?_⟩; decide)
    | (refine ⟨0, 1, 1, 0, ?_⟩; decide)
    | (refine ⟨0, 1, 1, 1, ?_⟩; decide)
    | (refine ⟨1, 0, 0, 0, ?_⟩; decide)

