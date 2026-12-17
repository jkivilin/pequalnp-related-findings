import Mathlib

/-- Task og-c095d314c9c5 is FALSE as stated: this proves the negation of the copied statement. -/
theorem not_og_c095d314c9c5 : ¬ (
∀ n a b i j : ℕ, 3*(a+b) ≤ 2*n → 2 ≤ i → i ≤ a → i ≤ b → n ≤ j+a+b → j+a ≤ n → j+b ≤ n → i+j = n ↔ a = b ∧ i = a ∧ j+a = n
) := by
  intro h
  have := (h 0 1 0 0 0).mp (by intro h1; omega)
  omega

#print axioms not_og_c095d314c9c5
