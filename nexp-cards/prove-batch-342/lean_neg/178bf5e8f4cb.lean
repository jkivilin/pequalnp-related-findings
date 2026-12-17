import Mathlib

/-- Task og-178bf5e8f4cb is FALSE as stated: this proves the negation of the copied statement. -/
theorem not_og_178bf5e8f4cb : ¬ (
∀ n w k : ℕ, k ≤ n → 3*w ≤ 2*n → 27*n + 1 ≤ 20*(2*w+(n-k)) → 60*k+n+1 ≤ 60*w
) := by
  intro h
  have := h 3 2 2 (by norm_num) (by norm_num) (by norm_num)
  omega

#print axioms not_og_178bf5e8f4cb
