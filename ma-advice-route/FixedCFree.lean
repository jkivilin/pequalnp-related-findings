import Mathlib

/-- S2 ("every fixed c is free"): for any family of orientations, some c-bit window pattern
at positions n … n+c−1 recurs at infinitely many lengths n. -/
theorem fixed_c_free (c : ℕ) (o : ℕ → ℕ → Bool) :
    ∃ σ : Fin c → Bool, ∀ M : ℕ, ∃ n, M ≤ n ∧ ∀ i : Fin c, o n (n + i) = σ i := by
  by_contra h
  push Not at h
  choose M hM using h
  set N := Finset.univ.sup M
  obtain ⟨i, hi⟩ := hM (fun i => o N (N + i)) N (Finset.le_sup (Finset.mem_univ _))
  exact hi rfl

#print axioms fixed_c_free
