import Mathlib

/-- Task og-a65b528f6977: the statement is copied from the task. -/
theorem X :
∀ a m : ℕ, ∀ f : Fin a → Fin m, ∀ y w : Fin m, ∀ e : Fin a ≃ Fin a, (∀ i, f i = y ↔ f (e i) = w) → (Finset.univ.filter (fun i ↦ f i = y)).card = (Finset.univ.filter (fun i ↦ f i = w)).card
 := by
  intro a m f y w e h
  exact Finset.card_equiv e (by intro i; simp [h i])

