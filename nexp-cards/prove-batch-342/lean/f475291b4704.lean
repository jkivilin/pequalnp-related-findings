import Mathlib

/-- Task og-f475291b4704: the statement is copied from the task. -/
theorem X :
∀ a m r : ℕ, ∀ f : Fin a → Fin m, ∀ z : Fin m, (∀ i, f i ≠ z) → (∀ y, y ≠ z → (Finset.univ.filter (fun i ↦ f i = y)).card = r) → a = (m-1)*r
 := by
  intro a m r f z hne hr
  have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin a)))
    (t := Finset.univ.erase z) (f := f) (by intro i _; simp [hne i])
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [h1, Finset.sum_congr rfl (fun y hy => hr y (Finset.ne_of_mem_erase hy))]
  simp [Finset.card_erase_of_mem]

