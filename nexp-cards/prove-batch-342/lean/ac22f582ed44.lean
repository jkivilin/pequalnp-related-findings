import Mathlib

/-- Task og-ac22f582ed44: the statement is copied from the task. -/
theorem X :
∀ a m r : ℕ, ∀ f : Fin a → Fin m, ∀ B : Finset (Fin m), (∀ y ∈ B, (Finset.univ.filter (fun i ↦ f i = y)).card = r) → (Finset.univ.filter (fun i ↦ f i ∈ B)).card ≤ B.card*r
 := by
  intro a m r f B h
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := B) (by intro x hx; simpa using hx)]
  calc ∑ b ∈ B, ((Finset.univ.filter (fun i ↦ f i ∈ B)).filter (fun i => f i = b)).card
      ≤ ∑ _b ∈ B, r := Finset.sum_le_sum (fun b hb => by
        rw [← h b hb]
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2)
    _ = B.card * r := by simp

