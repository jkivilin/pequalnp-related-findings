import Mathlib

/-- Task og-f055254cbd20: the statement is copied from the task. -/
theorem X :
∀ (k : ℕ), let W := Fin (k+1) → Fin 2; let V := W × W × W; (Finset.univ.filter (fun x : V ↦ x ≠ 0)).card = 2^(3*(k+1))-1
 := by
  intro k W V
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp only [W, V, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ]
  congr 1
  ring

