import Mathlib

/-- Task og-df5529d3db94: the statement is copied from the task. -/
theorem X :
∀ n : ℕ, let B := ZMod 2; let V := Fin n → B; let dot := fun x y : V => ∑ i, x i * y i; let K := fun (s : Finset V) => Finset.univ.filter fun f : V => ∀ x ∈ s, dot f x = 0; ∀ s t u : Finset V, K (s ∪ t ∪ u) = K s ∩ K t ∩ K u
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

