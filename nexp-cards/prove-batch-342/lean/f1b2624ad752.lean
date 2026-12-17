import Mathlib

/-- Task og-f1b2624ad752: the statement is copied from the task. -/
theorem X :
∀ n : ℕ, let B := ZMod 2; let V := Fin n → B; let dot := fun x y : V => ∑ i, x i * y i; let K := fun (s : Finset V) => Finset.univ.filter fun f : V => ∀ x ∈ s, dot f x = 0; ∀ s t : Finset V, ∀ f ∈ K (s ∪ t), ∀ x ∈ s, ∀ y ∈ t, dot f (x+y) = 0
 := by
  intro n B V dot K s t f hf x hx y hy
  have h := (Finset.mem_filter.mp hf).2
  have h1 : ∑ i, f i * x i = 0 := h x (Finset.mem_union_left _ hx)
  have h2 : ∑ i, f i * y i = 0 := h y (Finset.mem_union_right _ hy)
  have e : ∑ i, f i * (x + y) i = ∑ i, f i * x i + ∑ i, f i * y i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, mul_add])
  show ∑ i, f i * (x + y) i = 0
  rw [e, h1, h2, add_zero]

