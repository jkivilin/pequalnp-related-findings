import Mathlib

/-- Task og-96cb369908f7: the statement is copied from the task. -/
theorem X :
∀ (n m : ℕ) (A : (Fin n → Fin 2) → Fin m → ZMod 2), let e := fun a j : (Fin n → Fin 2) ↦ if j = a then (1 : ZMod 2) else 0; ∀ (a c : (Fin n → Fin 2)) (u v : ZMod 2) (i : Fin m), (∑ j, (u * e a j + v * e c j) * A j i) = u * A a i + v * A c i
 := by
  intro n m A e a c u v i
  simp only [e, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

