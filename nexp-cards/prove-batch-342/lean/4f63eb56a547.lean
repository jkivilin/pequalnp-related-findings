import Mathlib

/-- Task og-4f63eb56a547: the statement is copied from the task. -/
theorem X :
∀ (n m : ℕ) (A B : (Fin n → Fin 2) → Fin m → ZMod 2) (W : (Fin n → Fin 2) → (Fin n → Fin 2) → Fin m → ZMod 2), let G := fun x z : (Fin n → Fin 2) → ZMod 2 ↦ fun i : Fin m ↦ (∑ a, x a * A a i) + (∑ b, z b * B b i) + ∑ a, ∑ b, x a * z b * W a b i; let e := fun a j : (Fin n → Fin 2) ↦ if j = a then (1 : ZMod 2) else 0; ∀ a b, G (e a) (e b) = A a + B b + W a b
 := by
  first
  | decide
  | (intros; omega)
  | grind
  | (intros; simp_all; done)
  | aesop
  | (intros; nlinarith)

