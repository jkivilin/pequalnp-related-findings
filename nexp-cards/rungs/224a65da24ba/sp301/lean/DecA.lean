import SP301.FieldC
import SP300.Vote

/-!
# Hub task 224a65da24ba, part 6: further blocks (inverse, trace forms, zero test, the vote decision)
-/

namespace SP301

open SP282

variable {α β : Type}

/-- A vector over `ZMod 2` is the sum of the unit vectors at its ones. -/
theorem pi_decomp [Fintype α] [DecidableEq α] (x : α → ZMod 2) :
    x = ∑ i, (if x i = 1 then (Pi.single i 1 : α → ZMod 2) else 0) := by
  funext a
  rw [Finset.sum_apply]
  have : ∀ i, (if x i = 1 then (Pi.single i 1 : α → ZMod 2) else 0) a = if i = a then x a else 0 := by
    intro i
    by_cases hia : i = a
    · subst hia
      have := zmod2_ite (x i)
      by_cases h1 : x i = 1 <;> simp [h1] at this ⊢
      exact this
    · by_cases h1 : x i = 1 <;> simp [h1, hia, Pi.single_apply, Ne.symm hia]
  simp_rw [this]
  simp

/-- **A linear functional.** -/
theorem Cz.linear1 [Fintype α] [DecidableEq α] [Nonempty α] (f : (α → ZMod 2) →+ ZMod 2) :
    Cz α Unit (Fintype.card α + 1) (fun x _ => f x) := by
  have h := Cz.linear (AddMonoidHom.pi (fun _ : Unit => f))
  simp only [Fintype.card_unit, one_mul] at h
  exact h

/-- **A biadditive form on two blocks.** -/
theorem Cz.biadd [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (B : (α → ZMod 2) →+ (β → ZMod 2) →+ ZMod 2) :
    Cz (α ⊕ β) Unit (2 * (Fintype.card α * Fintype.card β) + 1)
      (fun x _ => B (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j))) := by
  refine (Cz.bilin (fun i j => B (Pi.single i 1) (Pi.single j 1))).congr (fun x _ => ?_)
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have hu := pi_decomp (fun i => x (Sum.inl i))
  have hy := pi_decomp (fun j => x (Sum.inr j))
  symm
  have e1 : B (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j)) =
      ∑ i, B (if x (Sum.inl i) = 1 then (Pi.single i 1 : α → ZMod 2) else 0) (fun j => x (Sum.inr j)) := by
    have h := congrArg (B.flip (fun j => x (Sum.inr j))) hu
    rw [map_sum] at h
    exact h
  rw [e1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e2 : B (if x (Sum.inl i) = 1 then (Pi.single i 1 : α → ZMod 2) else 0) (fun j => x (Sum.inr j)) =
      ∑ j, B (if x (Sum.inl i) = 1 then (Pi.single i 1 : α → ZMod 2) else 0)
        (if x (Sum.inr j) = 1 then (Pi.single j 1 : β → ZMod 2) else 0) := by
    have h := congrArg (B (if x (Sum.inl i) = 1 then (Pi.single i 1 : α → ZMod 2) else 0)) hy
    rw [map_sum] at h
    exact h
  rw [e2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h01 (x (Sum.inl i)) with hi | hi <;> rcases h01 (x (Sum.inr j)) with hj | hj <;> simp [hi, hj]

/-- **The product of `1 + x_i`**, which is 1 exactly when all inputs vanish. -/
theorem Cz.prod1 [Nonempty α] [DecidableEq α] (S : Finset α) :
    Cz α Unit (S.card + 1) (fun x _ => ∏ i ∈ S, (1 + x i)) := by
  induction S using Finset.induction_on with
  | empty => simpa using Cz.const (α := α) 1
  | insert a S ha ih =>
    have h1 := Cz.pair ih (Cz.proj (α := α) (β := Unit) (fun _ => a))
    have h2 := h1.comp (Cz.op2 (fun u v => u * (1 + v)) (Sum.inl ()) (Sum.inr ()))
    rw [Finset.card_insert_of_notMem ha]
    refine (h2.mono (by omega)).congr (fun x _ => ?_)
    rw [Finset.prod_insert ha]
    simp [mul_comm]

theorem prod1_eq_one [Fintype α] (x : α → ZMod 2) : ∏ i, (1 + x i) = 1 ↔ ∀ i, x i = 0 := by
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  constructor
  · intro h i
    by_contra hi
    have h1 : x i = 1 := (h01 (x i)).resolve_left hi
    have : ∏ i, (1 + x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h1]; decide)
    rw [this] at h
    exact absurd h (by decide)
  · intro h
    exact Finset.prod_eq_one fun i _ => by rw [h i, add_zero]

/-! ### The vote decision on five bits: `α, β, t1, t2, z` -/

/-- One layer of five gates. -/
def lay5 (ops : Fin 5 → (ZMod 2 → ZMod 2 → ZMod 2) × Fin 5 × Fin 5) (x : Fin 5 → ZMod 2) : Fin 5 → ZMod 2 :=
  fun j => (ops j).1 (x (ops j).2.1) (x (ops j).2.2)

theorem Cz.layer (ops : Fin 5 → (ZMod 2 → ZMod 2 → ZMod 2) × Fin 5 × Fin 5) : Cz (Fin 5) (Fin 5) 5 (lay5 ops) := by
  have h := Cz.pi (α := Fin 5) (β := Fin 5) (fun _ => 1) (lay5 ops)
    (fun j => Cz.op2 (ops j).1 (ops j).2.1 (ops j).2.2)
  simpa using h

def ops1 : Fin 5 → (ZMod 2 → ZMod 2 → ZMod 2) × Fin 5 × Fin 5 :=
  ![(fun u v => (1 + u) * (1 + v), 2, 0), (fun u v => (1 + u) * (1 + v), 3, 1), (fun u _ => u, 2, 2),
    (fun u _ => u, 3, 3), (fun u _ => u, 4, 4)]
def ops2 : Fin 5 → (ZMod 2 → ZMod 2 → ZMod 2) × Fin 5 × Fin 5 :=
  ![(fun u v => u * v, 0, 1), (fun u v => u * v, 0, 3), (fun u v => u * v, 1, 2), (fun u _ => u, 4, 4),
    (fun u _ => u, 4, 4)]
def ops3 : Fin 5 → (ZMod 2 → ZMod 2 → ZMod 2) × Fin 5 × Fin 5 :=
  ![(fun u v => u + v + u * v, 0, 1), (fun u _ => u, 2, 2), (fun u _ => u, 3, 3), (fun u _ => u, 3, 3),
    (fun u _ => u, 3, 3)]
def ops4 : Fin 5 → (ZMod 2 → ZMod 2 → ZMod 2) × Fin 5 × Fin 5 :=
  ![(fun u v => u + v + u * v, 0, 1), (fun u _ => u, 2, 2), (fun u _ => u, 2, 2), (fun u _ => u, 2, 2),
    (fun u _ => u, 2, 2)]
def ops5 : Fin 5 → (ZMod 2 → ZMod 2 → ZMod 2) × Fin 5 × Fin 5 :=
  ![(fun u v => u * (1 + v), 0, 1), (fun u _ => u, 1, 1), (fun u _ => u, 1, 1), (fun u _ => u, 1, 1),
    (fun u _ => u, 1, 1)]

/-- The decision bit. -/
def dec5 (x : Fin 5 → ZMod 2) : ZMod 2 := lay5 ops5 (lay5 ops4 (lay5 ops3 (lay5 ops2 (lay5 ops1 x)))) 0

theorem dec5_circuit : Cz (Fin 5) Unit 25 (fun x _ => dec5 x) := by
  have h := ((((Cz.layer ops1).comp (Cz.layer ops2)).comp (Cz.layer ops3)).comp (Cz.layer ops4)).comp
    (Cz.layer ops5)
  exact h.reindex (fun _ : Unit => (0 : Fin 5))

theorem dec5_spec (a b t1 t2 z : ZMod 2) :
    dec5 ![a, b, t1, t2, z] = 1 ↔ z = 0 ∧ ((t1 = 0 ∧ t2 = 0 ∧ a = 0 ∧ b = 0) ∨ (t1 = 0 ∧ t2 = 1 ∧ a = 0) ∨
      (t1 = 1 ∧ t2 = 0 ∧ b = 0)) := by
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> rcases h01 t1 with rfl | rfl <;>
    rcases h01 t2 with rfl | rfl <;> rcases h01 z with rfl | rfl <;> decide

/-! ### The trace bit -/

section trace

variable {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- The trace as an element of `ZMod 2`. -/
def tauF (k : ℕ) (z : K) : ZMod 2 := if trK k z = 0 then 0 else 1

theorem tauF_eq_zero (k : ℕ) (z : K) : tauF k z = 0 ↔ trK k z = 0 := by
  unfold tauF; split_ifs with h <;> simp [h]

theorem tauF_eq_one {k : ℕ} (hK : Fintype.card K = 2 ^ k) (z : K) : tauF k z = 1 ↔ trK k z = 1 := by
  unfold tauF
  rcases trK_01 hK z with h | h <;> simp [h]

theorem tauF_add {k : ℕ} (hK : Fintype.card K = 2 ^ k) (z w : K) : tauF k (z + w) = tauF k z + tauF k w := by
  have h11 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  unfold tauF
  rw [trK_add]
  rcases trK_01 hK z with h | h <;> rcases trK_01 hK w with h' | h' <;> simp [h, h', h11] <;> decide

/-- The trace bit as an additive map. -/
def tauAdd {k : ℕ} (hK : Fintype.card K = 2 ^ k) : K →+ ZMod 2 where
  toFun := tauF k
  map_zero' := by simp [tauF, trK_zero]
  map_add' := tauF_add hK

end trace

/-! ### Inversion -/

section inverse

variable {K : Type} [Field K] [CharP K 2] [Fintype K] {m : ℕ}

theorem inv_eq_pow (hm : 1 ≤ m) (hK : Fintype.card K = 2 ^ (m + 1)) (x : K) :
    x⁻¹ = (x ^ (2 ^ m - 1)) ^ (2 : ℕ) ^ 1 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rw [← pow_mul, pow_one]
  by_cases hx : x = 0
  · rw [hx, inv_zero, zero_pow (by omega)]
  · have h3 := FiniteField.pow_card_sub_one_eq_one x hx
    rw [hK] at h3
    have e : 2 ^ (m + 1) - 1 = (2 ^ m - 1) * 2 + 1 := by rw [pow_succ]; omega
    rw [e, pow_succ] at h3
    exact (eq_inv_of_mul_eq_one_left h3).symm

variable (θ : K) (co : K ≃+ (Fin (m + 1) → ZMod 2))
  (hco : ∀ X : Fin (m + 1) → ZMod 2, co.symm X = ∑ i, (if X i = 1 then θ ^ (i : ℕ) else 0))

include hco in
/-- **Inversion.** -/
theorem inv_block (hm : 1 ≤ m) (hK : Fintype.card K = 2 ^ (m + 1)) :
    Cz (Fin (m + 1)) (Fin (m + 1)) (2 * Nat.log 2 m * (Lc m + Mc m) + Lc m)
      (fun X => co ((co.symm X)⁻¹)) := by
  have h1 := (chain θ co hco m hm).comp (onR (add_block co (frobAdd K 1)))
  refine h1.congr (fun X i => ?_)
  simp only [Sum.elim_inr]
  rw [AddEquiv.symm_apply_apply, inv_eq_pow hm hK]
  rfl

end inverse

end SP301

#print axioms SP301.Cz.biadd
#print axioms SP301.dec5_spec
#print axioms SP301.inv_block
