import SP301.IO

/-!
# Hub task 224a65da24ba, part 5: field operations as circuits in power-basis coordinates

`co : K ≃+ (Fin (m+1) → ZMod 2)` with `co.symm X = ∑ X_i θ^i`. Multiplication costs `Mc m` gates, an additive map
`Lc m`, and inversion `2 log2(m) (Lc + Mc) + Lc` by the binary chain for `x^(2^t - 1)`.
-/

namespace SP301

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

/-- The cost of an additive map. -/
def Lc (m : ℕ) : ℕ := (m + 1) * (m + 1 + 1)

/-- The cost of a multiplication. -/
def Mc (m : ℕ) : ℕ := (m + 1) * (m + 1) + ((m + 1) * (m + 1) + 2 * (m + 1)) + (m + 1) * (2 * (m + 1) + 1)

/-- The embedding of `ZMod 2`. -/
def em (K : Type) [Field K] [CharP K 2] : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K

theorem em_ite (t : ZMod 2) (a : K) : (if t = 1 then a else 0) = em K t * a := by
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases h01 t with h | h
  · rw [h, if_neg (by decide), map_zero, zero_mul]
  · rw [h, if_pos rfl, map_one, one_mul]

section coords

variable (θ : K) (co : K ≃+ (Fin (m + 1) → ZMod 2))
  (hco : ∀ X : Fin (m + 1) → ZMod 2, co.symm X = ∑ i, (if X i = 1 then θ ^ (i : ℕ) else 0))

include hco in
theorem co_symm (X : Fin (m + 1) → ZMod 2) : co.symm X = ∑ i, em K (X i) * θ ^ (i : ℕ) := by
  rw [hco]
  exact Finset.sum_congr rfl fun i _ => em_ite _ _

/-- The value of a coefficient vector of length `2 (m+1)`, in coordinates. -/
def Tm : (Fin (2 * (m + 1)) → ZMod 2) →+ (Fin (m + 1) → ZMod 2) :=
  co.toAddMonoidHom.comp
    { toFun := fun c => ∑ t, em K (c t) * θ ^ (t : ℕ)
      map_zero' := by simp
      map_add' := by
        intro c c'
        simp only [Pi.add_apply, map_add, add_mul]
        rw [Finset.sum_add_distrib] }

/-- The degree of a product term. -/
def gdeg (p : Fin (m + 1) × Fin (m + 1)) : Fin (2 * (m + 1)) := ⟨(p.1 : ℕ) + p.2, by omega⟩

include hco in
/-- **Multiplication.** -/
theorem mul_block : Cz (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1)) (Mc m)
    (fun Z => co (co.symm (fun i => Z (Sum.inl i)) * co.symm (fun i => Z (Sum.inr i)))) := by
  have h1 := Cz.prods (α := Fin (m + 1)) (β := Fin (m + 1))
  have h2 := Cz.rows (α := Fin (m + 1) × Fin (m + 1)) (β := Fin (2 * (m + 1)))
    (fun t => Finset.univ.filter fun p => gdeg p = t)
  have h3 := Cz.linear (Tm θ co)
  have hcost : Fintype.card (Fin (m + 1)) * Fintype.card (Fin (m + 1)) +
      ∑ t : Fin (2 * (m + 1)), ((Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) => gdeg p = t).card + 1) +
      Fintype.card (Fin (m + 1)) * (Fintype.card (Fin (2 * (m + 1))) + 1) ≤ Mc m := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := gdeg (m := m)) (s := Finset.univ) (t := Finset.univ)
      (fun p _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hfib
    rw [Finset.sum_add_distrib, ← hfib]
    simp [Mc]
  refine (((h1.comp h2).comp h3).mono hcost).congr (fun Z i => ?_)
  show co (∑ t, em K (∑ p ∈ Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) => gdeg p = t,
      Z (Sum.inl p.1) * Z (Sum.inr p.2)) * θ ^ (t : ℕ)) i = _
  congr 2
  rw [co_symm θ co hco, co_symm θ co hco, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  have hR : ∑ x : Fin (m + 1) × Fin (m + 1), em K (Z (Sum.inl x.1)) * θ ^ (x.1 : ℕ) *
      (em K (Z (Sum.inr x.2)) * θ ^ (x.2 : ℕ)) =
      ∑ p : Fin (m + 1) × Fin (m + 1), em K (Z (Sum.inl p.1) * Z (Sum.inr p.2)) * θ ^ ((p.1 : ℕ) + p.2) :=
    Finset.sum_congr rfl fun p _ => by rw [map_mul, pow_add]; ring
  have hfw := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1)))) (g := gdeg (m := m))
    (f := fun p => em K (Z (Sum.inl p.1) * Z (Sum.inr p.2)) * θ ^ ((p.1 : ℕ) + p.2))
  rw [hR, ← hfw]
  refine congrArg (fun y => co y i) (Finset.sum_congr rfl ?_)
  intro t _
  rw [map_sum (em K) (fun p : Fin (m + 1) × Fin (m + 1) => Z (Sum.inl p.1) * Z (Sum.inr p.2)) _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have : gdeg p = t := (Finset.mem_filter.mp hp).2
  rw [← this]
  rfl

/-- **Additive maps of the field.** -/
theorem add_block (T : K →+ K) : Cz (Fin (m + 1)) (Fin (m + 1)) (Lc m) (fun X => co (T (co.symm X))) := by
  have h := Cz.linear (co.toAddMonoidHom.comp (T.comp co.symm.toAddMonoidHom))
  simp only [Fintype.card_fin] at h
  exact h

/-- The Frobenius power as an additive map. -/
def frobAdd (K : Type) [Field K] [CharP K 2] (j : ℕ) : K →+ K where
  toFun x := x ^ (2 : ℕ) ^ j
  map_zero' := zero_pow (pow_ne_zero j two_ne_zero)
  map_add' x y := add_pow_char_pow x y 2 j

/-- A block acting on the second half of a pair. -/
theorem onR {N : ℕ} {F : (Fin (m + 1) → ZMod 2) → (Fin (m + 1) → ZMod 2)} (h : Cz (Fin (m + 1)) (Fin (m + 1)) N F) :
    Cz (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1)) N (fun Z => F (fun i => Z (Sum.inr i))) := by
  have := (Cz.proj (α := Fin (m + 1) ⊕ Fin (m + 1)) (fun i : Fin (m + 1) => Sum.inr i)).comp h
  rwa [zero_add] at this

include hco in
/-- One step of the chain: `(x, y) ↦ (x, y^(2^j) y)`. -/
theorem stepE (j : ℕ) : Cz (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) (Lc m + Mc m)
    (fun Z => Sum.elim (fun i => Z (Sum.inl i))
      (co ((co.symm fun i => Z (Sum.inr i)) ^ (2 : ℕ) ^ j * co.symm fun i => Z (Sum.inr i)))) := by
  have h1 := Cz.pair (onR (add_block co (frobAdd K j)))
    (Cz.proj (α := Fin (m + 1) ⊕ Fin (m + 1)) (fun i : Fin (m + 1) => Sum.inr i))
  have h2 := h1.comp (mul_block θ co hco)
  have h3 := Cz.pair (Cz.proj (α := Fin (m + 1) ⊕ Fin (m + 1)) (fun i : Fin (m + 1) => Sum.inl i)) h2
  refine (h3.mono (by omega)).congr (fun Z i => ?_)
  rcases i with i | i
  · rfl
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [AddEquiv.symm_apply_apply]
    rfl

include hco in
/-- The other step: `(x, y) ↦ (x, y^2 x)`. -/
theorem stepO : Cz (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) (Lc m + Mc m)
    (fun Z => Sum.elim (fun i => Z (Sum.inl i))
      (co ((co.symm fun i => Z (Sum.inr i)) ^ 2 * co.symm fun i => Z (Sum.inl i)))) := by
  have h1 := Cz.pair (onR (add_block co (frobAdd K 1)))
    (Cz.proj (α := Fin (m + 1) ⊕ Fin (m + 1)) (fun i : Fin (m + 1) => Sum.inl i))
  have h2 := h1.comp (mul_block θ co hco)
  have h3 := Cz.pair (Cz.proj (α := Fin (m + 1) ⊕ Fin (m + 1)) (fun i : Fin (m + 1) => Sum.inl i)) h2
  refine (h3.mono (by omega)).congr (fun Z i => ?_)
  rcases i with i | i
  · rfl
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [AddEquiv.symm_apply_apply]
    simp [frobAdd]

include hco in
/-- **The chain**: `x ↦ (x, x^(2^t - 1))` in `2 log2 t` steps. -/
theorem chain : ∀ t : ℕ, 1 ≤ t → Cz (Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) (2 * Nat.log 2 t * (Lc m + Mc m))
    (fun X => Sum.elim X (co (co.symm X ^ (2 ^ t - 1)))) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases h1 : t = 1
    · subst h1
      have h := Cz.proj (α := Fin (m + 1)) (β := Fin (m + 1) ⊕ Fin (m + 1)) (Sum.elim id id)
      refine (h.mono (by simp)).congr (fun X i => ?_)
      rcases i with i | i
      · rfl
      · simp
    · have ha : 1 ≤ t / 2 := by omega
      have hlog : Nat.log 2 t = Nat.log 2 (t / 2) + 1 := Nat.log_of_one_lt_of_le (by norm_num) (by omega)
      have hprev := ih (t / 2) (by omega) ha
      have hE := hprev.comp (stepE θ co hco (t / 2))
      have hpow : ∀ a : ℕ, (2 ^ a - 1) * 2 ^ a + (2 ^ a - 1) = 2 ^ (2 * a) - 1 := by
        intro a
        obtain ⟨u, hu⟩ : ∃ u, 2 ^ a = u + 1 := ⟨2 ^ a - 1, by have := Nat.one_le_two_pow (n := a); omega⟩
        have : 2 ^ (2 * a) = (u + 1) * (u + 1) := by rw [two_mul, pow_add, hu]
        rw [this, hu]
        simp only [Nat.add_sub_cancel]
        ring_nf
        omega
      rcases Nat.even_or_odd' t with ⟨a, hta | hta⟩
      · -- t = 2a
        have hdiv : t / 2 = a := by omega
        rw [hdiv] at hE hlog
        refine (hE.mono (by rw [hlog]; ring_nf; omega)).congr (fun X i => ?_)
        rcases i with i | i
        · rfl
        · simp only [Sum.elim_inr, Sum.elim_inl]
          rw [AddEquiv.symm_apply_apply, ← pow_mul, ← pow_add, hpow a, hta]
      · -- t = 2a + 1
        have hdiv : t / 2 = a := by omega
        rw [hdiv] at hE hlog
        have hO := hE.comp (stepO θ co hco)
        refine (hO.mono (by rw [hlog]; ring_nf; omega)).congr (fun X i => ?_)
        rcases i with i | i
        · rfl
        · simp only [Sum.elim_inr, Sum.elim_inl]
          rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, ← pow_mul, ← pow_add, hpow a, ← pow_mul,
            ← pow_succ, hta]
          have h2 : 2 ^ (2 * a + 1) = 2 * 2 ^ (2 * a) := by rw [pow_succ]; ring
          have h3 : 1 ≤ 2 ^ (2 * a) := Nat.one_le_two_pow
          have h4 : (2 ^ (2 * a) - 1) * 2 + 1 = 2 ^ (2 * a + 1) - 1 := by omega
          rw [h4]

end coords

end SP301

#print axioms SP301.mul_block
#print axioms SP301.chain
