import SP301.DecA
import SP301.Reduce

/-!
# Hub task 224a65da24ba, part 7: the circuit of the vote test for one shift
-/

namespace SP301

open SP282 SP300

variable {α α' β : Type}

/-- A block may read any of the wires. -/
theorem Cz.on {N : ℕ} {F : (α' → ZMod 2) → (β → ZMod 2)} (h : Cz α' β N F) (σ : α' → α) :
    Cz α β N (fun x => F (fun i => x (σ i))) := by
  have := (Cz.proj (α := α) σ).comp h
  rwa [zero_add] at this

theorem rep_add {m : ℕ} (i : Fin (m + 1)) (u u' : Fin m → ZMod 2) : rep i (u + u') = rep i u + rep i u' := by
  unfold rep
  rw [← Fin.insertNth_add, add_zero]

section

variable {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K] {m : ℕ}
  (φ : K ≃+ (Fin (m + 1) → ZMod 2)) (θ : K) (co : K ≃+ (Fin (m + 1) → ZMod 2))
  (hK : Fintype.card K = 2 ^ (m + 1)) (lam s : K) (i0 i1 : Fin (m + 1))

local notation "A" => Fin (m + 1)
local notation "M" => Fin m

/-- Coordinates of `x` from the reduced input. -/
def inT : (M → ZMod 2) →+ (A → ZMod 2) :=
  AddMonoidHom.mk' (fun u => co (φ.symm (rep i0 u))) (by intro u u'; rw [rep_add, map_add, map_add])

/-- `x ↦ x^2 + x`. -/
def pT (K : Type) [Field K] [CharP K 2] : K →+ K := frobAdd K 1 + AddMonoidHom.id K

/-- `Y ↦ tr(c · Y)`. -/
def trT (c : K) : (A → ZMod 2) →+ ZMod 2 :=
  AddMonoidHom.mk' (fun Y => tauF (m + 1) (c * co.symm Y)) (by intro Y Y'; rw [map_add, mul_add, tauF_add hK])

/-- `(u, Y) ↦ tr(v(u) · Y)`. -/
def trB : (M → ZMod 2) →+ (A → ZMod 2) →+ ZMod 2 :=
  AddMonoidHom.mk' (fun u => trT co hK (φ.symm (rep i1 u))) (by
    intro u u'
    refine AddMonoidHom.ext fun Y => ?_
    show tauF (m + 1) (φ.symm (rep i1 (u + u')) * co.symm Y) = tauF (m + 1) (φ.symm (rep i1 u) * co.symm Y) +
      tauF (m + 1) (φ.symm (rep i1 u') * co.symm Y)
    rw [rep_add, map_add, add_mul, tauF_add hK])

def FA (y : M ⊕ M → ZMod 2) : A ⊕ M → ZMod 2 :=
  Sum.elim (inT φ co i0 (fun j => y (Sum.inl j))) (fun j => y (Sum.inr j))

def FB (t : A ⊕ M → ZMod 2) : (A ⊕ A) ⊕ M → ZMod 2 :=
  Sum.elim (Sum.elim (fun i => t (Sum.inl i)) (co (pT K (co.symm fun i => t (Sum.inl i))))) (fun j => t (Sum.inr j))

def FC (t : (A ⊕ A) ⊕ M → ZMod 2) : (A ⊕ A) ⊕ (Unit ⊕ M) → ZMod 2 :=
  Sum.elim (Sum.elim (fun i => t (Sum.inl (Sum.inl i))) (co ((co.symm fun i => t (Sum.inl (Sum.inr i)))⁻¹)))
    (Sum.elim (fun _ => ∏ i, (1 + t (Sum.inl (Sum.inr i)))) (fun j => t (Sum.inr j)))

def FD1 (t : (A ⊕ A) ⊕ (Unit ⊕ M) → ZMod 2) : (A ⊕ A) ⊕ (Unit ⊕ M) → ZMod 2 :=
  Sum.elim (Sum.elim (fun i => t (Sum.inl (Sum.inr i)))
    (co (co.symm (fun i => t (Sum.inl (Sum.inl i))) * co.symm (fun i => t (Sum.inl (Sum.inr i))))))
    (fun j => t (Sum.inr j))

def FD2 (t : (A ⊕ A) ⊕ (Unit ⊕ M) → ZMod 2) : (A ⊕ A) ⊕ (Unit ⊕ M) → ZMod 2 :=
  Sum.elim (Sum.elim (fun i => t (Sum.inl (Sum.inl i)) + t (Sum.inl (Sum.inr i))) (fun i => t (Sum.inl (Sum.inr i))))
    (fun j => t (Sum.inr j))

def FE (t : (A ⊕ A) ⊕ (Unit ⊕ M) → ZMod 2) : Fin 5 → ZMod 2 :=
  ![trB φ co hK i1 (fun j => t (Sum.inr (Sum.inr j))) (fun i => t (Sum.inl (Sum.inl i))) +
      trT co hK s (fun i => t (Sum.inl (Sum.inl i))),
    trB φ co hK i1 (fun j => t (Sum.inr (Sum.inr j))) (fun i => t (Sum.inl (Sum.inr i))) +
      trT co hK s (fun i => t (Sum.inl (Sum.inr i))),
    trT co hK lam (fun i => t (Sum.inl (Sum.inl i))),
    trT co hK lam (fun i => t (Sum.inl (Sum.inr i))),
    t (Sum.inr (Sum.inl ()))]

variable [NeZero m]

theorem cA : Cz (M ⊕ M) (A ⊕ M) ((m + 1) * (m + 1)) (FA φ co i0) := by
  have h1 := (Cz.linear (inT φ co i0)).on (α := M ⊕ M) Sum.inl
  have h2 := Cz.pair h1 (Cz.proj (α := M ⊕ M) (fun j : M => Sum.inr j))
  simp only [Fintype.card_fin, add_zero] at h2
  exact h2

theorem cB : Cz (A ⊕ M) ((A ⊕ A) ⊕ M) (Lc m) (FB co) := by
  have h := Cz.pair (Cz.pair (Cz.proj (α := A ⊕ M) (fun i : A => Sum.inl i))
    ((add_block co (pT K)).on (α := A ⊕ M) Sum.inl)) (Cz.proj (α := A ⊕ M) (fun j : M => Sum.inr j))
  exact h.mono (by omega)

variable (hco : ∀ X : Fin (m + 1) → ZMod 2, co.symm X = ∑ i, (if X i = 1 then θ ^ (i : ℕ) else 0))

include hco hK in
theorem cC : Cz ((A ⊕ A) ⊕ M) ((A ⊕ A) ⊕ (Unit ⊕ M))
    (2 * Nat.log 2 m * (Lc m + Mc m) + Lc m + (m + 1 + 1)) (FC co) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hp := (Cz.prod1 (α := A) Finset.univ).on (α := (A ⊕ A) ⊕ M) (fun i => Sum.inl (Sum.inr i))
  rw [Finset.card_univ, Fintype.card_fin] at hp
  have h := Cz.pair (Cz.pair (Cz.proj (α := (A ⊕ A) ⊕ M) (fun i : A => Sum.inl (Sum.inl i)))
    ((inv_block θ co hco hm hK).on (α := (A ⊕ A) ⊕ M) (fun i => Sum.inl (Sum.inr i))))
    (Cz.pair hp (Cz.proj (α := (A ⊕ A) ⊕ M) (fun j : M => Sum.inr j)))
  exact h.mono (by omega)

include hco in
theorem cD1 : Cz ((A ⊕ A) ⊕ (Unit ⊕ M)) ((A ⊕ A) ⊕ (Unit ⊕ M)) (Mc m) (FD1 co) := by
  have h := Cz.pair (Cz.pair (Cz.proj (α := (A ⊕ A) ⊕ (Unit ⊕ M)) (fun i : A => Sum.inl (Sum.inr i)))
    ((mul_block θ co hco).on (α := (A ⊕ A) ⊕ (Unit ⊕ M)) Sum.inl))
    (Cz.proj (α := (A ⊕ A) ⊕ (Unit ⊕ M)) (fun j : Unit ⊕ M => Sum.inr j))
  exact h.mono (by omega)

theorem cD2 : Cz ((A ⊕ A) ⊕ (Unit ⊕ M)) ((A ⊕ A) ⊕ (Unit ⊕ M)) (m + 1) (FD2 (m := m)) := by
  have hx := Cz.pi (α := (A ⊕ A) ⊕ (Unit ⊕ M)) (β := A) (fun _ => 1)
    (fun t i => t (Sum.inl (Sum.inl i)) + t (Sum.inl (Sum.inr i)))
    (fun i => Cz.op2 (fun u v => u + v) (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr i)))
  have h := Cz.pair (Cz.pair hx (Cz.proj (α := (A ⊕ A) ⊕ (Unit ⊕ M)) (fun i : A => Sum.inl (Sum.inr i))))
    (Cz.proj (α := (A ⊕ A) ⊕ (Unit ⊕ M)) (fun j : Unit ⊕ M => Sum.inr j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_zero] at h
  exact h

/-- The cost of one of the two vote bits. -/
def Ea (m : ℕ) : ℕ := 2 * (m * (m + 1)) + 1 + (m + 1 + 1) + 1

theorem cVote (σ : A → (A ⊕ A) ⊕ (Unit ⊕ M)) : Cz ((A ⊕ A) ⊕ (Unit ⊕ M)) Unit (Ea m)
    (fun t _ => trB φ co hK i1 (fun j => t (Sum.inr (Sum.inr j))) (fun i => t (σ i)) +
      trT co hK s (fun i => t (σ i))) := by
  have h1 := (Cz.biadd (trB φ co hK i1)).on (α := (A ⊕ A) ⊕ (Unit ⊕ M))
    (Sum.elim (fun j => Sum.inr (Sum.inr j)) σ)
  have h2 := (Cz.linear1 (trT co hK s)).on (α := (A ⊕ A) ⊕ (Unit ⊕ M)) σ
  have h3 := (Cz.pair h1 h2).comp (Cz.op2 (fun u v => u + v) (Sum.inl ()) (Sum.inr ()))
  simp only [Fintype.card_fin] at h3
  exact h3

theorem cE : Cz ((A ⊕ A) ⊕ (Unit ⊕ M)) (Fin 5) (2 * Ea m + 2 * (m + 1 + 1)) (FE φ co hK lam s i1) := by
  have h := Cz.pi (α := (A ⊕ A) ⊕ (Unit ⊕ M)) (β := Fin 5) ![Ea m, Ea m, m + 1 + 1, m + 1 + 1, 0]
    (FE φ co hK lam s i1) (by
      intro j
      fin_cases j
      · exact cVote φ co hK s i1 (fun i => Sum.inl (Sum.inl i))
      · exact cVote φ co hK s i1 (fun i => Sum.inl (Sum.inr i))
      · have := (Cz.linear1 (trT co hK lam)).on (α := (A ⊕ A) ⊕ (Unit ⊕ M)) (fun i => Sum.inl (Sum.inl i))
        simp only [Fintype.card_fin] at this
        exact this
      · have := (Cz.linear1 (trT co hK lam)).on (α := (A ⊕ A) ⊕ (Unit ⊕ M)) (fun i => Sum.inl (Sum.inr i))
        simp only [Fintype.card_fin] at this
        exact this
      · exact Cz.proj (α := (A ⊕ A) ⊕ (Unit ⊕ M)) (fun _ : Unit => Sum.inr (Sum.inl ())))
  refine h.mono ?_
  rw [Fin.sum_univ_five]
  simp
  omega

/-- The total number of gates before the output gate. -/
def Ntot (m : ℕ) : ℕ :=
  (m + 1) * (m + 1) + Lc m + (2 * Nat.log 2 m * (Lc m + Mc m) + Lc m + (m + 1 + 1)) + Mc m + (m + 1) +
    (2 * Ea m + 2 * (m + 1 + 1)) + 25

include hco in
theorem cAll : Cz (M ⊕ M) Unit (Ntot m)
    (fun y _ => dec5 (FE φ co hK lam s i1 (FD2 (FD1 co (FC co (FB co (FA φ co i0 y))))))) :=
  ((((((cA φ co i0).comp (cB co)).comp (cC θ co hK hco)).comp (cD1 θ co hco)).comp cD2).comp
    (cE φ co hK lam s i1)).comp dec5_circuit

theorem Ntot_le (hm : 10 ≤ m) : Ntot m + 1 ≤ 5 * (m + 1) ^ 3 := by
  have h2 : ∀ L : ℕ, 4 ≤ L → 2 * L + 3 ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have hL : 2 * Nat.log 2 m + 3 ≤ m := by
    by_cases h4 : 4 ≤ Nat.log 2 m
    · exact (h2 _ h4).trans (Nat.pow_log_le_self 2 (by omega))
    · omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 10 := ⟨m - 10, by omega⟩
  have h1 : 2 * Nat.log 2 (n + 10) * (Lc (n + 10) + Mc (n + 10)) ≤ (n + 7) * (Lc (n + 10) + Mc (n + 10)) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold Ntot
  generalize 2 * Nat.log 2 (n + 10) * (Lc (n + 10) + Mc (n + 10)) = T at h1 ⊢
  unfold Lc Mc at h1 ⊢
  unfold Ea
  nlinarith [h1, Nat.zero_le n, Nat.zero_le (n * n), Nat.zero_le (n * n * n)]

end

end SP301

#print axioms SP301.cAll
#print axioms SP301.Ntot_le
