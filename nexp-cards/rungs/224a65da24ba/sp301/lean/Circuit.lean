import Mathlib

/-!
# Hub task 224a65da24ba, part 1: a small framework for the list circuits of the statement

`R x c` runs the gate list `c` on the wire list `x`; every gate puts its value in front. Wires are addressed
from the end of the list (`rg`), which is stable when gates are added. `Cz α β N F` says that the function
`F : (α → ZMod 2) → (β → ZMod 2)` is computed with at most `N` gates from inputs sitting on arbitrary wires.
-/

namespace SP301

/-- A gate: a binary Boolean function and two wire positions. -/
abbrev Gt := (Bool → Bool → Bool) × ℕ × ℕ

/-- Running a gate list, as in the statement. -/
def R (x : List Bool) (c : List Gt) : List Bool :=
  c.foldl (fun (w : List Bool) (g : Gt) => g.1 (w.getD g.2.1 false) (w.getD g.2.2 false) :: w) x

/-- The wire with number `a` counted from the end of the list. -/
def rg (w : List Bool) (a : ℕ) : Bool := w.reverse.getD a false

theorem R_nil (x : List Bool) : R x [] = x := rfl

theorem R_cons (x : List Bool) (g : Gt) (c : List Gt) :
    R x (g :: c) = R (g.1 (x.getD g.2.1 false) (x.getD g.2.2 false) :: x) c := rfl

theorem R_append (x : List Bool) (c1 c2 : List Gt) : R x (c1 ++ c2) = R (R x c1) c2 := by
  unfold R; rw [List.foldl_append]

theorem R_length (x : List Bool) (c : List Gt) : (R x c).length = x.length + c.length := by
  induction c generalizing x with
  | nil => simp [R_nil]
  | cons g c ih => rw [R_cons, ih, List.length_cons, List.length_cons]; omega

theorem rg_cons_lt (b : Bool) (w : List Bool) (a : ℕ) (h : a < w.length) : rg (b :: w) a = rg w a := by
  unfold rg
  rw [List.reverse_cons, List.getD_append _ _ _ _ (by simpa using h)]

theorem rg_cons_len (b : Bool) (w : List Bool) : rg (b :: w) w.length = b := by
  unfold rg
  rw [List.reverse_cons, List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem getD_rg (w : List Bool) (a : ℕ) (h : a < w.length) : w.getD (w.length - 1 - a) false = rg w a := by
  unfold rg
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse h]

theorem rg_R (x : List Bool) (c : List Gt) (a : ℕ) (h : a < x.length) : rg (R x c) a = rg x a := by
  induction c generalizing x with
  | nil => rfl
  | cons g c ih =>
    rw [R_cons, ih _ (by rw [List.length_cons]; omega), rg_cons_lt _ _ _ h]

/-- The value of a wire in `ZMod 2`. -/
def zr (w : List Bool) (a : ℕ) : ZMod 2 := if rg w a then 1 else 0

theorem zr_R (x : List Bool) (c : List Gt) (a : ℕ) (h : a < x.length) : zr (R x c) a = zr x a := by
  unfold zr; rw [rg_R x c a h]

theorem zmod2_ite (v : ZMod 2) : (if v = 1 then (1 : ZMod 2) else 0) = v := by
  revert v; decide

/-- `F` is computed by at most `N` gates, from inputs on arbitrary wires. -/
def Cz (α β : Type) (N : ℕ) (F : (α → ZMod 2) → (β → ZMod 2)) : Prop :=
  ∀ (len : ℕ) (ι : α → ℕ), (∀ i, ι i < len) → ∃ (c : List Gt) (o : β → ℕ), c.length ≤ N ∧
    (∀ j, o j < len + c.length) ∧
    ∀ w : List Bool, w.length = len → ∀ j, zr (R w c) (o j) = F (fun i => zr w (ι i)) j

variable {α β γ : Type}

theorem Cz.mono {N N' : ℕ} {F : (α → ZMod 2) → (β → ZMod 2)} (h : Cz α β N F) (hN : N ≤ N') :
    Cz α β N' F := by
  intro len ι hι
  obtain ⟨c, o, hc, ho, hv⟩ := h len ι hι
  exact ⟨c, o, hc.trans hN, ho, hv⟩

theorem Cz.congr {N : ℕ} {F F' : (α → ZMod 2) → (β → ZMod 2)} (h : Cz α β N F) (hF : ∀ x j, F x j = F' x j) :
    Cz α β N F' := by
  intro len ι hι
  obtain ⟨c, o, hc, ho, hv⟩ := h len ι hι
  exact ⟨c, o, hc, ho, fun w hw j => by rw [hv w hw j, hF]⟩

/-- Wiring costs nothing. -/
theorem Cz.proj (σ : β → α) : Cz α β 0 (fun x j => x (σ j)) := by
  intro len ι hι
  exact ⟨[], fun j => ι (σ j), le_refl _, fun j => by simpa using hι (σ j), fun w _ j => rfl⟩

/-- Composition. -/
theorem Cz.comp {N1 N2 : ℕ} {F : (α → ZMod 2) → (β → ZMod 2)} {H : (β → ZMod 2) → (γ → ZMod 2)}
    (h1 : Cz α β N1 F) (h2 : Cz β γ N2 H) : Cz α γ (N1 + N2) (fun x => H (F x)) := by
  intro len ι hι
  obtain ⟨c1, o1, hc1, ho1, hv1⟩ := h1 len ι hι
  obtain ⟨c2, o2, hc2, ho2, hv2⟩ := h2 (len + c1.length) o1 ho1
  refine ⟨c1 ++ c2, o2, by rw [List.length_append]; omega, fun j => by
    rw [List.length_append, ← add_assoc]; exact ho2 j, ?_⟩
  intro w hw j
  rw [R_append, hv2 (R w c1) (by rw [R_length, hw]) j]
  congr 1
  funext i
  exact hv1 w hw i

/-- Two computations side by side. -/
theorem Cz.pair {N1 N2 : ℕ} {F1 : (α → ZMod 2) → (β → ZMod 2)} {F2 : (α → ZMod 2) → (γ → ZMod 2)}
    (h1 : Cz α β N1 F1) (h2 : Cz α γ N2 F2) :
    Cz α (β ⊕ γ) (N1 + N2) (fun x => Sum.elim (F1 x) (F2 x)) := by
  intro len ι hι
  obtain ⟨c1, o1, hc1, ho1, hv1⟩ := h1 len ι hι
  obtain ⟨c2, o2, hc2, ho2, hv2⟩ := h2 (len + c1.length) ι (fun i => by have := hι i; omega)
  refine ⟨c1 ++ c2, Sum.elim o1 o2, by rw [List.length_append]; omega, ?_, ?_⟩
  · rintro (j | j)
    · have := ho1 j; simp only [Sum.elim_inl, List.length_append]; omega
    · have := ho2 j; simp only [Sum.elim_inr, List.length_append]; omega
  · intro w hw
    have hlen : (R w c1).length = len + c1.length := by rw [R_length, hw]
    rintro (j | j)
    · simp only [Sum.elim_inl]
      rw [R_append, zr_R _ _ _ (by rw [hlen]; exact ho1 j)]
      exact hv1 w hw j
    · simp only [Sum.elim_inr]
      rw [R_append, hv2 (R w c1) hlen j]
      congr 1
      funext i
      exact zr_R w c1 (ι i) (by rw [hw]; exact hι i)

/-- One gate. -/
theorem Cz.gate (op : ZMod 2 → ZMod 2 → ZMod 2) : Cz (Fin 2) Unit 1 (fun x _ => op (x 0) (x 1)) := by
  intro len ι hι
  refine ⟨[((fun a b => decide (op (if a then 1 else 0) (if b then 1 else 0) = 1)),
    len - 1 - ι 0, len - 1 - ι 1)], fun _ => len, le_refl _, fun _ => by simp, ?_⟩
  intro w hw _
  rw [R_cons, R_nil]
  unfold zr
  rw [← hw, rg_cons_len, getD_rg w (ι 0) (by rw [hw]; exact hι 0), getD_rg w (ι 1) (by rw [hw]; exact hι 1)]
  simp only [decide_eq_true_eq]
  exact zmod2_ite _

/-- A binary operation on two of the inputs. -/
theorem Cz.op2 (op : ZMod 2 → ZMod 2 → ZMod 2) (i j : α) : Cz α Unit 1 (fun x _ => op (x i) (x j)) := by
  have h := (Cz.proj (α := α) (β := Fin 2) ![i, j]).comp (Cz.gate op)
  rw [zero_add] at h
  exact h.congr (fun x _ => by simp)

/-- A constant. -/
theorem Cz.const [Nonempty α] (b : ZMod 2) : Cz α Unit 1 (fun _ _ => b) :=
  (Cz.op2 (fun _ _ => b) (Classical.arbitrary α) (Classical.arbitrary α)).congr (fun _ _ => rfl)

/-- Outputs may be relabelled and repeated. -/
theorem Cz.reindex {N : ℕ} {F : (α → ZMod 2) → (β → ZMod 2)} (h : Cz α β N F) (f : γ → β) :
    Cz α γ N (fun x j => F x (f j)) := by
  have := h.comp (Cz.proj (α := β) (β := γ) f)
  rw [add_zero] at this
  exact this

/-- A family of single outputs, one after the other. -/
theorem Cz.pi_fin {m : ℕ} (N : Fin m → ℕ) (F : (α → ZMod 2) → (Fin m → ZMod 2))
    (h : ∀ j, Cz α Unit (N j) (fun x _ => F x j)) : Cz α (Fin m) (∑ j, N j) F := by
  induction m with
  | zero =>
    intro len ι hι
    exact ⟨[], fun j => j.elim0, by simp, fun j => j.elim0, fun w _ j => j.elim0⟩
  | succ m ih =>
    have h1 := ih (fun j => N (Fin.castSucc j)) (fun x j => F x (Fin.castSucc j)) (fun j => h (Fin.castSucc j))
    have h2 := Cz.pair h1 (h (Fin.last m))
    have h3 := h2.reindex (fun j : Fin (m + 1) => Fin.lastCases (Sum.inr ()) (fun i => Sum.inl i) j)
    rw [Fin.sum_univ_castSucc]
    refine h3.congr (fun x j => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp

/-- The same over any finite index type. -/
theorem Cz.pi [Fintype β] (N : β → ℕ) (F : (α → ZMod 2) → (β → ZMod 2))
    (h : ∀ j, Cz α Unit (N j) (fun x _ => F x j)) : Cz α β (∑ j, N j) F := by
  classical
  let e := Fintype.equivFin β
  have h1 := Cz.pi_fin (fun i => N (e.symm i)) (fun x i => F x (e.symm i)) (fun i => h (e.symm i))
  have h2 := h1.reindex (fun j : β => e j)
  rw [Equiv.sum_comp e.symm N] at h2
  exact h2.congr (fun x j => by simp)

/-- A sum of a set of inputs: one gate per summand and one for the zero. -/
theorem Cz.sum [Nonempty α] [DecidableEq α] (S : Finset α) :
    Cz α Unit (S.card + 1) (fun x _ => ∑ i ∈ S, x i) := by
  induction S using Finset.induction_on with
  | empty => simpa using Cz.const (α := α) 0
  | insert a S ha ih =>
    have h1 := Cz.pair ih (Cz.proj (α := α) (β := Unit) (fun _ => a))
    have h2 := h1.comp (Cz.op2 (fun u v => u + v) (Sum.inl ()) (Sum.inr ()))
    rw [Finset.card_insert_of_notMem ha]
    refine (h2.mono (by omega)).congr (fun x _ => ?_)
    rw [Finset.sum_insert ha]
    simp [add_comm]

/-- **Sparse linear maps.** -/
theorem Cz.rows [Nonempty α] [DecidableEq α] [Fintype β] (S : β → Finset α) :
    Cz α β (∑ j, ((S j).card + 1)) (fun x j => ∑ i ∈ S j, x i) :=
  Cz.pi (fun j => (S j).card + 1) _ (fun j => Cz.sum (S j))

/-- **All products of two blocks.** -/
theorem Cz.prods [Fintype α] [Fintype β] :
    Cz (α ⊕ β) (α × β) (Fintype.card α * Fintype.card β) (fun x p => x (Sum.inl p.1) * x (Sum.inr p.2)) := by
  have h := Cz.pi (α := α ⊕ β) (β := α × β) (fun _ => 1) (fun x p => x (Sum.inl p.1) * x (Sum.inr p.2))
    (fun p => Cz.op2 (fun u v => u * v) (Sum.inl p.1) (Sum.inr p.2))
  simpa using h

end SP301

#print axioms SP301.Cz.rows
#print axioms SP301.Cz.prods
