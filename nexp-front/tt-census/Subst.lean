import Mathlib
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexity

/-!
# Substituting inputs of a circuit

`subst C m sel` is a circuit on `m` inputs that first computes, with one gate each, the values listed by `sel`
(a copy of an input, or a constant) and then runs `C` on them. Used to hardwire part of the input.
-/

namespace SP307

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The value named by a selector: input number `j`, or a constant. -/
def selVal (x : List Bool) : ℕ ⊕ Bool → Bool
  | Sum.inl j => x.getD j false
  | Sum.inr b => b

/-- The gate computing a selector. -/
def selGate : ℕ ⊕ Bool → Gate
  | Sum.inl j => ⟨GateOp.or, [j]⟩
  | Sum.inr true => ⟨GateOp.and, []⟩
  | Sum.inr false => ⟨GateOp.or, []⟩

/-- A gate with all wire numbers moved up by `m`. -/
def shiftGate (m : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (· + m)⟩

/-- `C` run on the values of the selectors. -/
def subst (C : Circuit) (m : ℕ) (sel : List (ℕ ⊕ Bool)) : Circuit :=
  ⟨sel.map selGate ++ C.gates.map (shiftGate m), C.output + m⟩

/-- One step of `Circuit.wires`. -/
def wstep (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl wstep x := rfl

theorem getD_app_left (x w : List Bool) (j : ℕ) (hj : j < x.length) : (x ++ w).getD j false = x.getD j false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem getD_app_right (x w : List Bool) (i : ℕ) : (x ++ w).getD (i + x.length) false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem selGate_val (x w : List Bool) (s : ℕ ⊕ Bool) (hs : ∀ j, s = Sum.inl j → j < x.length) :
    (selGate s).op.eval ((selGate s).inputs.map fun i => (x ++ w).getD i false) = selVal x s := by
  rcases s with j | b
  · have hj := hs j rfl
    show GateOp.eval GateOp.or ([j].map fun i => (x ++ w).getD i false) = x.getD j false
    rw [List.map_singleton, getD_app_left x w j hj]
    simp [GateOp.eval]
  · cases b <;> simp [selGate, selVal, GateOp.eval]

theorem wires_sel (x : List Bool) : ∀ (sel : List (ℕ ⊕ Bool)) (w : List Bool),
    (∀ s ∈ sel, ∀ j, s = Sum.inl j → j < x.length) →
    (sel.map selGate).foldl wstep (x ++ w) = x ++ (w ++ sel.map (selVal x)) := by
  intro sel
  induction sel with
  | nil => intro w _; simp
  | cons s sel ih =>
    intro w hs
    rw [List.map_cons, List.foldl_cons]
    have h1 : wstep (x ++ w) (selGate s) = x ++ (w ++ [selVal x s]) := by
      unfold wstep
      rw [selGate_val x w s (hs s (List.mem_cons_self ..)), List.append_assoc]
    rw [h1, ih (w ++ [selVal x s]) (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs'))]
    simp

theorem wires_shift (x : List Bool) : ∀ (gs : List Gate) (w : List Bool),
    (gs.map (shiftGate x.length)).foldl wstep (x ++ w) = x ++ gs.foldl wstep w := by
  intro gs
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have h1 : wstep (x ++ w) (shiftGate x.length g) = x ++ wstep w g := by
      unfold wstep shiftGate
      rw [List.append_assoc, List.map_map]
      have hm : List.map ((fun i => (x ++ w).getD i false) ∘ fun i => i + x.length) g.inputs =
          List.map (fun i => w.getD i false) g.inputs :=
        List.map_congr_left fun i _ => getD_app_right x w i
      rw [hm]
    rw [h1, ih]

/-- **Substitution.** -/
theorem subst_eval (C : Circuit) (x : List Bool) (sel : List (ℕ ⊕ Bool))
    (hs : ∀ s ∈ sel, ∀ j, s = Sum.inl j → j < x.length) :
    (subst C x.length sel).eval x = C.eval (sel.map (selVal x)) := by
  unfold Circuit.eval
  rw [wires_eq, wires_eq]
  show ((sel.map selGate ++ C.gates.map (shiftGate x.length)).foldl wstep x).getD (C.output + x.length) false = _
  rw [List.foldl_append]
  have h0 := wires_sel x sel [] hs
  rw [List.append_nil, List.nil_append] at h0
  rw [h0, wires_shift]
  exact getD_app_right x _ C.output

theorem subst_size (C : Circuit) (m : ℕ) (sel : List (ℕ ⊕ Bool)) : (subst C m sel).size = sel.length + C.size := by
  simp [subst, Circuit.size]

theorem subst_fanIn (C : Circuit) (m : ℕ) (sel : List (ℕ ⊕ Bool))
    (hC : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ (subst C m sel).gates,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨s, -, rfl⟩ := List.mem_map.mp h
    rcases s with j | b
    · simp [selGate]
    · cases b <;> simp [selGate]
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp h
    obtain ⟨h1, h2⟩ := hC g' hg'
    exact ⟨h1, by simpa [shiftGate] using h2⟩

end SP307

#print axioms SP307.subst_eval
