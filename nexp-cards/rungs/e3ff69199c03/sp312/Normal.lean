import SP312.Formula

/-!
# Normal form: every fan-in ≤ 2 circuit as a regular circuit with two more gates

`norm C r` has two helper gates (a constant true from input 0, and its negation) followed by one two-input
gate per gate of `C`; reads of wires that do not exist go to the constant false, gates with one input are
replaced according to their truth table, gates without inputs by constants. `norm_eval`: same value on every
input of length `r`. `norm_reg`: `norm C r` is regular when `r ≥ 1` and every input of `C` is read.
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311

/-- The new index of wire `i` read at original position `off`: inputs stay, gate wires move up by two, a wire
that does not exist yet becomes the constant-false wire `r + 1`. -/
def mI (r off i : ℕ) : ℕ := if i < r then i else if i < off then i + 2 else r + 1

/-- The translated gate. -/
def tr (r off : ℕ) (g : Gate) : Gate :=
  match g.inputs with
  | [] => if g.op.eval [] = true then ⟨GateOp.not, [r + 1, r + 1]⟩ else ⟨GateOp.or, [r + 1, r + 1]⟩
  | [i] =>
    match g.op.eval [false], g.op.eval [true] with
    | false, false => ⟨GateOp.and, [mI r off i, r + 1]⟩
    | true, true => ⟨GateOp.mod 1, [mI r off i, mI r off i]⟩
    | false, true => ⟨GateOp.or, [mI r off i, mI r off i]⟩
    | true, false => ⟨GateOp.not, [mI r off i, mI r off i]⟩
  | [i1, i2] => ⟨g.op, [mI r off i1, mI r off i2]⟩
  | _ => g

/-- The translated gate list. -/
def trL (r : ℕ) : List Gate → ℕ → List Gate
  | [], _ => []
  | g :: gs, off => tr r off g :: trL r gs (off + 1)

/-- **The normal form.** -/
def norm (C : Circuit) (r : ℕ) : Circuit :=
  ⟨⟨GateOp.mod 1, [0, 0]⟩ :: ⟨GateOp.not, [r, r]⟩ :: trL r C.gates r, mI r (r + C.size) C.output⟩

theorem getD_new (x v : List Bool) (off i : ℕ) (hoff : off = x.length + v.length) :
    (x ++ ([true, false] ++ v)).getD (mI x.length off i) false = (x ++ v).getD i false := by
  unfold mI
  by_cases h1 : i < x.length
  · rw [if_pos h1]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · rw [if_neg h1]
    have hl : ([true, false] : List Bool).length = 2 := rfl
    by_cases h2 : i < off
    · rw [if_pos h2]
      have e1 : (x ++ ([true, false] ++ v))[i + 2]? = v[i - x.length]? := by
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by rw [hl]; omega), hl]
        congr 1
        omega
      have e2 : (x ++ v)[i]? = v[i - x.length]? := List.getElem?_append_right (by omega)
      simp only [List.getD_eq_getElem?_getD, e1, e2]
    · rw [if_neg h2]
      have e1 : (x ++ ([true, false] ++ v))[x.length + 1]? = some false := by
        rw [List.getElem?_append_right (by omega)]
        have : x.length + 1 - x.length = 1 := by omega
        rw [this]
        rfl
      have e2 : (x ++ v)[i]? = none := List.getElem?_eq_none (by rw [List.length_append]; omega)
      simp only [List.getD_eq_getElem?_getD, e1, e2]
      rfl

theorem getD_F (x v : List Bool) : (x ++ ([true, false] ++ v)).getD (x.length + 1) false = false := by
  have e1 : (x ++ ([true, false] ++ v))[x.length + 1]? = some false := by
    rw [List.getElem?_append_right (by omega)]
    have : x.length + 1 - x.length = 1 := by omega
    rw [this]
    rfl
  simp only [List.getD_eq_getElem?_getD, e1]
  rfl

theorem eval_not2 (a b : Bool) : GateOp.not.eval [a, b] = !a := rfl
theorem eval_or2 (a b : Bool) : GateOp.or.eval [a, b] = (a || b) := by simp [GateOp.eval]
theorem eval_and2 (a b : Bool) : GateOp.and.eval [a, b] = (a && b) := by simp [GateOp.eval]
theorem eval_mod1 (a b : Bool) : (GateOp.mod 1).eval [a, b] = true := by simp [GateOp.eval, Nat.mod_one]

theorem tr_val (x v : List Bool) (off : ℕ) (hoff : off = x.length + v.length) (g : Gate)
    (hg : g.inputs.length ≤ 2) :
    (tr x.length off g).op.eval ((tr x.length off g).inputs.map fun i => (x ++ ([true, false] ++ v)).getD i false) =
      g.op.eval (g.inputs.map fun i => (x ++ v).getD i false) := by
  have hF := getD_F x v
  have hN := fun i => getD_new x v off i hoff
  unfold tr
  match hin : g.inputs, hg with
  | [], _ =>
    simp only [List.map_nil]
    by_cases h : g.op.eval [] = true
    · rw [if_pos h, h]
      simp only [List.map_cons, List.map_nil, hF, eval_not2]
      rfl
    · rw [if_neg h]
      have h' : g.op.eval [] = false := by simpa using h
      rw [h']
      simp only [List.map_cons, List.map_nil, hF, eval_or2]
      rfl
  | [i], _ =>
    simp only [List.map_cons, List.map_nil]
    cases h0 : g.op.eval [false] <;> cases h1 : g.op.eval [true] <;>
      cases ha : (x ++ v).getD i false <;>
      simp only [List.map_cons, List.map_nil, hN, hF, ha, h0, h1, eval_and2, eval_or2, eval_not2,
        eval_mod1] <;> rfl
  | [i1, i2], _ =>
    simp only [List.map_cons, List.map_nil, hN]
  | _ :: _ :: _ :: _, h => simp at h

theorem trL_wires (x : List Bool) : ∀ (gs : List Gate) (off : ℕ) (v : List Bool),
    off = x.length + v.length → (∀ g ∈ gs, g.inputs.length ≤ 2) →
    ∃ V : List Bool, gs.foldl wstep (x ++ v) = x ++ V ∧
      (trL x.length gs off).foldl wstep (x ++ ([true, false] ++ v)) = x ++ ([true, false] ++ V) := by
  intro gs
  induction gs with
  | nil => intro off v _ _; exact ⟨v, rfl, rfl⟩
  | cons g gs ih =>
    intro off v hoff hfan
    have hv := tr_val x v off hoff g (hfan g (List.mem_cons_self ..))
    obtain ⟨V, h1, h2⟩ := ih (off + 1) (v ++ [g.op.eval (g.inputs.map fun i => (x ++ v).getD i false)])
      (by simp; omega) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    refine ⟨V, ?_, ?_⟩
    · rw [List.foldl_cons, ← h1]
      congr 1
      simp [wstep]
    · rw [trL, List.foldl_cons, ← h2]
      congr 1
      unfold wstep
      rw [hv]
      simp

/-- **Same value on every input.** -/
theorem norm_eval (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (x : List Bool)
    (hx : 1 ≤ x.length) : (norm C x.length).eval x = C.eval x := by
  obtain ⟨V, h1, h2⟩ := trL_wires x C.gates x.length [] (by simp) hC
  have hw : C.wires x = x ++ V := by
    have : C.wires x = C.gates.foldl wstep (x ++ []) := by rw [List.append_nil]; rfl
    rw [this, h1]
  have hT : wstep x ⟨GateOp.mod 1, [0, 0]⟩ = x ++ [true] := by
    simp [wstep, GateOp.eval, Nat.mod_one]
  have hFg : wstep (x ++ [true]) ⟨GateOp.not, [x.length, x.length]⟩ = x ++ [true, false] := by
    simp [wstep, GateOp.eval, List.getD_eq_getElem?_getD]
  have hw' : (norm C x.length).wires x = x ++ ([true, false] ++ V) := by
    show (⟨GateOp.mod 1, [0, 0]⟩ :: ⟨GateOp.not, [x.length, x.length]⟩ :: trL x.length C.gates x.length).foldl
      wstep x = _
    rw [List.foldl_cons, List.foldl_cons, hT, hFg]
    have : x ++ [true, false] = x ++ ([true, false] ++ []) := by simp
    rw [this, h2]
  have hlen : (C.wires x).length = x.length + C.size := by
    show (C.gates.foldl wstep x).length = _
    rw [foldl_length]; rfl
  have hVlen : V.length = C.size := by
    rw [hw, List.length_append] at hlen; omega
  unfold Circuit.eval
  rw [hw', hw]
  exact getD_new x V (x.length + C.size) C.output (by rw [hVlen])

theorem mI_lt (r off i : ℕ) (hoff : r ≤ off) : mI r off i < off + 2 := by
  unfold mI; split_ifs <;> omega

theorem tr_reg (r off : ℕ) (hoff : r ≤ off) (g : Gate) (hg : g.inputs.length ≤ 2) :
    ∃ i1 i2, (tr r off g).inputs = [i1, i2] ∧ i1 < off + 2 ∧ i2 < off + 2 := by
  have hm := fun i => mI_lt r off i hoff
  unfold tr
  match hin : g.inputs, hg with
  | [], _ => split_ifs <;> exact ⟨r + 1, r + 1, rfl, by omega, by omega⟩
  | [i], _ =>
    cases g.op.eval [false] <;> cases g.op.eval [true]
    · exact ⟨_, _, rfl, hm i, by omega⟩
    · exact ⟨_, _, rfl, hm i, hm i⟩
    · exact ⟨_, _, rfl, hm i, hm i⟩
    · exact ⟨_, _, rfl, hm i, hm i⟩
  | [i1, i2], _ => exact ⟨_, _, rfl, hm i1, hm i2⟩
  | _ :: _ :: _ :: _, h => simp at h

theorem trL_reg (r : ℕ) : ∀ (gs : List Gate) (off : ℕ), r ≤ off → (∀ g ∈ gs, g.inputs.length ≤ 2) →
    RegL (trL r gs off) (off + 2) := by
  intro gs
  induction gs with
  | nil => intro off _ _; trivial
  | cons g gs ih =>
    intro off hoff hfan
    exact ⟨tr_reg r off hoff g (hfan g (List.mem_cons_self ..)),
      ih (off + 1) (by omega) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))⟩

theorem tr_reads (r off : ℕ) (g : Gate) (hg : g.inputs.length ≤ 2) (v : ℕ) (hv : v < r)
    (hmem : v ∈ g.inputs) : v ∈ (tr r off g).inputs := by
  have hmv : mI r off v = v := by unfold mI; rw [if_pos hv]
  unfold tr
  match hin : g.inputs, hg with
  | [], _ => rw [hin] at hmem; simp at hmem
  | [i], _ =>
    rw [hin] at hmem
    have : v = i := by simpa using hmem
    subst this
    cases g.op.eval [false] <;> cases g.op.eval [true] <;> simp [hmv]
  | [i1, i2], _ =>
    rw [hin] at hmem
    have : v = i1 ∨ v = i2 := by simpa using hmem
    rcases this with rfl | rfl <;> simp [hmv]
  | _ :: _ :: _ :: _, h => simp at h

theorem trL_reads (r : ℕ) : ∀ (gs : List Gate) (off : ℕ), (∀ g ∈ gs, g.inputs.length ≤ 2) →
    ∀ v < r, (∃ g ∈ gs, v ∈ g.inputs) → ∃ g' ∈ trL r gs off, v ∈ g'.inputs := by
  intro gs
  induction gs with
  | nil => intro off _ v _ h; obtain ⟨g, hg, -⟩ := h; simp at hg
  | cons g gs ih =>
    intro off hfan v hv h
    obtain ⟨g0, hg0, hmem⟩ := h
    rcases List.mem_cons.mp hg0 with rfl | hin
    · exact ⟨tr r off g0, by simp [trL], tr_reads r off g0 (hfan g0 (List.mem_cons_self ..)) v hv hmem⟩
    · obtain ⟨g', hg', hv'⟩ := ih (off + 1) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) v hv
        ⟨g0, hin, hmem⟩
      exact ⟨g', by simp [trL, hg'], hv'⟩

theorem trL_length (r : ℕ) : ∀ (gs : List Gate) (off : ℕ), (trL r gs off).length = gs.length := by
  intro gs
  induction gs with
  | nil => intro off; rfl
  | cons g gs ih => intro off; simp [trL, ih]

theorem norm_size (C : Circuit) (r : ℕ) : (norm C r).size = C.size + 2 := by
  show (⟨GateOp.mod 1, [0, 0]⟩ :: ⟨GateOp.not, [r, r]⟩ :: trL r C.gates r).length = C.gates.length + 2
  simp [trL_length]

/-- **The normal form is regular** when there is at least one input and every input is read. -/
theorem norm_reg (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) (hr : 1 ≤ r)
    (hread : ∀ v < r, ∃ g ∈ C.gates, v ∈ g.inputs) : Reg (norm C r) r := by
  refine ⟨?_, ?_, ?_⟩
  · show RegL (⟨GateOp.mod 1, [0, 0]⟩ :: ⟨GateOp.not, [r, r]⟩ :: trL r C.gates r) r
    exact ⟨⟨0, 0, rfl, by omega, by omega⟩, ⟨r, r, rfl, by omega, by omega⟩, trL_reg r C.gates r le_rfl hC⟩
  · intro v hv
    obtain ⟨g', hg', hv'⟩ := trL_reads r C.gates r hC v hv (hread v hv)
    exact ⟨g', by show g' ∈ ⟨GateOp.mod 1, [0, 0]⟩ :: ⟨GateOp.not, [r, r]⟩ :: trL r C.gates r; simp [hg'], hv'⟩
  · rw [norm_size]
    have := mI_lt r (r + C.size) C.output (by omega)
    show mI r (r + C.size) C.output < r + (C.size + 2)
    omega

/-- **Normal form.** A circuit with gates of fan-in at most two, on `r ≥ 1` inputs all of which are read,
has a regular circuit with two more gates and the same value on every input, hence the same count. -/
theorem normal_form (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) (hr : 1 ≤ r)
    (hread : ∀ v < r, ∃ g ∈ C.gates, v ∈ g.inputs) :
    Reg (norm C r) r ∧ (norm C r).size = C.size + 2 ∧
      (∀ x : List Bool, x.length = r → (norm C r).eval x = C.eval x) ∧
      Fintype.card {x : Fin r → Bool // (norm C r).eval (List.ofFn x) = true} =
        Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} := by
  have hev : ∀ x : List Bool, x.length = r → (norm C r).eval x = C.eval x := by
    intro x hx
    subst hx
    exact norm_eval C hC x hr
  refine ⟨norm_reg C hC r hr hread, norm_size C r, hev, ?_⟩
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rw [hev (List.ofFn x) (by simp)]))

end SP312

#print axioms SP312.normal_form
