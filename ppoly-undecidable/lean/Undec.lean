import Mathlib
import PEqualNP.Defs.CircuitLowerBounds

/-
  ppoly-undecidable/lean/Undec.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_4aa8b02d.
-/

/-!
# P/poly contains an undecidable language

For a set `S` of naturals, `tally S` is the language `{1^n : n ∈ S}`. It is in the project's
`PPoly` for every `S` (`tally_ppoly`): a circuit with `n + 1` AND gates when `n ∈ S`, the empty
circuit otherwise. For `S` the halting set of Mathlib's partial recursive codes it is not
decidable (`tally_halt_undecidable`, Mathlib's `ComputablePred`).
-/

namespace SP62

open PEqualNP.CircuitLowerBounds

theorem ifp {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifn {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

/-- One gate more: its value on the wires so far. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- One gate more: its depth. -/
def dstep (d : List ℕ) (g : Gate) : List ℕ :=
  d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]

theorem gd_left {α : Type} (l l' : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem gd_last {α : Type} (l : List α) (a d : α) : (l ++ [a]).getD l.length d = a := by
  simp

theorem gd_out {α : Type} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem depths_eq (C : Circuit) (n : ℕ) :
    C.depths n = C.gates.foldl dstep (List.replicate n 0) := rfl

theorem run_length (G : List Gate) : ∀ w : List Bool, (G.foldl step w).length = w.length + G.length := by
  induction G with
  | nil => intro w; simp
  | cons g G ih =>
    intro w
    rw [List.foldl_cons, ih]
    simp [step]
    omega

theorem run_prefix (G : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (G.foldl step w).getD i false = w.getD i false := by
  induction G with
  | nil => intro w i _; rfl
  | cons g G ih =>
    intro w i hi
    rw [List.foldl_cons, ih (step w g) i (by simp [step]; omega)]
    exact gd_left w _ i false hi

theorem drun_length (G : List Gate) : ∀ d : List ℕ, (G.foldl dstep d).length = d.length + G.length := by
  induction G with
  | nil => intro d; simp
  | cons g G ih =>
    intro d
    rw [List.foldl_cons, ih]
    simp [dstep]
    omega

theorem drun_prefix (G : List Gate) : ∀ (d : List ℕ) (i : ℕ), i < d.length →
    (G.foldl dstep d).getD i 0 = d.getD i 0 := by
  induction G with
  | nil => intro d i _; rfl
  | cons g G ih =>
    intro d i hi
    rw [List.foldl_cons, ih (dstep d g) i (by simp [dstep]; omega)]
    exact gd_left d _ i 0 hi

/-- The value of gate `j`: its operation on the wires before it; a wire that does not exist
yet reads `false`. -/
theorem run_gate (G : List Gate) : ∀ (w : List Bool) (j : ℕ) (hj : j < G.length),
    (G.foldl step w).getD (w.length + j) false
      = G[j].op.eval (G[j].inputs.map fun i =>
          if i < w.length + j then (G.foldl step w).getD i false else false) := by
  induction G with
  | nil => intro w j hj; simp at hj
  | cons g G ih =>
    intro w j hj
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : (G.foldl step (step w g)).getD (w.length + 0) false
          = (step w g).getD (w.length) false := by
        rw [Nat.add_zero]
        exact run_prefix G (step w g) w.length (by simp [step])
      rw [h1]
      have h2 : (step w g).getD w.length false
          = g.op.eval (g.inputs.map fun i => w.getD i false) := gd_last w _ false
      rw [h2]
      simp only [List.getElem_cons_zero, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ifp hi, run_prefix G (step w g) i (by simp [step]; omega)]
        exact (gd_left w _ i false hi).symm
      · rw [ifn hi]
        exact gd_out w i false (Nat.le_of_not_lt hi)
    | succ j =>
      have hj' : j < G.length := by simpa using hj
      have := ih (step w g) j hj'
      have e : (step w g).length + j = w.length + (j + 1) := by simp [step]; omega
      rw [e] at this
      rw [this]
      simp only [List.getElem_cons_succ]

/-! ## The language and its circuits -/

/-- `{1^n : n ∈ S}`: the strings of ones whose length is in `S`. -/
def tally (S : Set ℕ) : Language Bool := {x | x.length ∈ S ∧ ∀ b ∈ x, b = true}

theorem mem_tally (S : Set ℕ) (x : List Bool) :
    x ∈ tally S ↔ x.length ∈ S ∧ ∀ b ∈ x, b = true := Iff.rfl

/-- The AND of all `n` inputs: a constant `true`, then one AND gate for each input. -/
def andAll (n : ℕ) : Circuit :=
  ⟨⟨GateOp.and, []⟩ :: (List.range n).map (fun j => ⟨GateOp.and, [n + j, j]⟩), n + n⟩

theorem andAll_wire (n : ℕ) (x : List Bool) (hx : x.length = n) : ∀ j, j ≤ n →
    ((andAll n).wires x).getD (n + j) false = (x.take j).all id := by
  intro j
  induction j with
  | zero =>
    intro _
    have h := run_gate (andAll n).gates x 0 (by simp [andAll])
    rw [hx] at h
    rw [wires_eq, h]
    simp [andAll, GateOp.eval]
  | succ j ih =>
    intro hj
    have hlen : j + 1 < (andAll n).gates.length := by simp [andAll]; omega
    have h := run_gate (andAll n).gates x (j + 1) hlen
    rw [hx] at h
    rw [wires_eq, h]
    have hg : (andAll n).gates[j + 1] = ⟨GateOp.and, [n + j, j]⟩ := by
      simp [andAll]
    rw [hg]
    have h1 : n + j < n + (j + 1) := by omega
    have h2 : j < n + (j + 1) := by omega
    simp only [List.map_cons, List.map_nil, ifp h1, ifp h2]
    have ihj := ih (by omega)
    rw [wires_eq] at ihj
    rw [ihj, run_prefix _ x j (by omega)]
    have hjx : j < x.length := by omega
    have e : x.take (j + 1) = x.take j ++ [x.getD j false] := by
      rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjx]
      rfl
    rw [e, List.all_append]
    show ([(x.take j).all id, x.getD j false]).all id = _
    simp

theorem andAll_eval (n : ℕ) (x : List Bool) (hx : x.length = n) :
    (andAll n).eval x = x.all id := by
  have := andAll_wire n x hx n le_rfl
  rw [← hx, List.take_length] at this
  rw [← this, ← hx]
  rfl

/-- `tally S` is in P/poly, whatever `S` is. -/
theorem tally_ppoly (S : Set ℕ) : tally S ∈ PPoly := by
  classical
  refine ⟨Polynomial.X + 1, fun n => ?_⟩
  by_cases hn : n ∈ S
  · refine ⟨andAll n, ?_, ?_, ?_⟩
    · intro g hg
      simp only [andAll, List.mem_cons, List.mem_map, List.mem_range] at hg
      rcases hg with rfl | ⟨j, _, rfl⟩ <;> simp
    · simp [andAll, Circuit.size]
    · intro x hx
      rw [andAll_eval n x hx, mem_tally, hx, List.all_eq_true]
      constructor
      · intro h; exact ⟨hn, fun b hb => h b hb⟩
      · intro h b hb; exact h.2 b hb
  · refine ⟨⟨[], n⟩, by simp, by simp [Circuit.size], ?_⟩
    intro x hx
    have h1 : (⟨[], n⟩ : Circuit).eval x = false := by
      show (x.getD n false) = false
      exact gd_out x n false (by omega)
    rw [h1, mem_tally, hx]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd h.1 hn

/-! ## Undecidability -/

open Nat.Partrec in
/-- The halting set: the numbers of the codes that halt on input 0. -/
def haltSet : Set ℕ := {n | (Code.eval (Denumerable.ofNat Code n) 0).Dom}

open Nat.Partrec in
theorem mem_haltSet (n : ℕ) :
    n ∈ haltSet ↔ (Code.eval (Denumerable.ofNat Code n) 0).Dom := Iff.rfl

open Nat.Partrec in
theorem haltSet_undecidable : ¬ ComputablePred (fun n : ℕ => n ∈ haltSet) := by
  intro h
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp h
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨fun c => f (Encodable.encode c),
    hf.comp Computable.encode, ?_⟩
  funext c
  have := congrFun he (Encodable.encode c)
  rw [mem_haltSet, Denumerable.ofNat_encode] at this
  exact this

theorem replicate_computable : Computable (fun n : ℕ => List.replicate n true) := by
  have h : Primrec (fun n : ℕ => (List.range n).map (fun _ => true)) :=
    Primrec.list_map Primrec.list_range (Primrec.const true).to₂
  refine h.to_comp.of_eq (fun n => ?_)
  simp

/-- A decision procedure for `tally S` gives one for `S`. -/
theorem tally_reduce (S : Set ℕ) (h : ComputablePred (fun x : List Bool => x ∈ tally S)) :
    ComputablePred (fun n : ℕ => n ∈ S) := by
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp h
  refine ComputablePred.computable_iff.mpr ⟨fun n => f (List.replicate n true),
    hf.comp replicate_computable, ?_⟩
  funext n
  have := congrFun he (List.replicate n true)
  rw [← this]
  apply propext
  rw [mem_tally, List.length_replicate]
  constructor
  · intro hn; exact ⟨hn, fun b hb => (List.mem_replicate.mp hb).2⟩
  · intro hn; exact hn.1

theorem tally_halt_undecidable : ¬ ComputablePred (fun x : List Bool => x ∈ tally haltSet) :=
  fun h => haltSet_undecidable (tally_reduce haltSet h)

/-- P/poly contains a language that no algorithm decides. -/
theorem ppoly_undecidable :
    ∃ L : Language Bool, L ∈ PPoly ∧ ¬ ComputablePred (fun x : List Bool => x ∈ L) :=
  ⟨tally haltSet, tally_ppoly haltSet, tally_halt_undecidable⟩

end SP62
-- github.com/jkivilin/pequalnp-related-findings · ppoly-undecidable/lean/Undec.lean · wm__gh_jkivilin_4aa8b02d_1

#print axioms SP62.ppoly_undecidable

#print axioms SP62.ppoly_undecidable

-- End of ppoly-undecidable/lean/Undec.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_4aa8b02d
