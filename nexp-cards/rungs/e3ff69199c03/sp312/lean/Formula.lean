import SP312.Tseitin

/-!
# The formula of a regular circuit (own definitions; no outside file is imported)

A circuit on `r` inputs is *regular* if every gate reads exactly two wires that exist before it, every input
is read by some gate, and the output wire exists. For such a circuit the gate-by-gate formula (four clauses of
three literals per gate, and one clause for the output) has no repeated clause, every variable occurs, and its
number of satisfying assignments is the number of accepting inputs.
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311

/-- Every gate of the list, placed from position `off` on, reads exactly two earlier wires. -/
def RegL : List Gate → ℕ → Prop
  | [], _ => True
  | g :: gs, off => (∃ i1 i2, g.inputs = [i1, i2] ∧ i1 < off ∧ i2 < off) ∧ RegL gs (off + 1)

/-- A regular circuit on `r` inputs. -/
def Reg (C : Circuit) (r : ℕ) : Prop :=
  RegL C.gates r ∧ (∀ v < r, ∃ g ∈ C.gates, v ∈ g.inputs) ∧ C.output < r + C.size

/-- The clause of the gate at `off` for the input values `a`, `b`. -/
def cl4 (off : ℕ) (op : GateOp) (i1 i2 : ℕ) (a b : Bool) : Clause :=
  [(off, op.eval [a, b]), (i1, !a), (i2, !b)]

theorem gate_explicit (off : ℕ) (g : Gate) (i1 i2 : ℕ) (hg : g.inputs = [i1, i2]) (h1 : i1 < off)
    (h2 : i2 < off) :
    gateClauses off g = [cl4 off g.op i1 i2 false false, cl4 off g.op i1 i2 true false,
      cl4 off g.op i1 i2 false true, cl4 off g.op i1 i2 true true] := by
  unfold gateClauses srcs
  rw [hg]
  simp [h1, h2, allL, forbid, fill, cl4]

/-- The variable of the first literal. -/
def hv (cl : Clause) : ℕ := (cl.headD (0, false)).1

theorem cls_facts : ∀ (gs : List Gate) (off : ℕ), RegL gs off →
    (cls gs off).length = 4 * gs.length ∧ (cls gs off).Nodup ∧
    (∀ cl ∈ cls gs off, cl.length = 3 ∧ off ≤ hv cl ∧ ∀ l ∈ cl, l.1 < off + gs.length) ∧
    (∀ j < gs.length, ∃ cl ∈ cls gs off, ∃ l ∈ cl, l.1 = off + j) ∧
    (∀ g ∈ gs, ∀ v ∈ g.inputs, ∃ cl ∈ cls gs off, ∃ l ∈ cl, l.1 = v) := by
  intro gs
  induction gs with
  | nil => intro off _; simp [cls]
  | cons g gs ih =>
    intro off h
    obtain ⟨⟨i1, i2, hg, h1, h2⟩, hrest⟩ := h
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih (off + 1) hrest
    have he := gate_explicit off g i1 i2 hg h1 h2
    have hmem : ∀ cl ∈ gateClauses off g, cl.length = 3 ∧ hv cl = off ∧ ∀ l ∈ cl, l.1 < off + 1 := by
      intro cl hcl
      rw [he] at hcl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl <;>
        refine ⟨rfl, rfl, fun l hl => ?_⟩ <;>
        simp only [cl4, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
        rcases hl with rfl | rfl | rfl <;> simp <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [cls, List.length_append, a1, he, List.length_cons, List.length_nil]; omega
    · simp only [cls]
      rw [List.nodup_append]
      refine ⟨?_, a2, ?_⟩
      · rw [he]
        simp [cl4]
      · intro x hx y hy hxy
        have b1 := (hmem x hx).2.1
        have b2 := (a3 y hy).2.1
        rw [hxy] at b1
        omega
    · intro cl hcl
      simp only [cls, List.mem_append] at hcl
      rcases hcl with h | h
      · obtain ⟨c1, c2, c3⟩ := hmem cl h
        exact ⟨c1, by omega, fun l hl => by have := c3 l hl; simp only [List.length_cons]; omega⟩
      · obtain ⟨c1, c2, c3⟩ := a3 cl h
        exact ⟨c1, by omega, fun l hl => by have := c3 l hl; simp only [List.length_cons]; omega⟩
    · intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · refine ⟨cl4 off g.op i1 i2 false false, ?_, (off, g.op.eval [false, false]), by simp [cl4], rfl⟩
        simp only [cls, List.mem_append]
        left; rw [he]; simp
      · obtain ⟨cl, hcl, l, hl, hv'⟩ := a4 (j - 1) (by simp only [List.length_cons] at hj; omega)
        refine ⟨cl, ?_, l, hl, by omega⟩
        simp only [cls, List.mem_append]; right; exact hcl
    · intro g' hg' v hv'
      rcases List.mem_cons.mp hg' with rfl | hg''
      · rw [hg] at hv'
        have hv2 : v = i1 ∨ v = i2 := by simpa using hv'
        rcases hv2 with rfl | rfl
        · refine ⟨cl4 off g'.op v i2 false false, ?_, (v, !false), by simp [cl4], rfl⟩
          simp only [cls, List.mem_append]
          left; rw [he]; simp
        · refine ⟨cl4 off g'.op i1 v false false, ?_, (v, !false), by simp [cl4], rfl⟩
          simp only [cls, List.mem_append]
          left; rw [he]; simp
      · obtain ⟨cl, hcl, l, hl, hlv⟩ := a5 g' hg'' v hv'
        refine ⟨cl, ?_, l, hl, hlv⟩
        simp only [cls, List.mem_append]; right; exact hcl

/-- The formula of a circuit on `r` inputs, with variables as natural numbers. -/
def psi (C : Circuit) (r : ℕ) : List Clause := cls C.gates r ++ [[(C.output, true), (C.output, true)]]

theorem sat_psi (C : Circuit) (r : ℕ) (hout : C.output < r + C.size) (a : Fin (r + C.size) → Bool) :
    SatN (ext a) (psi C r) ↔
      C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = List.ofFn a ∧
      C.eval (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = true := by
  have ho : SatN (ext a) [[(C.output, true), (C.output, true)]] ↔
      ((List.range (r + C.size)).map (ext a)).getD C.output false = true := by
    rw [pre_getD, if_pos hout]
    unfold SatN
    simp
  unfold psi
  rw [satN_append, sat_cls, ho, ext_range_pre]
  have hsz : r + C.gates.length = r + C.size := rfl
  rw [hsz, ext_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    unfold Circuit.eval
    rw [show C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = List.ofFn a from h1]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    unfold Circuit.eval at h2
    rw [h1] at h2
    exact h2

theorem psi_facts (C : Circuit) (r : ℕ) (h : Reg C r) :
    (psi C r).length = 4 * C.size + 1 ∧ (psi C r).Nodup ∧
    (∀ cl ∈ psi C r, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < r + C.size) ∧
    (∀ v < r + C.size, ∃ cl ∈ psi C r, ∃ l ∈ cl, l.1 = v) := by
  obtain ⟨hreg, hin, hout⟩ := h
  obtain ⟨a1, a2, a3, a4, a5⟩ := cls_facts C.gates r hreg
  have hs : C.gates.length = C.size := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [psi, List.length_append, a1, List.length_cons, List.length_nil, hs]
  · unfold psi
    rw [List.nodup_append]
    refine ⟨a2, by simp, ?_⟩
    intro x hx y hy hxy
    have := (a3 x hx).1
    have hy' : y = [(C.output, true), (C.output, true)] := by simpa using hy
    rw [hxy, hy'] at this
    simp at this
  · intro cl hcl
    simp only [psi, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with h | rfl
    · obtain ⟨c1, -, c3⟩ := a3 cl h
      exact ⟨by omega, fun l hl => by have := c3 l hl; rw [hs] at this; exact this⟩
    · refine ⟨by simp, fun l hl => ?_⟩
      have : l = (C.output, true) := by simpa using hl
      rw [this]; exact hout
  · intro v hv'
    by_cases hvr : v < r
    · obtain ⟨g, hg, hvg⟩ := hin v hvr
      obtain ⟨cl, hcl, l, hl, hlv⟩ := a5 g hg v hvg
      exact ⟨cl, by simp only [psi, List.mem_append]; left; exact hcl, l, hl, hlv⟩
    · obtain ⟨cl, hcl, l, hl, hlv⟩ := a4 (v - r) (by rw [hs]; omega)
      exact ⟨cl, by simp only [psi, List.mem_append]; left; exact hcl, l, hl, by omega⟩

end SP312
