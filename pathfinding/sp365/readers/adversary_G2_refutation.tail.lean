
-- ===== rev365b: explicit refutation of a tiny Tseitin instance (G_2, q = 2) =====
namespace Rev
set_option autoImplicit false
open SP362 SP363 SP363.Fm

section Generic
variable {p : ℕ} {Var Fr : Type}

theorem lits_eqv (L1 L2 : List (Var × Bool)) (h : ∀ a, a ∈ L1 ↔ a ∈ L2) :
    Eqv (disj (L1.map (litFm (p := p) (Fr := Fr)))) (disj (L2.map litFm)) := by
  apply Eqv.disj_of
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact ⟨litFm a, List.mem_map.2 ⟨a, (h a).1 ha, rfl⟩, Eqv.refl _⟩
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact ⟨litFm a, List.mem_map.2 ⟨a, (h a).2 ha, rfl⟩, Eqv.refl _⟩

theorem init_lits {F : Set (Clause Var)} {prev : List (Fm p (Var ⊕ Fr))} (C : Clause Var)
    (hC : C ∈ F) (L : List (Var × Bool)) (h : ∀ a, a ∈ L ↔ a ∈ C) :
    Step F prev (disj (L.map litFm)) :=
  Step.init C hC (lits_eqv L C.toList (fun a => by rw [Finset.mem_toList]; exact h a))

/-- Resolution on `x` between two clause lines written as literal lists. -/
theorem cut_lits {F : Set (Clause Var)} {prev : List (Fm p (Var ⊕ Fr))}
    (L1 L2 L : List (Var × Bool)) (x : Var)
    (h1 : disj (L1.map litFm) ∈ prev) (h2 : disj (L2.map litFm) ∈ prev)
    (hx1 : (x, true) ∈ L1) (hx2 : (x, false) ∈ L2)
    (hL : ∀ a, a ∈ L ↔ ((a ∈ L1 ∧ a ≠ (x, true)) ∨ (a ∈ L2 ∧ a ≠ (x, false)))) :
    Step F prev (disj (L.map litFm)) := by
  classical
  refine Step.cut _ _ (var (Sum.inl x)) ((L1.filter (· ≠ (x, true))).map litFm)
    ((L2.filter (· ≠ (x, false))).map litFm) h1 h2 ?_ ?_ ?_
  · apply Eqv.disj_of
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      by_cases hax : a = (x, true)
      · subst hax; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Eqv.refl _⟩
      · exact ⟨litFm a, List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_filter.2
          ⟨ha, by simpa using hax⟩, rfl⟩), Eqv.refl _⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
        exact ⟨litFm a, List.mem_map.2 ⟨a, (List.mem_filter.1 ha).1, rfl⟩, Eqv.refl _⟩
      · rw [List.mem_singleton.1 hy]
        exact ⟨litFm (x, true), List.mem_map.2 ⟨_, hx1, rfl⟩, Eqv.refl _⟩
  · apply Eqv.disj_of
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      by_cases hax : a = (x, false)
      · subst hax; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Eqv.refl _⟩
      · exact ⟨litFm a, List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_filter.2
          ⟨ha, by simpa using hax⟩, rfl⟩), Eqv.refl _⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
        exact ⟨litFm a, List.mem_map.2 ⟨a, (List.mem_filter.1 ha).1, rfl⟩, Eqv.refl _⟩
      · rw [List.mem_singleton.1 hy]
        exact ⟨litFm (x, false), List.mem_map.2 ⟨_, hx2, rfl⟩, Eqv.refl _⟩
  · apply Eqv.disj_of
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      refine ⟨litFm a, ?_, Eqv.refl _⟩
      rcases (hL a).1 ha with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨h, by simpa using h'⟩, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨h, by simpa using h'⟩, rfl⟩)
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
        have := List.mem_filter.1 ha
        exact ⟨litFm a, List.mem_map.2 ⟨a, (hL a).2 (Or.inl ⟨this.1, by simpa using this.2⟩), rfl⟩,
          Eqv.refl _⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
        have := List.mem_filter.1 ha
        exact ⟨litFm a, List.mem_map.2 ⟨a, (hL a).2 (Or.inr ⟨this.1, by simpa using this.2⟩), rfl⟩,
          Eqv.refl _⟩

end Generic

/-! The instance: `G_2` (the path (0,0)-(0,1)-(1,0)-(1,1)), `q = 2`, Xiao's orientation, charge
`1` at `(0,0)` and `0` elsewhere. -/

abbrev V2 := Fin 2 × Fin 2
abbrev G2 := SP364.Gb 2
abbrev O2 := SP362B.toO (SP364.lexOrient 2)
def v00 : V2 := (0, 0)
def v01 : V2 := (0, 1)
def v10 : V2 := (1, 0)
def v11 : V2 := (1, 1)
def chg : V2 → ZMod 2 := fun v => if v = v00 then 1 else 0
abbrev F2 := SP362.tseitin G2 2 O2 chg

def e1 : G2.edgeSet := ⟨s(v00, v01), by rw [SimpleGraph.mem_edgeSet]; decide⟩
def e2 : G2.edgeSet := ⟨s(v01, v10), by rw [SimpleGraph.mem_edgeSet]; decide⟩
def e3 : G2.edgeSet := ⟨s(v10, v11), by rw [SimpleGraph.mem_edgeSet]; decide⟩

theorem adj_enum : ∀ a b : V2, G2.Adj a b →
    s(a, b) = s(v00, v01) ∨ s(a, b) = s(v01, v10) ∨ s(a, b) = s(v10, v11) := by decide

theorem edge_enum (e : G2.edgeSet) : e = e1 ∨ e = e2 ∨ e = e3 := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at hz
    rcases adj_enum a b hz with h | h | h
    · left; exact Subtype.ext h
    · right; left; exact Subtype.ext h
    · right; right; exact Subtype.ext h

theorem mem_incE (v : V2) (e : G2.edgeSet) : e ∈ incE G2 v ↔ v ∈ (e : Sym2 V2) := by
  simp [incE]

theorem mem_vertexCl (v : V2) (y : ELab G2 2) (x : TVar G2 2 × Bool) :
    x ∈ vertexCl G2 2 v y ↔ ∃ e : G2.edgeSet, v ∈ (e : Sym2 V2) ∧ ((e, y e), false) = x := by
  simp [vertexCl, incE]

theorem mem_edgePos (e : G2.edgeSet) (x : TVar G2 2 × Bool) :
    x ∈ edgePos G2 2 e ↔ x = ((e, 0), true) ∨ x = ((e, 1), true) := by
  simp only [edgePos, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    have : a = 0 ∨ a = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
    rcases this with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem e12 : e1 ≠ e2 := by intro h; have := congrArg Subtype.val h; revert this; decide
theorem e13 : e1 ≠ e3 := by intro h; have := congrArg Subtype.val h; revert this; decide
theorem e23 : e2 ≠ e3 := by intro h; have := congrArg Subtype.val h; revert this; decide

/-- Membership of `v` in each edge. -/
theorem in_e (v : V2) :
    (v ∈ (e1 : Sym2 V2) ↔ v = v00 ∨ v = v01) ∧ (v ∈ (e2 : Sym2 V2) ↔ v = v01 ∨ v = v10) ∧
    (v ∈ (e3 : Sym2 V2) ↔ v = v10 ∨ v = v11) := by
  simp [e1, e2, e3]

theorem Bv_val (v : V2) (e : G2.edgeSet) : Bv G2 2 O2 v e = if v ∈ (e : Sym2 V2) then 1 else 0 := by
  rcases edge_enum e with rfl | rfl | rfl <;> revert v <;> decide


theorem incE_v00 : incE G2 v00 = {e1} := by
  ext e; rw [mem_incE]; rcases edge_enum e with rfl | rfl | rfl <;> decide
theorem incE_v01 : incE G2 v01 = {e1, e2} := by
  ext e; rw [mem_incE]; rcases edge_enum e with rfl | rfl | rfl <;> decide
theorem incE_v10 : incE G2 v10 = {e2, e3} := by
  ext e; rw [mem_incE]; rcases edge_enum e with rfl | rfl | rfl <;> decide
theorem incE_v11 : incE G2 v11 = {e3} := by
  ext e; rw [mem_incE]; rcases edge_enum e with rfl | rfl | rfl <;> decide

def y0 : ELab G2 2 := fun _ => 0
def y1 : ELab G2 2 := fun e => if e = e1 then 1 else 0
def y2 : ELab G2 2 := fun e => if e = e2 then 1 else 0
def y3 : ELab G2 2 := fun e => if e = e3 then 1 else 0

theorem V00_mem : vertexCl G2 2 v00 y0 ∈ F2 := by
  refine Or.inr (Or.inr ⟨v00, y0, ?_, rfl⟩)
  rw [incE_v00, Finset.sum_singleton]; decide
theorem V01_mem : vertexCl G2 2 v01 y1 ∈ F2 := by
  refine Or.inr (Or.inr ⟨v01, y1, ?_, rfl⟩)
  rw [incE_v01, Finset.sum_pair e12]; decide
theorem V10_mem : vertexCl G2 2 v10 y2 ∈ F2 := by
  refine Or.inr (Or.inr ⟨v10, y2, ?_, rfl⟩)
  rw [incE_v10, Finset.sum_pair e23]; decide
theorem V11_mem : vertexCl G2 2 v11 y3 ∈ F2 := by
  refine Or.inr (Or.inr ⟨v11, y3, ?_, rfl⟩)
  rw [incE_v11, Finset.sum_singleton]; decide
theorem A_mem (e : G2.edgeSet) : edgePos G2 2 e ∈ F2 := Or.inl ⟨e, rfl⟩

abbrev Lit := TVar G2 2 × Bool
def pos (e : G2.edgeSet) (a : ZMod 2) : Lit := ((e, a), true)
def ng (e : G2.edgeSet) (a : ZMod 2) : Lit := ((e, a), false)

abbrev P := 3
abbrev Ln (L : List Lit) : Fm P (TVar G2 2 ⊕ Empty) := disj (L.map litFm)

def l1 := Ln [pos e1 0, pos e1 1]
def l2 := Ln [ng e1 0]
def l3 := Ln [pos e1 1]
def l4 := Ln [ng e1 1, ng e2 0]
def l5 := Ln [ng e2 0]
def l6 := Ln [pos e2 0, pos e2 1]
def l7 := Ln [pos e2 1]
def l8 := Ln [ng e2 1, ng e3 0]
def l9 := Ln [ng e3 0]
def l10 := Ln [pos e3 0, pos e3 1]
def l11 := Ln [pos e3 1]
def l12 := Ln [ng e3 1]
def l13 := Ln []

theorem ne01 : (0 : ZMod 2) ≠ 1 := by decide
theorem ne10 : (1 : ZMod 2) ≠ 0 := by decide
theorem e21 : e2 ≠ e1 := e12.symm
theorem e31 : e3 ≠ e1 := e13.symm
theorem e32 : e3 ≠ e2 := e23.symm

macro "lits" : tactic => `(tactic| (intro a <;> simp [pos, ng, e12, e13, e23, e21, e31, e32, ne01,
  ne10] <;> first | done | aesop (add norm simp [pos, ng, e12, e13, e23, e21, e31, e32, ne01, ne10])))

theorem valid_all : Valid F2 [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13] := by
  have h1 : Valid F2 [l1] := Valid.snoc (L := []) Valid.nil
    (init_lits _ (A_mem e1) _ (fun a => by rw [mem_edgePos]; simp [pos]))
  have h2 : Valid F2 [l1, l2] := Valid.snoc (L := [l1]) h1
    (init_lits _ V00_mem _ (fun a => by rw [vertexCl, incE_v00]; simp [ng, y0]))
  have h3 : Valid F2 [l1, l2, l3] := Valid.snoc (L := [l1, l2]) h2
    (cut_lits [pos e1 0, pos e1 1] [ng e1 0] _ (e1, 0) (by simp [l1]) (by simp [l2])
      (by simp [pos]) (by simp [ng]) (by lits))
  have h4 : Valid F2 [l1, l2, l3, l4] := Valid.snoc (L := [l1, l2, l3]) h3
    (init_lits _ V01_mem _ (fun a => by
      rw [vertexCl, incE_v01]; simp [ng, y1, e12.symm]))
  have h5 : Valid F2 [l1, l2, l3, l4, l5] := Valid.snoc (L := [l1, l2, l3, l4]) h4
    (cut_lits [pos e1 1] [ng e1 1, ng e2 0] _ (e1, 1) (by simp [l3]) (by simp [l4])
      (by simp [pos]) (by simp [ng]) (by lits))
  have h6 : Valid F2 [l1, l2, l3, l4, l5, l6] := Valid.snoc (L := [l1, l2, l3, l4, l5]) h5
    (init_lits _ (A_mem e2) _ (fun a => by rw [mem_edgePos]; simp [pos]))
  have h7 : Valid F2 [l1, l2, l3, l4, l5, l6, l7] := Valid.snoc (L := [l1, l2, l3, l4, l5, l6]) h6
    (cut_lits [pos e2 0, pos e2 1] [ng e2 0] _ (e2, 0) (by simp [l6]) (by simp [l5])
      (by simp [pos]) (by simp [ng]) (by lits))
  have h8 : Valid F2 [l1, l2, l3, l4, l5, l6, l7, l8] :=
    Valid.snoc (L := [l1, l2, l3, l4, l5, l6, l7]) h7
    (init_lits _ V10_mem _ (fun a => by
      rw [vertexCl, incE_v10]; simp [ng, y2, e23.symm]))
  have h9 : Valid F2 [l1, l2, l3, l4, l5, l6, l7, l8, l9] :=
    Valid.snoc (L := [l1, l2, l3, l4, l5, l6, l7, l8]) h8
    (cut_lits [pos e2 1] [ng e2 1, ng e3 0] _ (e2, 1) (by simp [l7]) (by simp [l8])
      (by simp [pos]) (by simp [ng]) (by lits))
  have h10 : Valid F2 [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10] :=
    Valid.snoc (L := [l1, l2, l3, l4, l5, l6, l7, l8, l9]) h9
    (init_lits _ (A_mem e3) _ (fun a => by rw [mem_edgePos]; simp [pos]))
  have h11 : Valid F2 [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] :=
    Valid.snoc (L := [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10]) h10
    (cut_lits [pos e3 0, pos e3 1] [ng e3 0] _ (e3, 0) (by simp [l10]) (by simp [l9])
      (by simp [pos]) (by simp [ng]) (by lits))
  have h12 : Valid F2 [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12] :=
    Valid.snoc (L := [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11]) h11
    (init_lits _ V11_mem _ (fun a => by rw [vertexCl, incE_v11]; simp [ng, y3]))
  exact Valid.snoc (L := [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12]) h12
    (cut_lits [pos e3 1] [ng e3 1] [] (e3, 1) (by simp [l11]) (by simp [l12])
      (by simp [pos]) (by simp [ng]) (by lits))

/-- An explicit refutation, in the same `Refutation` type, of the Tseitin CNF mod 2 on `G_2`
with Xiao's orientation and charge `1` at `(0,0)` (total charge `1 ≠ 0`). -/
def refG2 : Refutation 3 F2 Empty where
  lines := [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13]
  valid := valid_all
  last := ⟨l13, rfl, Eqv.refl _⟩

theorem refG2_depth : refG2.depth = 1 := by
  simp [Refutation.depth, refG2, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, Fm.depth,
    litFm, pos, ng]

theorem refG2_size : refG2.size = 38 := by
  simp [Refutation.size, refG2, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, Fm.size,
    litFm, pos, ng]

end Rev
#print axioms Rev.refG2
#print axioms Rev.refG2_depth
-- the refutation lives in exactly the type of the final theorem's `R` at b = 2, q = 2, p = 3
example : SP363.Refutation 3 (SP362.tseitin (SP364.Gb 2) 2 (SP362B.toO (SP364.lexOrient 2)) Rev.chg) Empty :=
  Rev.refG2
