import SP271.Within
import SP271.Bits

/-
  machine-kit/SP271/Closure.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_122bfde0.
-/

/-!
# Boolean closure for the polynomial-time notions of `Defs.Base`

For sets over any type with a binary encoding (through the per-input forms), and for relations on pairs of
strings in the two-letter encoding `encodePair` (through the string algebra `PT`).
-/

namespace SP271

open PEqualNP.Library SP271.Machines PEqualNP.CircuitLowerBounds

/-! ## Sets with a binary encoding -/

theorem dipt_bool {α : Type} (ea : α → List Bool) (S1 S2 : Set α)
    (h1 : DecidableInPolyTime ea S1) (h2 : DecidableInPolyTime ea S2) (P : Prop → Prop → Prop)
    (op : Bool → Bool → Bool) (hop : ∀ a b : Bool, P (a = true) (b = true) ↔ op a b = true) :
    DecidableInPolyTime ea {a | P (a ∈ S1) (a ∈ S2)} := by
  obtain ⟨p1, w1⟩ := (decWithin_poly_iff ea S1).mpr h1
  obtain ⟨p2, w2⟩ := (decWithin_poly_iff ea S2).mpr h2
  refine (decWithin_poly_iff ea _).mp
    ⟨p1 + p2 + Polynomial.C 22 * Polynomial.X + Polynomial.C 51, ?_⟩
  refine within_mono ea _ _ _ (within_bool ea S1 S2 _ _ w1 w2 P op hop) (fun a => ?_)
  simp

theorem dipt_inter {α : Type} (ea : α → List Bool) (S1 S2 : Set α)
    (h1 : DecidableInPolyTime ea S1) (h2 : DecidableInPolyTime ea S2) :
    DecidableInPolyTime ea (S1 ∩ S2) :=
  dipt_bool ea S1 S2 h1 h2 (fun p q => p ∧ q) (· && ·) (fun a b => by simp)

theorem dipt_union {α : Type} (ea : α → List Bool) (S1 S2 : Set α)
    (h1 : DecidableInPolyTime ea S1) (h2 : DecidableInPolyTime ea S2) :
    DecidableInPolyTime ea (S1 ∪ S2) :=
  dipt_bool ea S1 S2 h1 h2 (fun p q => p ∨ q) (· || ·) (fun a b => by simp)

theorem dipt_compl {α : Type} (ea : α → List Bool) (S : Set α)
    (h : DecidableInPolyTime ea S) : DecidableInPolyTime ea Sᶜ := by
  obtain ⟨p, w⟩ := (decWithin_poly_iff ea S).mpr h
  refine (decWithin_poly_iff ea _).mp ⟨p + Polynomial.C 8, ?_⟩
  refine within_mono ea _ _ _ (within_compl ea S _ w) (fun a => ?_)
  simp

/-- P is closed under intersection, union and complement. -/
theorem P_inter {L1 L2 : Language Bool} (h1 : L1 ∈ P) (h2 : L2 ∈ P) : L1 ⊓ L2 ∈ P :=
  dipt_inter (fun x : List Bool => x) L1 L2 h1 h2

theorem P_union {L1 L2 : Language Bool} (h1 : L1 ∈ P) (h2 : L2 ∈ P) : L1 + L2 ∈ P :=
  dipt_union (fun x : List Bool => x) L1 L2 h1 h2

theorem P_compl {L : Language Bool} (h : L ∈ P) : Lᶜ ∈ P :=
  dipt_compl (fun x : List Bool => x) L h

/-! ## Relations on pairs of strings -/

/-- A pair decider read on the string code. -/
theorem PT.of_pair_dec {fR : List Bool × List Bool → Bool}
    (h : ComputableInPolyTime encodePair Computability.encodeBool fR) :
    PT (fun z => [fR (fstS z, sndS z)]) :=
  PT.of_pair (H := fun p => [fR p]) (cpt_of_bool h)

/-- A one-bit string function gives a pair decider. -/
theorem pair_dec_of_PT {b : List Bool → Bool} (h : PT (fun z => [b z])) :
    DecidableInPolyTime encodePair {p : List Bool × List Bool | b (pr p.1 p.2) = true} := by
  refine ⟨fun p => b (pr p.1 p.2), fun _ => Iff.rfl, ?_⟩
  obtain ⟨c⟩ := cpt_comp cpt_mkpair h
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

/-- A one-bit string function gives a language in P. -/
theorem P_of_PT {b : List Bool → Bool} (h : PT (fun z => [b z])) :
    ({x : List Bool | b x = true} : Language Bool) ∈ P := by
  refine ⟨b, fun _ => Iff.rfl, ?_⟩
  obtain ⟨c⟩ := h
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

theorem dipt_pair_bool (R1 R2 : Set (List Bool × List Bool))
    (h1 : DecidableInPolyTime encodePair R1) (h2 : DecidableInPolyTime encodePair R2)
    (P : Prop → Prop → Prop) (op : Bool → Bool → Bool)
    (hop : ∀ a b : Bool, P (a = true) (b = true) ↔ op a b = true) :
    DecidableInPolyTime encodePair {p | P (p ∈ R1) (p ∈ R2)} := by
  obtain ⟨f1, hf1, c1⟩ := h1
  obtain ⟨f2, hf2, c2⟩ := h2
  have hb : PT (fun z => [op (f1 (fstS z, sndS z)) (f2 (fstS z, sndS z))]) := by
    have hand : ∀ o : Bool → Bool → Bool, PT (fun z =>
        if f1 (fstS z, sndS z) = true then [o true (f2 (fstS z, sndS z))]
        else [o false (f2 (fstS z, sndS z))]) := fun o =>
      PT.ite (PT.of_pair_dec c1)
        ((PT.map (fun x => o true x)).comp (PT.of_pair_dec c2))
        ((PT.map (fun x => o false x)).comp (PT.of_pair_dec c2))
    refine (hand op).congr (fun z => ?_)
    cases f1 (fstS z, sndS z) <;> simp
  obtain ⟨f, hf, c⟩ := pair_dec_of_PT hb
  refine ⟨f, fun p => ?_, c⟩
  rw [← hf p]
  show P (p ∈ R1) (p ∈ R2) ↔ _
  rw [propext (hf1 p), propext (hf2 p), hop]
  simp

theorem dipt_pair_inter (R1 R2 : Set (List Bool × List Bool))
    (h1 : DecidableInPolyTime encodePair R1) (h2 : DecidableInPolyTime encodePair R2) :
    DecidableInPolyTime encodePair (R1 ∩ R2) :=
  dipt_pair_bool R1 R2 h1 h2 (fun p q => p ∧ q) (· && ·) (fun a b => by simp)

theorem dipt_pair_union (R1 R2 : Set (List Bool × List Bool))
    (h1 : DecidableInPolyTime encodePair R1) (h2 : DecidableInPolyTime encodePair R2) :
    DecidableInPolyTime encodePair (R1 ∪ R2) :=
  dipt_pair_bool R1 R2 h1 h2 (fun p q => p ∨ q) (· || ·) (fun a b => by simp)

theorem dipt_pair_compl (R : Set (List Bool × List Bool))
    (h : DecidableInPolyTime encodePair R) : DecidableInPolyTime encodePair Rᶜ := by
  have := dipt_pair_bool R R h h (fun p _ => ¬ p) (fun a _ => !a) (fun a b => by simp)
  exact this

end SP271

#print axioms SP271.dipt_bool
#print axioms SP271.P_compl
#print axioms SP271.dipt_pair_bool
#print axioms SP271.dipt_pair_compl
#print axioms SP271.P_of_PT

-- End of machine-kit/SP271/Closure.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_122bfde0
