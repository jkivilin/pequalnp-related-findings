import Mathlib
import PEqualNP.Library.Machines.ComposeRun

/-
  tm2-combinators/Glue.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_097c6f20.
-/

/-!
# Composition for `ComputableWithin` and `DecidableWithin`

The house notions of `Defs/CircuitLowerBounds` bound the steps by a function of the input
itself. The library's `comp_run` is the run of the composite of two machines on one input;
here it is packaged for those notions.
-/

namespace SP84.Glue

open Turing PEqualNP.Library.Machines PEqualNP.CircuitLowerBounds

/-- Composition: the first machine, a transfer linear in the middle encoding, the second. -/
theorem within_comp {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool)
    (ec : γ → List Bool) (f : α → β) (g : β → γ) (T1 : α → ℕ) (T2 : β → ℕ)
    (h1 : ComputableWithin ea eb f T1) (h2 : ComputableWithin eb ec g T2) :
    ComputableWithin ea ec (fun a => g (f a))
      (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a)) := by
  classical
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x => c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (c2.tm.Γ c2.tm.k₀) :=
    if h : Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (c2.tm.Γ c2.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  have key : ∀ a, ∃ n, n ≤ T1 a + (2 * (eb (f a)).length + 2) + T2 (f a) ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
    intro a
    obtain ⟨r1⟩ := hc1 a
    obtain ⟨r2⟩ := hc2 (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)) := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2' : (flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
      rw [hφ]; exact r2.evals_in_steps
    obtain ⟨n, hn, -, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2'
    refine ⟨n, hn.trans ?_, hrun⟩
    have b1 := r1.steps_le_m
    have b2 := r2.steps_le_m
    simp only [List.length_map]
    omega
  exact ⟨⟨comp c1.tm c2.tm φ d, c1.inputAlphabet, c2.outputAlphabet⟩, fun a =>
    ⟨⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
      (Classical.choose_spec (key a)).1⟩⟩⟩

/-- A larger time bound. -/
theorem within_mono {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (T T' : α → ℕ) (h : ComputableWithin ea eb f T) (hT : ∀ a, T a ≤ T' a) :
    ComputableWithin ea eb f T' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun a => ?_⟩
  obtain ⟨r⟩ := hc a
  exact ⟨⟨⟨r.steps, r.evals_in_steps⟩, r.steps_le_m.trans (hT a)⟩⟩

/-- Deciding is computing the answer bit. -/
theorem dec_iff {α : Type} (ea : α → List Bool) (S : Set α) (T : α → ℕ) :
    DecidableWithin ea S T ↔ ∃ fb : α → Bool, (∀ a, a ∈ S ↔ fb a = true) ∧
      ComputableWithin ea Computability.encodeBool fb T := by
  constructor
  · rintro ⟨fb, c, h1, h2⟩
    exact ⟨fb, h1, c, h2⟩
  · rintro ⟨fb, h1, c, h2⟩
    exact ⟨fb, c, h1, h2⟩

/-- A computation followed by a decision. -/
theorem within_dec {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (S : Set β) (T1 : α → ℕ) (T2 : β → ℕ) (h1 : ComputableWithin ea eb f T1)
    (h2 : DecidableWithin eb S T2) :
    DecidableWithin ea {a | f a ∈ S}
      (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a)) := by
  obtain ⟨fb, hfb, hc⟩ := (dec_iff eb S T2).mp h2
  exact (dec_iff ea _ _).mpr ⟨fun a => fb (f a), fun a => hfb (f a),
    within_comp ea eb Computability.encodeBool f fb T1 T2 h1 hc⟩

/-- Polynomial time in the length of the encoding, as a bound on the input. -/
theorem within_of_poly {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (h : PEqualNP.Library.ComputableInPolyTime ea eb f) :
    ∃ p : Polynomial ℕ, ComputableWithin ea eb f (fun a => p.eval (ea a).length) := by
  obtain ⟨c⟩ := h
  exact ⟨c.time, ⟨c.tm, c.inputAlphabet, c.outputAlphabet⟩, fun a => ⟨c.outputsFun a⟩⟩

end SP84.Glue

#print axioms SP84.Glue.within_comp
#print axioms SP84.Glue.within_dec
#print axioms SP84.Glue.within_of_poly

-- End of tm2-combinators/Glue.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_097c6f20
