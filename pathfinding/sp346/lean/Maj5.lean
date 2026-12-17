import PEqualNP.Defs.BinaryCircuit

/-
  pathfinding/sp346/lean/Maj5.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_577c87b0.
-/

/-!
# Majority of five has a 9-gate circuit over the full binary basis

The circuit was found by SAT (side project 346, D4); 8 gates were refuted by three solvers.
-/

namespace SP346Maj5

open PEqualNP.MetaComplexity

def maj5 (x : Fin 5 → Bool) : Bool := decide (3 ≤ (List.ofFn x).count true)

/-- Wires 5..13: a = x0 ⊕ x1, b = x4 ⊕ a, c = x1 ⊕ b, d = x2 ⊕ x3, e = x2 ⊕ b, (a ∨ c) ∧ (d ∨ e), b ⊕ that. -/
def maj5Circuit : BinaryCircuit :=
  { gates := [
      ⟨xor, 0, 1⟩, ⟨xor, 4, 5⟩, ⟨xor, 1, 6⟩, ⟨xor, 2, 3⟩, ⟨xor, 2, 6⟩,
      ⟨or, 5, 7⟩, ⟨or, 8, 9⟩, ⟨and, 10, 11⟩, ⟨xor, 6, 12⟩],
    output := 13 }

theorem maj5_le_9 : HasBinarySize 5 maj5 9 :=
  ⟨maj5Circuit, le_refl _, by decide⟩

end SP346Maj5

-- End of pathfinding/sp346/lean/Maj5.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_577c87b0
