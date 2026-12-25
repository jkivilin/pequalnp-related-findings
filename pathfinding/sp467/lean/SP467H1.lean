import PEqualNP.Defs.ProofComplexityLin
import PEqualNP.Defs.ProofComplexityLift

/-
  pathfinding/sp467/lean/SP467H1.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_171d1b28.
-/

/-!
# SP467: proposed statement, a quadratic size bound for every inner-product lift (Prop only)
-/

namespace SP467H1

open PEqualNP.ProofComplexity

/-- If every resolution refutation of `F` has a line with at least `w` literals, every Res(⊕)
refutation of any `G` with `IsIPLiftOf F G` has at least `w ^ 2 / c` lines, for one constant `c`. -/
def LiftQuadratic : Prop :=
  ∃ c : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V))
    (G : Set (Clause (V × Fin 4))) (π : List (LinClause (V × Fin 4))) (w : ℕ),
    (∀ ρ : List (Clause V), IsRefutation F ρ → ∃ C ∈ ρ, w ≤ C.card) →
    IsIPLiftOf F G → IsLinRefutation G π → w * w ≤ c * π.length

end SP467H1

-- End of pathfinding/sp467/lean/SP467H1.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_171d1b28
