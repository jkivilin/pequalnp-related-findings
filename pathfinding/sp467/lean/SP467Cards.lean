import PEqualNP.Defs.ProofComplexityLin
import PEqualNP.Defs.ProofComplexityBit
import PEqualNP.Defs.ProofComplexityLift
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-
  pathfinding/sp467/lean/SP467Cards.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_cde5425e.
-/

/-!
# SP467 draft statements (Props only; nothing here is proved or claimed)

The depth-labelled derivation is repeated from `SP467Depth.lean` so that this file stands alone.
-/

namespace SP467Cards

open PEqualNP.ProofComplexity

inductive IsLinDerivationD {V : Type} [DecidableEq V] (F : Set (LinClause V)) :
    List (LinClause V × ℕ) → Prop
  | nil : IsLinDerivationD F []
  | ax {π : List (LinClause V × ℕ)} {C : LinClause V} (d : ℕ) :
      IsLinDerivationD F π → C ∈ F → IsLinDerivationD F ((C, d) :: π)
  | res {π : List (LinClause V × ℕ)} {C D R : LinClause V} {c d e : ℕ} :
      IsLinDerivationD F π → (C, c) ∈ π → (D, d) ∈ π → IsLinResolvent C D R →
      c + 1 ≤ e → d + 1 ≤ e → IsLinDerivationD F ((R, e) :: π)
  | weak {π : List (LinClause V × ℕ)} {C D : LinClause V} {c e : ℕ} :
      IsLinDerivationD F π → (C, c) ∈ π → (∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D) →
      c ≤ e → IsLinDerivationD F ((D, e) :: π)

def IsLinRefutationDepth {V : Type} [DecidableEq V] (F : Set (Clause V)) (π : List (LinClause V))
    (d : ℕ) : Prop :=
  ∃ σ : List (LinClause V × ℕ), σ.map Prod.fst = π ∧
    IsLinDerivationD ((fun C => linOfClause C) '' F) σ ∧ ∃ e ≤ d, ((∅ : LinClause V), e) ∈ σ

/-- Cited (Byramji and Impagliazzo, arXiv 2511.20023, Theorem 1.1): a Res(⊕) refutation of bit
pigeonhole with `m > n = 2 ^ l` pigeons, of size `S` and depth `D`, has
`D * sqrt (log S) = Ω(n ^ 1.5)`. -/
def BitPHPDepthSize : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ l₀ : ℕ, ∀ (m l : ℕ) (π : List (LinClause (Fin m × Fin l))) (d : ℕ),
    l₀ ≤ l → 2 ^ l < m → IsLinRefutationDepth (BPHP m l) π d →
    c * ((2 : ℝ) ^ l) ^ ((3 : ℝ) / 2) ≤ (d : ℝ) * Real.sqrt (Real.log (π.length : ℝ))

/-- The unrestricted rung for comparison: the recorded L-pcx-036 has this shape with no depth. -/
def BitPHPUnrestricted : Prop :=
  ∀ (l : ℕ) (π : List (LinClause (Fin (2 ^ l + 1) × Fin l))), 32 ≤ l →
    IsLinRefutation (BPHP (2 ^ l + 1) l) π →
    Real.exp ((2 : ℝ) ^ l / (32768 * (l : ℝ) ^ 2)) < (π.length : ℝ)

/-- An extension, by hand, of Itsykson, Podolskii and Shekhovtsov, CCC 2026, Theorem 7.4. The printed
theorem is for the clause-wise lifted CNF `φ ∘ g` with any 1-stifling gadget `g`; here the gadget is
the inner product on two pairs of bits and `G` is any clause set with `IsIPLiftOf F G` (the form
L-pcx-074 uses). The extension needs the cited width-to-rank lifting (their Theorem 7.2) for search
problems, which is unchecked. Size is the number of lines, at least the number of DAG nodes. -/
def LiftQuadratic : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V)) (G : Set (Clause (V × Fin 4)))
    (π : List (LinClause (V × Fin 4))) (w : ℕ),
    (∀ ρ : List (Clause V), IsRefutation F ρ → ∃ C ∈ ρ, w ≤ C.card) →
    IsIPLiftOf F G → IsLinRefutation G π → w * (w + 1) ≤ 2 * π.length

end SP467Cards

-- End of pathfinding/sp467/lean/SP467Cards.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_cde5425e
