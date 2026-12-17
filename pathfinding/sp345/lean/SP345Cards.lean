import PEqualNP.Defs.ProofComplexityLin
import PEqualNP.Defs.ProofComplexityBit
import PEqualNP.Defs.ProofComplexityPC
import PEqualNP.Defs.ProofComplexityChain
import PEqualNP.Defs.ProofComplexityGeneral
import PEqualNP.Defs.Expanders
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Dimension.Finrank

/-
  pathfinding/sp345/lean/SP345Cards.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_bb65d61c.
-/

/-! Card statements of side project 345 (CARDS.md), as propositions, to check that they
elaborate on the hub definitions. Nothing here is proved. -/

namespace SP345.Cards

open PEqualNP.ProofComplexity PEqualNP.Expanders MvPolynomial

def C3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ π : List (LinClause (Fin (n + 1) × Fin n)),
      IsLinRefutation (PHP (n + 1) n) π → Real.exp (c * n) ≤ π.length

def C4 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
    ∀ π : List (LinClause (Fin (2 ^ l + 1) × Fin l)),
      IsLinRefutation (BPHP (2 ^ l + 1) l) π → Real.exp (c * 2 ^ l) ≤ π.length

def C5 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (I : Set (LinClause V)) (J : Type) [Fintype J]
    (A : J → LinClause V) (F : Set (MvPolynomial V (ZMod 2))) (w h k : ℕ)
    (U : Submodule (ZMod 2) (MvPolynomial V (ZMod 2))) (π : List (LinClause V)),
    (∀ j, (A j).card ≤ w) →
    (∀ C ∈ I, ∃ j, ∀ a : V → Bool, LinClauseSat a (A j) → LinClauseSat a C) →
    (∀ v : V, X v * X v + X v ∈ F) →
    (∀ j, (∏ q ∈ A j, ((∑ v ∈ q.1, X v) + if q.2 = true then 1 else 0)) ∈ F) →
    1 ≤ h → 1 ≤ k → h * (k + 1) + 1 ≤ Fintype.card V →
    (∀ f ∈ U, f.totalDegree ≤ k) →
    (∀ f ∈ U, f ≠ 0 → ¬ PCDerivable F (k * (max (2 * h + w) (4 * h + 1) + 1)) f) →
    IsLinDerivation I π → (∅ : LinClause V) ∈ π →
    Module.finrank (ZMod 2) U ≤
      (3 * π.length + Fintype.card J) * (Fintype.card V - h * (k + 1) - 1 + k).choose k

def C6 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (I : Set (LinClause V)) (w D : ℕ)
    (π : List (LinClause V)),
    (∀ C ∈ I, C.card ≤ w) → 32 * w ≤ D → 32 ≤ D →
    ¬ PCRefutable {p | (∃ v : V, p = X v * X v + X v) ∨
        ∃ C ∈ I, p = ∏ q ∈ C, ((∑ v ∈ q.1, X v) + if q.2 = true then 1 else 0)} D →
    IsLinDerivation I π → (∅ : LinClause V) ∈ π →
    Real.exp (c * (D : ℝ) ^ 2 / Fintype.card V) ≤ π.length

def C7 : Prop :=
  ∀ (m l k B : ℕ) (f : MvPolynomial (Fin m × Fin l) (ZMod 2)), 2 ≤ l → 1 ≤ k →
    k ≤ B → 4 * (k - 1) < 2 ^ l → 2 * B ≤ 2 ^ l + 1 → f ≠ 0 → IsRowLinear m l k f →
    ¬ PCDerivable (bitPHPSystem m l) B f

def C8a : Prop :=
  ∀ (σ : Type) (F : Set (MvPolynomial σ (ZMod 2))) (L : MvPolynomial σ (ZMod 2)),
    L ∈ F → L + 1 ∈ F → L.totalDegree ≤ 1 → PCRefutable F 1

def C8b : Prop :=
  ∀ (σ : Type) (F : Set (MvPolynomial σ (ZMod 2))) (B : ℕ)
    (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))), PCRefutable F B →
    (∀ f ∈ U, f.totalDegree ≤ B) → (∀ f ∈ U, f ≠ 0 → ¬ PCDerivable F B f) → U = ⊥

def C9 : Prop :=
  ∀ N : ℕ, 1 ≤ N → PCRefutable (funPHPSystem (N + 1) N) ((N + 1) / 2 + 1)

end SP345.Cards

-- End of pathfinding/sp345/lean/SP345Cards.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_bb65d61c
