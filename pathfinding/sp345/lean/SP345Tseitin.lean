import PEqualNP.Defs.ProofComplexityGeneral
import Mathlib.Combinatorics.SimpleGraph.Finite

/-
  pathfinding/sp345/lean/SP345Tseitin.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_73f66acf.
-/

/-!
Draft of a Tseitin definition for the hub (card C2 of side project 345), with the negative
control of Braun's Remark 9.4 (arXiv 2609.23015) as a statement. Variables are the edges of a
simple graph on `Fin n`; vertex `v` with charge `χ v` forbids every assignment to its incident
edges whose parity differs from `χ v`, one clause per forbidden assignment.
-/

namespace SP345

open PEqualNP.ProofComplexity MvPolynomial

/-- The edges at `v`. -/
def incEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    Finset G.edgeSet :=
  Finset.univ.filter (fun e => v ∈ (e : Sym2 (Fin n)))

/-- Tseitin mod 2 on `G` with charges `χ`. -/
def tseitin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (χ : Fin n → Bool) :
    Set (Clause G.edgeSet) :=
  {C | ∃ (v : Fin n) (a : G.edgeSet → Bool),
    ((incEdges G v).filter (fun e => a e = true)).card % 2 ≠ (if χ v then 1 else 0) ∧
    C = (incEdges G v).image (fun e => (e, !(a e)))}

/-- Remark 9.4, Tseitin case: odd total charge and maximum degree at most `d` give a
polynomial calculus refutation over `ZMod 2` of degree `d`. -/
def TseitinNegativeControl : Prop :=
  ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (χ : Fin n → Bool),
    1 ≤ d → (∀ v, G.degree v ≤ d) →
    (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1 →
    PCRefutable (cnfSystem (tseitin G χ)) d

theorem tseitin_clause_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (χ : Fin n → Bool) (C : Clause G.edgeSet) (hC : C ∈ tseitin G χ) :
    ∃ v, C.card = G.degree v := by
  obtain ⟨v, a, -, rfl⟩ := hC
  refine ⟨v, ?_⟩
  rw [Finset.card_image_of_injective _ (fun e e' h => by simpa using congrArg Prod.fst h)]
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  have hmap : (incEdges G v).map (Function.Embedding.subtype _) = G.incidenceFinset v := by
    ext e
    simp only [incEdges, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, SimpleGraph.mem_incidenceFinset,
      SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e', hv, rfl⟩
      exact ⟨e'.2, hv⟩
    · rintro ⟨he, hv⟩
      exact ⟨⟨e, he⟩, hv, rfl⟩
  rw [← hmap, Finset.card_map]

end SP345

-- End of pathfinding/sp345/lean/SP345Tseitin.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_73f66acf
