import SP319.Count
import SP314.ModelB10

/-
  e1e5d782adbc/sp319/lean/N10.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_6c18ba19.
-/

/-!
# The normal-basis count for every field with 1024 elements
-/

namespace SP319

/-- An element of order 11 in the model field. -/
def g10 : SP314.B10.F := some 93

set_option maxRecDepth 100000 in
theorem g10_pow : g10 ^ (10 + 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem g10_indep : ∀ s : Finset (Fin 10), s.Nonempty → Phi 10 g10 s ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem g10_distinct : ∀ i : Fin 11, ∀ j : Fin 11, g10 ^ i.val = g10 ^ j.val → i = j := by decide +kernel

theorem good10 : Good 10 g10 :=
  ⟨g10_pow, g10_indep, fun i j hi hj h => by
    have := g10_distinct ⟨i, by omega⟩ ⟨j, by omega⟩ h
    exact congrArg Fin.val this⟩

/-- **Every field with `2^10` elements.** There is `g` with `g^11 = 1` such that `g, g^2, ..., g^10` are
independent over `F_2`, and in these coordinates every point `(x, y)` of the product graph is kept on the
graph by at least `1 + #{k : x_k = y_k = 0}` nonzero multipliers. -/
theorem normal10 (K : Type) [Field K] [Fintype K] [DecidableEq K] (hK : Fintype.card K = 2 ^ 10) :
    ∃ g : K, Good 10 g ∧ ∀ x y : Finset (Fin 10), ∃ A : Finset K,
      (∀ a ∈ A, a ≠ 0 ∧ Works 10 g x y a) ∧ 1 + (Finset.univ \ (x ∪ y)).card ≤ A.card := by
  have e : SP314.B10.F ≃+* K := FiniteField.ringEquivOfCardEq (SP314.B10.card_F.trans hK.symm)
  have hg : Good 10 (e g10) := good_map (e : SP314.B10.F →+* K) e.injective 10 g10 good10
  refine ⟨e g10, hg, fun x y => ?_⟩
  obtain ⟨A, hA, hc⟩ := normal_count 10 (e g10) hg x y
  exact ⟨A, fun a ha => ⟨(hA a ha).1.ne_zero, (hA a ha).2⟩, hc⟩

end SP319

#print axioms SP319.normal10

-- End of e1e5d782adbc/sp319/lean/N10.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_6c18ba19
