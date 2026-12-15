import SP319.Count
import SP319.ModelB4

/-
  e1e5d782adbc/sp319/lean/N4.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_7e01586c.
-/

/-!
# The normal-basis count for every field with 16 elements
-/

namespace SP319

/-- An element of order 5 in the model field. -/
def g4 : B4.F := some 3

set_option maxRecDepth 100000 in
theorem g4_pow : g4 ^ (4 + 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem g4_indep : ∀ s : Finset (Fin 4), s.Nonempty → Phi 4 g4 s ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem g4_distinct : ∀ i : Fin 5, ∀ j : Fin 5, g4 ^ i.val = g4 ^ j.val → i = j := by decide +kernel

theorem good4 : Good 4 g4 :=
  ⟨g4_pow, g4_indep, fun i j hi hj h => by
    have := g4_distinct ⟨i, by omega⟩ ⟨j, by omega⟩ h
    exact congrArg Fin.val this⟩

/-- **Every field with `2^4` elements.** There is `g` with `g^5 = 1` such that `g, g^2, g^3, g^4` are
independent over `F_2`, and in these coordinates every point `(x, y)` of the product graph is kept on the
graph by at least `1 + #{k : x_k = y_k = 0}` nonzero multipliers. -/
theorem normal4 (K : Type) [Field K] [Fintype K] [DecidableEq K] (hK : Fintype.card K = 2 ^ 4) :
    ∃ g : K, Good 4 g ∧ ∀ x y : Finset (Fin 4), ∃ A : Finset K,
      (∀ a ∈ A, a ≠ 0 ∧ Works 4 g x y a) ∧ 1 + (Finset.univ \ (x ∪ y)).card ≤ A.card := by
  have e : B4.F ≃+* K := FiniteField.ringEquivOfCardEq (B4.card_F.trans hK.symm)
  have hg : Good 4 (e g4) := good_map (e : B4.F →+* K) e.injective 4 g4 good4
  refine ⟨e g4, hg, fun x y => ?_⟩
  obtain ⟨A, hA, hc⟩ := normal_count 4 (e g4) hg x y
  exact ⟨A, fun a ha => ⟨(hA a ha).1.ne_zero, (hA a ha).2⟩, hc⟩

end SP319

#print axioms SP319.normal4

-- End of e1e5d782adbc/sp319/lean/N4.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_7e01586c
