import Mathlib

/-
  nexp-cards/rungs/b9ccbf08171e/sp334/lean/BalancedForms_check.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_791efbae.
-/

/-!
Side project 334, card b9ccbf08171e: the two algebraic lemmas behind the 2pq answer.

`F` is a finite field mapping into `K` (think `F = F2(u_i/u_j)`), `K` has `2 = 0`, and
`B : K → K → ZMod 2` is alternating and `F`-balanced: `B (c x) y = B x (c y)`.

* `opp_excl`: `B x (c x) = 0` for every `c` in `F` (square root in `F`, then alternation).
  For `B = T(u_i,u_j,-,-)` and `x = u_k`, `c = u_l/u_k ∈ F` this is the opposite-ratio exclusion.
* `radical_mul`: the radical of `B` is closed under multiplication by `F`.
* `index_two_vanish`: if `B` is biadditive, `u` lies in its radical and `K` is spanned over `F`
  by `u` and one further vector `v` (index 2), then `B = 0`.
-/

namespace SP334

variable {K F : Type*} [Field K] [Field F] [Finite F] [Algebra F K]

theorem exists_mul_self_eq (h2 : (2 : K) = 0) (c : F) : ∃ s : F, s * s = c := by
  have hF : (2 : F) = 0 := by
    apply (algebraMap F K).injective
    rw [map_ofNat, h2, map_zero]
  have hinj : Function.Injective (fun s : F => s * s) := by
    intro a b hab
    simp only at hab
    have e : (a + b) * (a + b) = 0 := by
      have : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by ring
      rw [this, hab, hF]
      have : b * b + b * b = 2 * (b * b) := by ring
      rw [this, hF]
      ring
    have hab0 : a + b = 0 := mul_self_eq_zero.mp e
    have hb : b + b = 0 := by
      have : b + b = 2 * b := by ring
      rw [this, hF, zero_mul]
    calc a = (a + b) - b := by ring
      _ = -b := by rw [hab0, zero_sub]
      _ = b := by
        have : -b = -b + (b + b) := by rw [hb, add_zero]
        rw [this]
        ring
  exact Finite.injective_iff_surjective.mp hinj c

theorem opp_excl (h2 : (2 : K) = 0) (B : K → K → ZMod 2)
    (halt : ∀ x, B x x = 0)
    (hbal : ∀ c : F, ∀ x y, B (algebraMap F K c * x) y = B x (algebraMap F K c * y))
    (c : F) (x : K) : B x (algebraMap F K c * x) = 0 := by
  obtain ⟨s, hs⟩ := exists_mul_self_eq (K := K) h2 c
  rw [← hs, map_mul, mul_assoc, ← hbal s x (algebraMap F K s * x)]
  exact halt _

omit [Finite F] in
/-- The radical is closed under `F`: with `u = u_i` (in the radical of `B_ij` by alternation of `T`)
and `c u_i = u_k`, this kills every 4-set with `u_k/u_i ∈ F2(u_i/u_j)` (adjacent-ratio exclusion). -/
theorem radical_mul (B : K → K → ZMod 2)
    (hbal : ∀ c : F, ∀ x y, B (algebraMap F K c * x) y = B x (algebraMap F K c * y))
    (u : K) (hu : ∀ y, B u y = 0) (c : F) (y : K) : B (algebraMap F K c * u) y = 0 := by
  rw [hbal, hu]

theorem index_two_vanish (h2 : (2 : K) = 0) (B : K → K → ZMod 2)
    (hadd1 : ∀ x x' y, B (x + x') y = B x y + B x' y)
    (hadd2 : ∀ x y y', B x (y + y') = B x y + B x y')
    (halt : ∀ x, B x x = 0)
    (hbal : ∀ c : F, ∀ x y, B (algebraMap F K c * x) y = B x (algebraMap F K c * y))
    (u v : K) (hu : ∀ y, B u y = 0)
    (hspan : ∀ y : K, ∃ a b : F, y = algebraMap F K a * u + algebraMap F K b * v) :
    ∀ x y, B x y = 0 := by
  have hneg : ∀ a : ZMod 2, -a = a := by decide
  have hsymm : ∀ x y, B x y = B y x := by
    intro x y
    have h := halt (x + y)
    rw [hadd1, hadd2, hadd2, halt x, halt y, zero_add, add_zero] at h
    rw [eq_neg_of_add_eq_zero_left h, hneg]
  have hrad : ∀ (a : F) (y : K), B (algebraMap F K a * u) y = 0 := by
    intro a y
    rw [hbal, hu]
  intro x y
  obtain ⟨a, b, rfl⟩ := hspan x
  obtain ⟨c, d, rfl⟩ := hspan y
  rw [hadd1, hrad, zero_add, hadd2]
  have t1 : B (algebraMap F K b * v) (algebraMap F K c * u) = 0 := by
    rw [hsymm, hrad]
  have t2 : B (algebraMap F K b * v) (algebraMap F K d * v) = 0 := by
    rw [hbal, ← mul_assoc, ← map_mul]
    exact opp_excl h2 B halt hbal (b * d) v
  rw [t1, t2, add_zero]

end SP334

#print axioms SP334.exists_mul_self_eq
#print axioms SP334.opp_excl
#print axioms SP334.radical_mul
#print axioms SP334.index_two_vanish

-- End of nexp-cards/rungs/b9ccbf08171e/sp334/lean/BalancedForms_check.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_791efbae
