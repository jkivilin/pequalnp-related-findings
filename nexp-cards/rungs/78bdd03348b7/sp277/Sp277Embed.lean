import Mathlib

/-
  nexp-cards/rungs/78bdd03348b7/sp277/Sp277Embed.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_bcb5bf75.
-/

/-!
# sp277: a uniquely satisfiable predicate hidden inside a scrambled product graph

`K` is any field (the case of interest is `K = GF(2^n)` viewed as `F_2^n`), `p : K → K → K` is any
map with `p 0 y = 0` (the case of interest is the coordinatewise product `x ∘ y` in a fixed
`F_2`-basis), and `D : K → Prop` is any predicate (a circuit on `n` input bits).

The gate list `E_D` accepts `(x, y, z)` iff
`(x = 0 ∧ z = 0) ∨ (x ≠ 0 ∧ D ((z - p x y) / x))`.

* `accept_iff`  : if `w` is the only point where `D` holds, `E_D` accepts exactly the points with
  `z - x * w = p x y`, i.e. the preimage of the graph `{z = p x y}` under the linear bijection
  `shear w : (x, y, z) ↦ (x, y, z - x * w)`.
* `accept_eq_preimage` : the same, as an equality of sets.
* `decode`      : any accepted point with `x ≠ 0` gives `w = (z - p x y) / x`.
* `accept_unsat`: if `D` never holds, `E_D` accepts exactly `{x = 0 ∧ z = 0}`.
* `shear₂`      : for `K` an `F_2`-algebra, the shear is an `F_2`-linear equivalence.
-/

namespace Sp277

variable {K : Type*} [Field K]

/-- Acceptance condition of the gate list `E_D`. -/
def Accept (D : K → Prop) (p : K → K → K) (u : K × K × K) : Prop :=
  (u.1 = 0 ∧ u.2.2 = 0) ∨ (u.1 ≠ 0 ∧ D ((u.2.2 - p u.1 u.2.1) / u.1))

/-- The product graph `{(x, y, z) | z = p x y}`. -/
def Graph (p : K → K → K) : Set (K × K × K) := {u | u.2.2 = p u.1 u.2.1}

/-- The shear `(x, y, z) ↦ (x, y, z - x * w)` as a `K`-linear equivalence. -/
def shear (w : K) : (K × K × K) ≃ₗ[K] (K × K × K) where
  toFun u := (u.1, u.2.1, u.2.2 - u.1 * w)
  invFun u := (u.1, u.2.1, u.2.2 + u.1 * w)
  map_add' u v := by
    ext <;> simp
    ring
  map_smul' c u := by
    ext <;> simp
    ring
  left_inv u := by
    ext <;> simp
  right_inv u := by
    ext <;> simp

theorem accept_iff (D : K → Prop) (p : K → K → K) (hp : ∀ y, p 0 y = 0) (w : K)
    (hD : ∀ v, D v ↔ v = w) (u : K × K × K) :
    Accept D p u ↔ u.2.2 - u.1 * w = p u.1 u.2.1 := by
  obtain ⟨x, y, z⟩ := u
  unfold Accept
  by_cases hx : x = 0
  · subst hx
    simp [hp]
  · simp only [hx, false_and, ne_eq, not_false_eq_true, true_and, false_or, hD]
    rw [div_eq_iff hx]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h

theorem accept_eq_preimage (D : K → Prop) (p : K → K → K) (hp : ∀ y, p 0 y = 0) (w : K)
    (hD : ∀ v, D v ↔ v = w) :
    {u | Accept D p u} = (shear w) ⁻¹' Graph p := by
  ext u
  rw [Set.mem_ofPred_eq, accept_iff D p hp w hD u]
  rfl

/-- Any accepted point with nonzero first block reveals the accepting input of `D`. -/
theorem decode (D : K → Prop) (p : K → K → K) (hp : ∀ y, p 0 y = 0) (w : K)
    (hD : ∀ v, D v ↔ v = w) (u : K × K × K) (hu : Accept D p u) (hx : u.1 ≠ 0) :
    (u.2.2 - p u.1 u.2.1) / u.1 = w := by
  have h := (accept_iff D p hp w hD u).1 hu
  rw [div_eq_iff hx]
  linear_combination h

/-- The set described by the shear always has points with nonzero first block. -/
theorem exists_point (p : K → K → K) (w : K) :
    ((1 : K), (0 : K), p 1 0 + w) ∈ (shear w) ⁻¹' Graph p ∧ ((1 : K), (0 : K), p 1 0 + w).1 ≠ 0 := by
  constructor
  · show (p 1 0 + w) - 1 * w = p 1 0
    ring
  · exact one_ne_zero

theorem accept_unsat (D : K → Prop) (p : K → K → K) (hD : ∀ v, ¬ D v) (u : K × K × K) :
    Accept D p u ↔ (u.1 = 0 ∧ u.2.2 = 0) := by
  unfold Accept
  simp [hD]

/-- For an `F_2`-algebra `K` (such as `GF(2^n)`), the shear is an `F_2`-linear equivalence, so the
accept set of `E_D` is an invertible `F_2`-linear image of the product graph. -/
def shear₂ [Algebra (ZMod 2) K] (w : K) : (K × K × K) ≃ₗ[ZMod 2] (K × K × K) :=
  (shear w).restrictScalars (ZMod 2)

theorem accept_eq_preimage₂ [Algebra (ZMod 2) K] (D : K → Prop) (p : K → K → K)
    (hp : ∀ y, p 0 y = 0) (w : K) (hD : ∀ v, D v ↔ v = w) :
    {u | Accept D p u} = (shear₂ w) ⁻¹' Graph p :=
  accept_eq_preimage D p hp w hD

end Sp277

#print axioms Sp277.accept_eq_preimage₂
#print axioms Sp277.decode
#print axioms Sp277.accept_unsat

-- End of nexp-cards/rungs/78bdd03348b7/sp277/Sp277Embed.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_bcb5bf75
