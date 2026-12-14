import Mathlib

/-!
# Hub task 224a65da24ba, part 4: power-basis coordinates of a field with `2^n` elements
-/

namespace SP301

/-- A field with `2^n` elements has additive coordinates in which the vector `X` is `∑ X_i θ^i`. -/
theorem exists_power_coords (K : Type) [Field K] [Fintype K] [CharP K 2] (n : ℕ)
    (hK : Fintype.card K = 2 ^ n) :
    ∃ (θ : K) (co : K ≃+ (Fin n → ZMod 2)), ∀ X : Fin n → ZMod 2,
      co.symm X = ∑ i, (if X i = 1 then θ ^ (i : ℕ) else 0) := by
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  haveI : Module.Finite (ZMod 2) K := Module.Finite.of_finite
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod 2) K
  have hcard : Fintype.card K = Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) K :=
    Module.card_eq_pow_finrank
  rw [hK, ZMod.card, pb.finrank] at hcard
  have hdim : pb.dim = n := (Nat.pow_right_injective (le_refl 2) hcard).symm
  let b := pb.basis.reindex (finCongr hdim)
  have hb : ∀ i : Fin n, b i = pb.gen ^ (i : ℕ) := by
    intro i
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    rfl
  refine ⟨pb.gen, b.equivFun.toAddEquiv, fun X => ?_⟩
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  show b.equivFun.symm X = _
  rw [Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h01 (X i) with h | h
  · rw [h, zero_smul, if_neg (by decide)]
  · rw [h, one_smul, if_pos rfl, hb]

end SP301

#print axioms SP301.exists_power_coords
