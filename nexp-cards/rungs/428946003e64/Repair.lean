import Mathlib

/-
  nexp-cards/rungs/428946003e64/Repair.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_40bc70c1.
-/

/-!
# Kernel repair (hub card 428946003e64)

`A` is a square matrix over a field, `W` has `r` rows. If `W` is injective on the right kernel of `A` and maps
the left kernel of `A` onto all of `K^r`, then `A + Wᵀ W` is invertible. No rank hypothesis is needed in this
form; when both kernels have dimension `r`, "onto" is the same as "injective on the left kernel".
-/

namespace SP274

open Matrix

variable {K : Type*} [Field K] {m r : ℕ}

theorem kernel_repair_inj (A : Matrix (Fin m) (Fin m) K) (W : Matrix (Fin r) (Fin m) K)
    (hU : ∀ x : Fin m → K, A *ᵥ x = 0 → W *ᵥ x = 0 → x = 0)
    (hV : ∀ z : Fin r → K, ∃ v : Fin m → K, v ᵥ* A = 0 ∧ W *ᵥ v = z) :
    ∀ x : Fin m → K, (A + Wᵀ * W) *ᵥ x = 0 → x = 0 := by
  intro x hx
  have hsplit : A *ᵥ x + Wᵀ *ᵥ (W *ᵥ x) = 0 := by
    rw [mulVec_mulVec, ← add_mulVec]; exact hx
  have hWx : W *ᵥ x = 0 := by
    funext i
    obtain ⟨v, hv1, hv2⟩ := hV (Pi.single i 1)
    have h1 : v ⬝ᵥ (A *ᵥ x + Wᵀ *ᵥ (W *ᵥ x)) = 0 := by rw [hsplit]; simp
    rw [dotProduct_add, dotProduct_mulVec, hv1, dotProduct_mulVec, vecMul_transpose, hv2] at h1
    simpa using h1
  have hAx : A *ᵥ x = 0 := by
    rw [hWx] at hsplit
    simpa using hsplit
  exact hU x hAx hWx

/-- **Kernel repair.** -/
theorem kernel_repair (A : Matrix (Fin m) (Fin m) K) (W : Matrix (Fin r) (Fin m) K)
    (hU : ∀ x : Fin m → K, A *ᵥ x = 0 → W *ᵥ x = 0 → x = 0)
    (hV : ∀ z : Fin r → K, ∃ v : Fin m → K, v ᵥ* A = 0 ∧ W *ᵥ v = z) :
    IsUnit (A + Wᵀ * W).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have := kernel_repair_inj A W hU hV (x - y) (by rw [mulVec_sub, hxy, sub_self])
  exact sub_eq_zero.mp this

end SP274

#print axioms SP274.kernel_repair

-- End of nexp-cards/rungs/428946003e64/Repair.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_40bc70c1
