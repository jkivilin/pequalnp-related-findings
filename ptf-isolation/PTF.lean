import Mathlib

/-
  ptf-isolation/PTF.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_be79a11c.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Strict threshold functions and uniqueness in the LP fibre

`A : Matrix M Z ℝ` is any real matrix (rows = moments, columns = addresses), `b0 : Z → Bool`.
`b0` is the only point of `{y ∈ [0,1]^Z : A y = A b0}` iff some combination `q = c ᵥ* A` of the
rows is positive where `b0` is `true` and negative where it is `false`.
With the rows = all monomials of degree at most `t`, `q` is a polynomial of degree at most `t`.
-/

namespace SP96

open Matrix

variable {M Z : Type} [Fintype M] [Fintype Z] [DecidableEq Z] [DecidableEq M]

/-- The table as a real vector. -/
def ind (b0 : Z → Bool) : Z → ℝ := fun z => if b0 z then 1 else 0

/-- **Threshold ⇒ unique.** -/
theorem unique_of_ptf (A : Matrix M Z ℝ) (b0 : Z → Bool) (c : M → ℝ)
    (hq : ∀ z, (b0 z = true → 0 < (c ᵥ* A) z) ∧ (b0 z = false → (c ᵥ* A) z < 0))
    (y : Z → ℝ) (hy : ∀ z, 0 ≤ y z ∧ y z ≤ 1) (hA : A *ᵥ y = A *ᵥ ind b0) : y = ind b0 := by
  have h0 : (c ᵥ* A) ⬝ᵥ (y - ind b0) = 0 := by
    rw [← dotProduct_mulVec, mulVec_sub, hA, sub_self, dotProduct_zero]
  have hterm : ∀ z, (c ᵥ* A) z * (y - ind b0) z ≤ 0 := by
    intro z
    cases hb : b0 z
    · have h1 := (hq z).2 hb
      have : (y - ind b0) z = y z := by simp [ind, hb]
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt h1) (hy z).1
    · have h1 := (hq z).1 hb
      have : (y - ind b0) z = y z - 1 := by simp [ind, hb]
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1) (by linarith [(hy z).2])
  have hall : ∀ z ∈ Finset.univ, (c ᵥ* A) z * (y - ind b0) z = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun z _ => hterm z)).mp h0
    exact this
  funext z
  have hz := hall z (Finset.mem_univ z)
  have hne : (c ᵥ* A) z ≠ 0 := by
    cases hb : b0 z
    · exact ne_of_lt ((hq z).2 hb)
    · exact ne_of_gt ((hq z).1 hb)
  have := (mul_eq_zero.mp hz).resolve_left hne
  have e : (y - ind b0) z = y z - ind b0 z := rfl
  rw [e] at this
  linarith

/-- The probability vectors on `Z`. -/
def Sx (Z : Type) [Fintype Z] : Set (Z → ℝ) := {u | (∀ z, 0 ≤ u z) ∧ ∑ z, u z = 1}

theorem Sx_le_one {u : Z → ℝ} (hu : u ∈ Sx Z) (z : Z) : u z ≤ 1 := by
  have := Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ z)
  rw [hu.2] at this; exact this

theorem Sx_convex : Convex ℝ (Sx Z) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun z => ?_, ?_⟩
  · have h1 := hx.1 z; have h2 := hy.1 z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
    linarith

theorem Sx_compact : IsCompact (Sx Z) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Z → ℝ)) (b := 1))
  · have h1 : IsClosed {u : Z → ℝ | ∀ z, 0 ≤ u z} := by
      have : {u : Z → ℝ | ∀ z, 0 ≤ u z} = ⋂ z, {u : Z → ℝ | 0 ≤ u z} := by ext u; simp
      rw [this]
      exact isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)
    have h2 : IsClosed {u : Z → ℝ | ∑ z, u z = 1} :=
      isClosed_eq (by fun_prop : Continuous fun u : Z → ℝ => ∑ z, u z) continuous_const
    exact h1.inter h2
  · intro u hu
    exact ⟨fun z => hu.1 z, fun z => Sx_le_one hu z⟩

theorem single_mem_Sx (z : Z) : (Pi.single z 1 : Z → ℝ) ∈ Sx Z := by
  refine ⟨fun z' => ?_, ?_⟩
  · by_cases h : z' = z
    · subst h; simp
    · simp [h]
  · simp

/-- **Unique ⇒ threshold** (a theorem of the alternative, by separating `0` from a compact
convex set). -/
theorem ptf_of_unique (A : Matrix M Z ℝ) (b0 : Z → Bool)
    (huniq : ∀ y : Z → ℝ, (∀ z, 0 ≤ y z ∧ y z ≤ 1) → A *ᵥ y = A *ᵥ ind b0 → y = ind b0) :
    ∃ c : M → ℝ, ∀ z, (b0 z = true → 0 < (c ᵥ* A) z) ∧ (b0 z = false → (c ᵥ* A) z < 0) := by
  -- signs: moving away from b0 inside the cube
  obtain ⟨σ, hσ⟩ : ∃ σ : Z → ℝ, σ = fun z => if b0 z then -1 else 1 := ⟨_, rfl⟩
  have hσt : ∀ z, b0 z = true → σ z = -1 := fun z h => by rw [hσ]; simp [h]
  have hσf : ∀ z, b0 z = false → σ z = 1 := fun z h => by rw [hσ]; simp [h]
  obtain ⟨L, hL⟩ : ∃ L : (Z → ℝ) → (M → ℝ), L = fun u => A *ᵥ (fun z => σ z * u z) := ⟨_, rfl⟩
  have hlin : IsLinearMap ℝ L := by
    rw [hL]
    constructor
    · intro u v
      have : (fun z => σ z * (u + v) z) = (fun z => σ z * u z) + fun z => σ z * v z := by
        funext z; simp [mul_add]
      rw [this, mulVec_add]
    · intro c u
      have : (fun z => σ z * (c • u) z) = c • fun z => σ z * u z := by
        funext z; simp [mul_left_comm]
      rw [this, mulVec_smul]
  have hcont : Continuous L := (hlin.mk' L).continuous_of_finiteDimensional
  have hS0 : (0 : M → ℝ) ∉ L '' Sx Z := by
    rintro ⟨u, hu, hu0⟩
    have hu0' : A *ᵥ (fun z => σ z * u z) = 0 := by rw [hL] at hu0; exact hu0
    have hy := huniq (fun z => ind b0 z + σ z * u z) (by
      intro z
      have h1 := hu.1 z; have h2 := Sx_le_one hu z
      cases hb : b0 z
      · have e : ind b0 z = 0 := by simp [ind, hb]
        rw [e, hσf z hb]; constructor <;> linarith
      · have e : ind b0 z = 1 := by simp [ind, hb]
        rw [e, hσt z hb]; constructor <;> linarith) (by
        have : (fun z => ind b0 z + σ z * u z) = ind b0 + fun z => σ z * u z := rfl
        rw [this, mulVec_add, hu0', add_zero])
    have hz : ∀ z, u z = 0 := by
      intro z
      have this : ind b0 z + σ z * u z = ind b0 z := congrFun hy z
      have hσ0 : σ z ≠ 0 := by
        cases hb : b0 z
        · rw [hσf z hb]; norm_num
        · rw [hσt z hb]; norm_num
      have h2 : σ z * u z = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left hσ0
    have : ∑ z, u z = 0 := Finset.sum_eq_zero fun z _ => hz z
    rw [hu.2] at this
    exact one_ne_zero this
  have hcomp : IsCompact (L '' Sx Z) := Sx_compact.image hcont
  have hconv : Convex ℝ (L '' Sx Z) := Sx_convex.is_linear_image hlin
  obtain ⟨f, a, b, hfa, hab, hfb⟩ := geometric_hahn_banach_compact_closed hconv hcomp
    (convex_singleton (0 : M → ℝ)) isClosed_singleton (Set.disjoint_singleton_right.mpr hS0)
  have hb0 : b < 0 := by simpa using hfb 0 rfl
  -- f as a dot product
  have hf : ∀ x : M → ℝ, f x = ∑ m, x m * f (Pi.single m 1) := by
    intro x
    have h2 := LinearMap.pi_apply_eq_sum_univ (f : (M → ℝ) →ₗ[ℝ] ℝ) x
    have h3 : ∀ m : M, (fun j : M => if m = j then (1 : ℝ) else 0) = Pi.single m 1 := by
      intro m; funext j; by_cases h : m = j
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [h3] at h2
    exact h2
  refine ⟨fun m => f (Pi.single m 1), fun z => ?_⟩
  have hlt : f (L (Pi.single z 1)) < 0 := lt_trans (lt_trans (hfa _ ⟨_, single_mem_Sx z, rfl⟩) hab) hb0
  have hLz : L (Pi.single z 1) = fun m => A m z * σ z := by
    rw [hL]
    funext m
    simp [mulVec, dotProduct, Pi.single_apply]
  have hval : f (L (Pi.single z 1)) = σ z * ∑ m, A m z * f (Pi.single m 1) := by
    rw [hLz, hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hq : ((fun m => f (Pi.single m 1)) ᵥ* A) z = ∑ m, A m z * f (Pi.single m 1) := by
    simp [vecMul, dotProduct, mul_comm]
  rw [hq]
  rw [hval] at hlt
  generalize (∑ m, A m z * f (Pi.single m 1)) = Sm at hlt ⊢
  constructor
  · intro hb
    rw [hσt z hb] at hlt
    linarith
  · intro hb
    rw [hσf z hb] at hlt
    linarith

/-- **The equivalence.** -/
theorem unique_iff_ptf (A : Matrix M Z ℝ) (b0 : Z → Bool) :
    (∀ y : Z → ℝ, (∀ z, 0 ≤ y z ∧ y z ≤ 1) → A *ᵥ y = A *ᵥ ind b0 → y = ind b0) ↔
      ∃ c : M → ℝ, ∀ z, (b0 z = true → 0 < (c ᵥ* A) z) ∧ (b0 z = false → (c ᵥ* A) z < 0) :=
  ⟨ptf_of_unique A b0, fun ⟨c, hc⟩ y hy hA => unique_of_ptf A b0 c hc y hy hA⟩

end SP96

#print axioms SP96.unique_iff_ptf

-- End of ptf-isolation/PTF.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_be79a11c
