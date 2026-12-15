import Mathlib

/-
  e43a72308e74/sp321/lean/check_plane_identity.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_684d5e1e.
-/

/-!
# 321: the plane identity (P) and the K-linear invariance of N

`K` is a finite field, `V = Fin 3 → K`. A K-plane is the zero set of a nonzero linear functional; we write
the functional as `w ⬝ᵥ ·` (`plane_identity_dot`) or as an element of `Module.Dual K V` (`plane_identity`).

* `plane_identity`: for `S` not containing `0`,
  `∑_{φ ≠ 0} |{s ∈ S : φ s = 0}|^2 = (q - 1) (|S|^2 + q · #{(s, s') ∈ S × S : s' = a s for some a ≠ 0})`.
  Each plane is counted `q - 1` times; dividing by `q - 1` gives identity (P) of 320 (R7).
* `smul_mem_image_iff`, `N_image`: a K-linear automorphism `φ` maps the multipliers of `s` in `S` onto the
  multipliers of `φ s` in `φ(S)`, so `N` is invariant (320, R8).
-/

open Matrix Module

namespace SP321

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The solutions of `M *ᵥ w = 0` for a matrix with linearly independent rows. -/
theorem card_ker_rows {m d : ℕ} (M : Matrix (Fin m) (Fin d) K) (hM : LinearIndependent K M.row) :
    (Finset.univ.filter fun w : Fin d → K => M *ᵥ w = 0).card = Fintype.card K ^ (d - m) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 : M.rank = m := by simpa using hM.rank_matrix
  have h3 : finrank K (LinearMap.ker M.mulVecLin) = d - m := by
    rw [Matrix.rank] at h2
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  have h4 := Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker M.mulVecLin)
  rw [h3, Nat.card_eq_fintype_card (α := K)] at h4
  rw [← h4, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w => by simp [LinearMap.mem_ker])

/-- A nonzero vector of `K^3` is orthogonal to exactly `q^2` vectors. -/
theorem card_perp_one {s : Fin 3 → K} (hs : s ≠ 0) :
    (Finset.univ.filter fun w : Fin 3 → K => w ⬝ᵥ s = 0).card = Fintype.card K ^ 2 := by
  have hli : LinearIndependent K (Matrix.of ![s]).row := by
    have : (Matrix.of ![s]).row = ![s] := rfl
    rw [this]
    exact linearIndependent_unique_iff.2 (by simpa using hs)
  have := card_ker_rows (Matrix.of ![s]) hli
  rw [show (3 : ℕ) - 1 = 2 from rfl] at this
  rw [← this]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    funext i
    fin_cases i
    show s ⬝ᵥ w = 0
    rw [dotProduct_comm]; exact h
  · intro h
    have h' := congrFun h 0
    change s ⬝ᵥ w = 0 at h'
    rw [dotProduct_comm]; exact h'

/-- Two linearly independent vectors of `K^3` have exactly `q` common orthogonal vectors. -/
theorem card_perp_two {s s' : Fin 3 → K} (h : LinearIndependent K ![s, s']) :
    (Finset.univ.filter fun w : Fin 3 → K => w ⬝ᵥ s = 0 ∧ w ⬝ᵥ s' = 0).card = Fintype.card K := by
  have hli : LinearIndependent K (Matrix.of ![s, s']).row := h
  have := card_ker_rows (Matrix.of ![s, s']) hli
  rw [show (3 : ℕ) - 2 = 1 from rfl, pow_one] at this
  rw [← this]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    fin_cases i
    · show s ⬝ᵥ w = 0
      rw [dotProduct_comm]; exact h1
    · show s' ⬝ᵥ w = 0
      rw [dotProduct_comm]; exact h2
  · intro hw
    have e0 := congrFun hw 0
    have e1 := congrFun hw 1
    change s ⬝ᵥ w = 0 at e0
    change s' ⬝ᵥ w = 0 at e1
    rw [dotProduct_comm] at e0 e1
    exact ⟨e0, e1⟩

/-- The number of vectors orthogonal to two nonzero vectors `s, s'`: `q^2` if `s' ∈ K s`, else `q`. -/
theorem card_perp_pair {s s' : Fin 3 → K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    (Finset.univ.filter fun w : Fin 3 → K => w ⬝ᵥ s = 0 ∧ w ⬝ᵥ s' = 0).card =
      if ∃ a : K, a ≠ 0 ∧ s' = a • s then Fintype.card K ^ 2 else Fintype.card K := by
  split_ifs with hc
  · obtain ⟨a, ha, rfl⟩ := hc
    rw [← card_perp_one hs]
    congr 1
    ext w
    simp [dotProduct_smul, ha]
  · apply card_perp_two
    rw [LinearIndependent.pair_iff' hs]
    intro a ha
    by_cases h0 : a = 0
    · subst h0
      exact hs' (by rw [← ha, zero_smul])
    · exact hc ⟨a, h0, ha.symm⟩

theorem arith (q c N : ℕ) (hq : 1 ≤ q) (hc : c ≤ N) :
    c * (q ^ 2 - 1) + (N - c) * (q - 1) = (q - 1) * (N + q * c) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, N = c + e := ⟨N - c, by omega⟩
  have h1 : (r + 1) ^ 2 - 1 = r * (r + 2) := by
    rw [show (r + 1) ^ 2 = r * (r + 2) + 1 by ring]; omega
  rw [h1, show c + e - c = e by omega, show r + 1 - 1 = r by omega]
  ring

/-- Identity (P), with planes given by normal vectors `w ≠ 0` (each plane counted `q - 1` times). -/
theorem plane_identity_dot (S : Finset (Fin 3 → K)) (h0 : (0 : Fin 3 → K) ∉ S) :
    ∑ w ∈ (Finset.univ : Finset (Fin 3 → K)).erase 0, (S.filter fun s => w ⬝ᵥ s = 0).card ^ 2
      = (Fintype.card K - 1) *
        (S.card ^ 2 + Fintype.card K *
          ((S ×ˢ S).filter fun p => ∃ a : K, a ≠ 0 ∧ p.2 = a • p.1).card) := by
  set q := Fintype.card K with hq
  set C := (S ×ˢ S).filter fun p => ∃ a : K, a ≠ 0 ∧ p.2 = a • p.1 with hC
  -- squares of plane counts are counts of pairs
  have hsq : ∀ w : Fin 3 → K, (S.filter fun s => w ⬝ᵥ s = 0).card ^ 2
      = ((S ×ˢ S).filter fun p => w ⬝ᵥ p.1 = 0 ∧ w ⬝ᵥ p.2 = 0).card := by
    intro w
    rw [sq, ← Finset.card_product,
      Finset.filter_product (fun s : Fin 3 → K => w ⬝ᵥ s = 0) (fun s : Fin 3 → K => w ⬝ᵥ s = 0)]
  rw [Finset.sum_congr rfl (fun w _ => hsq w)]
  -- swap the order of counting
  have hswap : ∑ w ∈ (Finset.univ : Finset (Fin 3 → K)).erase 0,
        ((S ×ˢ S).filter fun p => w ⬝ᵥ p.1 = 0 ∧ w ⬝ᵥ p.2 = 0).card
      = ∑ p ∈ S ×ˢ S, (((Finset.univ : Finset (Fin 3 → K)).erase 0).filter
          fun w => w ⬝ᵥ p.1 = 0 ∧ w ⬝ᵥ p.2 = 0).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  -- each pair is orthogonal to `q^2 - 1` or `q - 1` nonzero vectors
  have hpair : ∀ p ∈ S ×ˢ S, (((Finset.univ : Finset (Fin 3 → K)).erase 0).filter
          fun w => w ⬝ᵥ p.1 = 0 ∧ w ⬝ᵥ p.2 = 0).card
        = if ∃ a : K, a ≠ 0 ∧ p.2 = a • p.1 then q ^ 2 - 1 else q - 1 := by
    intro p hp
    rw [Finset.mem_product] at hp
    have h1 : p.1 ≠ 0 := fun h => h0 (h ▸ hp.1)
    have h2 : p.2 ≠ 0 := fun h => h0 (h ▸ hp.2)
    rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp), card_perp_pair h1 h2]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl hpair, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul]
  have hcard : ((S ×ˢ S).filter fun p => ¬ ∃ a : K, a ≠ 0 ∧ p.2 = a • p.1).card
      = S.card ^ 2 - C.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := S ×ˢ S) (fun p : (Fin 3 → K) × (Fin 3 → K) => ∃ a : K, a ≠ 0 ∧ p.2 = a • p.1)
    rw [Finset.card_product, ← sq, ← hC] at this
    omega
  have hCle : C.card ≤ S.card ^ 2 := by
    rw [sq, ← Finset.card_product]; exact Finset.card_filter_le _ _
  rw [hcard]
  exact arith q C.card (S.card ^ 2) Fintype.card_pos hCle

omit [Fintype K] [DecidableEq K] in
/-- Coordinates of a functional on `K^3`. -/
theorem dual_apply_eq_dot (φ : Module.Dual K (Fin 3 → K)) (s : Fin 3 → K) :
    φ s = (fun i => φ (Pi.single i 1)) ⬝ᵥ s := by
  conv_lhs => rw [show s = ∑ i, s i • Pi.single i (1 : K) by
    funext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul, dotProduct, mul_comm]

/-- Identity (P) in the form of the plan: planes are kernels of nonzero functionals. Any `Fintype`
instance on the dual space may be used. -/
theorem plane_identity (S : Finset (Fin 3 → K)) (h0 : (0 : Fin 3 → K) ∉ S)
    [Fintype (Module.Dual K (Fin 3 → K))] :
    ∑ φ ∈ (Finset.univ : Finset (Module.Dual K (Fin 3 → K))).erase 0,
        (S.filter fun s => φ s = 0).card ^ 2
      = (Fintype.card K - 1) *
        (S.card ^ 2 + Fintype.card K *
          ((S ×ˢ S).filter fun p => ∃ a : K, a ≠ 0 ∧ p.2 = a • p.1).card) := by
  rw [← plane_identity_dot S h0]
  let e : Module.Dual K (Fin 3 → K) ≃ (Fin 3 → K) :=
    { toFun := fun φ i => φ (Pi.single i 1)
      invFun := fun w => ∑ i, w i • LinearMap.proj i
      left_inv := by
        intro φ
        apply LinearMap.ext
        intro s
        rw [dual_apply_eq_dot φ s]
        simp [dotProduct, LinearMap.sum_apply, mul_comm]
      right_inv := by
        intro w
        funext j
        simp [LinearMap.sum_apply, Pi.single_apply] }
  refine Finset.sum_equiv e ?_ ?_
  · intro φ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    constructor
    · intro h he
      apply h
      apply LinearMap.ext
      intro s
      rw [dual_apply_eq_dot φ s]
      have : (fun i => φ (Pi.single i 1)) = 0 := he
      simp [this]
    · intro h hφ
      apply h
      subst hφ
      funext i
      simp [e]
  · intro φ _
    congr 2
    ext s
    simp only [Finset.mem_filter]
    rw [dual_apply_eq_dot φ s]
    rfl

omit [Fintype K] in
/-- K-linear automorphisms of `K^3` carry multipliers: `a • φ s ∈ φ(S) ↔ a • s ∈ S`. -/
theorem smul_mem_image_iff (φ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) (S : Finset (Fin 3 → K))
    (s : Fin 3 → K) (a : K) : a • φ s ∈ S.image φ ↔ a • s ∈ S := by
  rw [← LinearEquiv.map_smul, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    rwa [← φ.injective h]
  · intro h
    exact ⟨_, h, rfl⟩

/-- Hence `N_{φ(S)}(φ s) = N_S(s)`. -/
theorem N_image (φ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) (S : Finset (Fin 3 → K)) (s : Fin 3 → K) :
    (Finset.univ.filter fun a : K => a ≠ 0 ∧ a • φ s ∈ S.image φ).card
      = (Finset.univ.filter fun a : K => a ≠ 0 ∧ a • s ∈ S).card := by
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, smul_mem_image_iff]

end SP321

#print axioms SP321.plane_identity
#print axioms SP321.plane_identity_dot
#print axioms SP321.smul_mem_image_iff
#print axioms SP321.N_image
#print axioms SP321.card_perp_pair

-- End of e43a72308e74/sp321/lean/check_plane_identity.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_684d5e1e
