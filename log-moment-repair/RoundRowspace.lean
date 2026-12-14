import Mathlib

/-
  log-moment-repair/RoundRowspace.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_48f08650.
-/

/-!
# The rounding step

`A` is an `m × n` matrix over a field. Its row space is `Submodule.span K (Set.range A)` (the rows
are the vectors `A i`), its kernel is `LinearMap.ker A.mulVecLin`.

* `mem_rowspace_of_orth_ker`: a vector whose dot product with every kernel vector is zero lies in
  the row space.
* `mem_rowspace_of_relations`: the same, when only a set `R` of relations whose span contains the
  kernel is tested.
* `round_mem_rowspace` (over `ℝ`): if `y` lies in the row space, the relations in `R` are integer
  kernel vectors of `ℓ1`-norm at most `H` whose real span contains the kernel, and every entry of
  `y` is within `δ` of its nearest integer with `H * δ < 1`, then the rounded vector lies in the
  row space.
-/

namespace SP94

open Matrix

variable {K : Type*} [Field K] {m n : ℕ}

/-- A vector orthogonal to the kernel of `A` lies in the row space of `A`. -/
theorem mem_rowspace_of_orth_ker (A : Matrix (Fin m) (Fin n) K) (v : Fin n → K)
    (hv : ∀ x : Fin n → K, A.mulVec x = 0 → x ⬝ᵥ v = 0) :
    v ∈ Submodule.span K (Set.range A) := by
  by_contra hnot
  obtain ⟨f, hfv, hpf⟩ := Submodule.exists_le_ker_of_notMem hnot
  -- `f` is the dot product with `x`
  have hf : ∀ w : Fin n → K, f w = w ⬝ᵥ (fun i => f (Pi.single i 1)) := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul]
    congr 2
    funext j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hx : A.mulVec (fun i => f (Pi.single i 1)) = 0 := by
    funext i
    have hrow : A i ∈ Submodule.span K (Set.range A) := Submodule.subset_span ⟨i, rfl⟩
    have := hpf hrow
    rw [LinearMap.mem_ker, hf] at this
    exact this
  have h0 := hv _ hx
  apply hfv
  rw [hf, dotProduct_comm]
  exact h0

/-- If the span of a set `R` of relations contains the kernel of `A`, a vector annihilated by
every relation in `R` lies in the row space of `A`. Nothing else about `R` is used. -/
theorem mem_rowspace_of_relations (A : Matrix (Fin m) (Fin n) K) (R : Set (Fin n → K))
    (hR : LinearMap.ker A.mulVecLin ≤ Submodule.span K R) (v : Fin n → K)
    (hv : ∀ ρ ∈ R, ρ ⬝ᵥ v = 0) : v ∈ Submodule.span K (Set.range A) := by
  have hall : ∀ x ∈ Submodule.span K R, x ⬝ᵥ v = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem ρ hρ => exact hv ρ hρ
    | zero => exact zero_dotProduct v
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
  apply mem_rowspace_of_orth_ker
  intro x hx
  exact hall x (hR (by rw [LinearMap.mem_ker]; exact hx))

/-- A kernel vector is orthogonal to the row space. -/
theorem dot_rowspace_eq_zero (A : Matrix (Fin m) (Fin n) K) (ρ : Fin n → K)
    (hρ : A.mulVec ρ = 0) (y : Fin n → K) (hy : y ∈ Submodule.span K (Set.range A)) :
    ρ ⬝ᵥ y = 0 := by
  induction hy using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    have := congrFun hρ i
    rw [dotProduct_comm]
    exact this
  | zero => exact dotProduct_zero ρ
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]

/-- **The rounding step.** `y` is in the row space of the real matrix `A`. `R` is a set of integer
vectors in the kernel of `A`, each of `ℓ1`-norm at most `H`, whose real span contains the kernel.
If every entry of `y` is within `δ` of its nearest integer and `H * δ < 1`, then the vector of
nearest integers is in the row space of `A`. -/
theorem round_mem_rowspace (A : Matrix (Fin m) (Fin n) ℝ) (R : Set (Fin n → ℤ)) (H δ : ℝ)
    (hker : ∀ ρ ∈ R, A.mulVec (fun i => (ρ i : ℝ)) = 0)
    (hspan : LinearMap.ker A.mulVecLin
      ≤ Submodule.span ℝ ((fun ρ : Fin n → ℤ => fun i => (ρ i : ℝ)) '' R))
    (hH : ∀ ρ ∈ R, ∑ i, |(ρ i : ℝ)| ≤ H)
    (y : Fin n → ℝ) (hy : y ∈ Submodule.span ℝ (Set.range A))
    (hδ : ∀ i, |y i - round (y i)| ≤ δ) (hHδ : H * δ < 1) :
    (fun i => (round (y i) : ℝ)) ∈ Submodule.span ℝ (Set.range A) := by
  apply mem_rowspace_of_relations A _ hspan
  rintro _ ⟨ρ, hρ, rfl⟩
  have h0 : (fun i => (ρ i : ℝ)) ⬝ᵥ y = 0 := dot_rowspace_eq_zero A _ (hker ρ hρ) y hy
  -- the dot product with the rounded vector is an integer of absolute value below 1
  have hint : (fun i => (ρ i : ℝ)) ⬝ᵥ (fun i => (round (y i) : ℝ))
      = ((∑ i, ρ i * round (y i) : ℤ) : ℝ) := by
    unfold dotProduct
    push_cast
    rfl
  have hdiff : (fun i => (ρ i : ℝ)) ⬝ᵥ (fun i => (round (y i) : ℝ))
      = ∑ i, (ρ i : ℝ) * ((round (y i) : ℝ) - y i) := by
    have e : ∑ i, (ρ i : ℝ) * ((round (y i) : ℝ) - y i)
        = (fun i => (ρ i : ℝ)) ⬝ᵥ (fun i => (round (y i) : ℝ)) - (fun i => (ρ i : ℝ)) ⬝ᵥ y := by
      unfold dotProduct
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h0, sub_zero]
  have hz : (∑ i, ρ i * round (y i) : ℤ) = 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ ⟨0, hn⟩)
      have hbound : |∑ i, (ρ i : ℝ) * ((round (y i) : ℝ) - y i)| ≤ H * δ := by
        calc |∑ i, (ρ i : ℝ) * ((round (y i) : ℝ) - y i)|
            ≤ ∑ i, |(ρ i : ℝ) * ((round (y i) : ℝ) - y i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, |(ρ i : ℝ)| * δ := by
              apply Finset.sum_le_sum
              intro i _
              rw [abs_mul]
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              rw [abs_sub_comm]
              exact hδ i
          _ = (∑ i, |(ρ i : ℝ)|) * δ := by rw [Finset.sum_mul]
          _ ≤ H * δ := mul_le_mul_of_nonneg_right (hH ρ hρ) hδ0
      have hlt : |((∑ i, ρ i * round (y i) : ℤ) : ℝ)| < 1 := by
        rw [← hint, hdiff]
        exact lt_of_le_of_lt hbound hHδ
      apply Int.abs_lt_one_iff.mp
      exact_mod_cast hlt
  rw [hint, hz]
  simp

end SP94

#print axioms SP94.mem_rowspace_of_orth_ker
#print axioms SP94.mem_rowspace_of_relations
#print axioms SP94.round_mem_rowspace

-- End of log-moment-repair/RoundRowspace.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_48f08650
