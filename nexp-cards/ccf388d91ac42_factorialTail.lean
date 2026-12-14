import Mathlib
/-
  nexp-cards/ccf388d91ac42_factorialTail.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_4eb65fa2.
-/

open Finset

/-- Card cf388d91ac42, the author's statement `factorialTail`. -/
theorem X {ι : Type} [Fintype ι] (Z : ι → ℕ) (D m t : ℕ)
    (means : ∀ j < t, 2 * (∑ x, (Z x).choose j * (Z x - j)) ≤
      (∑ x, (Z x).choose j) * (D - j)) :
    2^t * (univ.filter fun x => m ≤ Z x).card * m.choose t ≤
      Fintype.card ι * D.choose t := by
  have ind : ∀ j, j ≤ t → 2 ^ j * ∑ x, (Z x).choose j ≤ Fintype.card ι * D.choose j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hm := means j (by omega)
      have e1 : ∑ x, (Z x).choose j * (Z x - j) = (∑ x, (Z x).choose (j + 1)) * (j + 1) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun x _ => (Nat.choose_succ_right_eq (Z x) j).symm)
      rw [e1] at hm
      have e2 : D.choose (j + 1) * (j + 1) = D.choose j * (D - j) := Nat.choose_succ_right_eq D j
      have key : (2 ^ (j + 1) * ∑ x, (Z x).choose (j + 1)) * (j + 1)
          ≤ (Fintype.card ι * D.choose (j + 1)) * (j + 1) := by
        calc (2 ^ (j + 1) * ∑ x, (Z x).choose (j + 1)) * (j + 1)
            = 2 ^ j * (2 * ((∑ x, (Z x).choose (j + 1)) * (j + 1))) := by ring
          _ ≤ 2 ^ j * ((∑ x, (Z x).choose j) * (D - j)) := Nat.mul_le_mul_left _ hm
          _ = (2 ^ j * ∑ x, (Z x).choose j) * (D - j) := by ring
          _ ≤ (Fintype.card ι * D.choose j) * (D - j) := Nat.mul_le_mul_right _ ih'
          _ = Fintype.card ι * (D.choose j * (D - j)) := by ring
          _ = (Fintype.card ι * D.choose (j + 1)) * (j + 1) := by rw [← e2]; ring
      exact Nat.le_of_mul_le_mul_right key (by omega)
  have hsum : (univ.filter fun x => m ≤ Z x).card * m.choose t ≤ ∑ x, (Z x).choose t := by
    calc (univ.filter fun x => m ≤ Z x).card * m.choose t
        = ∑ _x ∈ univ.filter (fun x => m ≤ Z x), m.choose t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ univ.filter (fun x => m ≤ Z x), (Z x).choose t :=
          Finset.sum_le_sum (fun x hx => Nat.choose_le_choose t (Finset.mem_filter.mp hx).2)
      _ ≤ ∑ x, (Z x).choose t := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  calc 2 ^ t * (univ.filter fun x => m ≤ Z x).card * m.choose t
      = 2 ^ t * ((univ.filter fun x => m ≤ Z x).card * m.choose t) := by ring
    _ ≤ 2 ^ t * ∑ x, (Z x).choose t := Nat.mul_le_mul_left _ hsum
    _ ≤ Fintype.card ι * D.choose t := ind t (le_refl t)

#print axioms X

-- End of nexp-cards/ccf388d91ac42_factorialTail.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_4eb65fa2
