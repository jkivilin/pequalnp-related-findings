import Mathlib

/-
  nexp-cards/rungs/978d60765f05/shift_978d60765f05.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_c92daaf7.
-/

/-- In a finite abelian group in which every element is its own inverse, a set `H` with
`1 + C(|H|, 2) < |G|` has a translate disjoint from itself: the sums `x + y` of two elements of `H` are `0` or
come from an unordered pair of distinct elements. -/
theorem exists_disjoint_shift {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h2 : ∀ x : G, x + x = 0) (H : Finset G) (hH : 1 + H.card.choose 2 < Fintype.card G) :
    ∃ a : G, ∀ x ∈ H, x + a ∉ H := by
  classical
  let φ : Sym2 G → G := Sym2.lift ⟨fun x y => x + y, fun x y => add_comm x y⟩
  have hsub : (H ×ˢ H).image (fun q => q.1 + q.2) ⊆ insert 0 ((H.offDiag.image (Function.uncurry Sym2.mk)).image φ) := by
    intro s hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    by_cases he : q.1 = q.2
    · rw [he, h2]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨Sym2.mk q.1 q.2, Finset.mem_image.mpr ⟨(q.1, q.2), ?_, rfl⟩, rfl⟩
      exact Finset.mem_offDiag.mpr ⟨hq1, hq2, he⟩
  have hcard : ((H ×ˢ H).image (fun q => q.1 + q.2)).card ≤ 1 + H.card.choose 2 := by
    calc _ ≤ (insert 0 ((H.offDiag.image (Function.uncurry Sym2.mk)).image φ)).card := Finset.card_le_card hsub
      _ ≤ ((H.offDiag.image (Function.uncurry Sym2.mk)).image φ).card + 1 := Finset.card_insert_le _ _
      _ ≤ (H.offDiag.image (Function.uncurry Sym2.mk)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = 1 + H.card.choose 2 := by rw [Sym2.card_image_offDiag, add_comm]
  have hlt : ((H ×ˢ H).image (fun q => q.1 + q.2)).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun x hx hxa => ha ?_⟩
  refine Finset.mem_image.mpr ⟨(x, x + a), Finset.mem_product.mpr ⟨hx, hxa⟩, ?_⟩
  show x + (x + a) = a
  rw [← add_assoc, h2, zero_add]

/-- Card 978d60765f05, the width `2n - 1`: for `n ≥ 2`, every set `H` of at most `2^n` words of `2n - 1` bits
has a shift `a` with `H` disjoint from `H + a`. (A list with repetitions has a smaller set of words.) -/
theorem X (n : ℕ) (hn : 2 ≤ n) (H : Finset (Fin (2 * n - 1) → ZMod 2)) (hH : H.card ≤ 2 ^ n) :
    ∃ a : Fin (2 * n - 1) → ZMod 2, ∀ x ∈ H, x + a ∉ H := by
  apply exists_disjoint_shift (fun x => by funext i; exact CharTwo.add_self_eq_zero (x i)) H
  have hcardG : Fintype.card (Fin (2 * n - 1) → ZMod 2) = 2 ^ (2 * n - 1) := by
    simp [ZMod.card]
  rw [hcardG]
  have h1 : H.card.choose 2 ≤ (2 ^ n).choose 2 := Nat.choose_le_choose 2 hH
  have h2 : (2 ^ n).choose 2 = 2 ^ n * (2 ^ n - 1) / 2 := Nat.choose_two_right _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : 2 ^ (2 * (m + 2) - 1) = 8 * 4 ^ m := by
    have : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
    rw [this, pow_add, pow_mul]; ring
  have e2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  have e3 : (4:ℕ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [e2] at h1 h2
  have h3 : 4 * 2 ^ m * (4 * 2 ^ m - 1) / 2 = 2 * 2 ^ m * (4 * 2 ^ m - 1) := by
    have : 4 * 2 ^ m * (4 * 2 ^ m - 1) = 2 * (2 * 2 ^ m * (4 * 2 ^ m - 1)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [h3] at h2
  rw [e1, e3]
  have h4 : 2 * 2 ^ m * (4 * 2 ^ m - 1) + 2 * 2 ^ m = 8 * (2 ^ m * 2 ^ m) := by
    have : 4 * 2 ^ m - 1 + 1 = 4 * 2 ^ m := by omega
    calc 2 * 2 ^ m * (4 * 2 ^ m - 1) + 2 * 2 ^ m = 2 * 2 ^ m * (4 * 2 ^ m - 1 + 1) := by ring
      _ = 8 * (2 ^ m * 2 ^ m) := by rw [this]; ring
  omega

-- End of nexp-cards/rungs/978d60765f05/shift_978d60765f05.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_c92daaf7
