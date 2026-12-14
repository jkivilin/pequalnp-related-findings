import Mathlib

/-
  nexp-cards/ca96278e7a798.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_7aaa912a.
-/

/-- Card a96278e7a798, the author's statement: the exact deficit identity on a finite forest. -/
theorem X : ∀ (n : ℕ) (I : Finset (Fin n)) (l r : Fin n → Fin n) (x u : Fin n → ℕ) (S F : Fin n → Finset ℕ) (p : ℕ → ℕ) (K : ℕ), Antitone p → Set.InjOn l (I : Set (Fin n)) → Set.InjOn r (I : Set (Fin n)) → Disjoint (I.image l) (I.image r) → (∀ i ∈ I, S i ⊆ F i ∧ x i ∈ S i ∧ (∀ t ∈ S i, x i ≤ t) ∧ u i ∈ F i ∧ (∀ t ∈ F i, u i ≤ t) ∧ (F i).card + p (u i) = K + (p (x (l i)) + p (x (r i)))) → let R := Finset.univ \ (I.image l ∪ I.image r)
let A := (∑ i ∈ I, (S i).card) + ∑ j ∈ R, p (x j)
let B := I.card * K + ∑ j ∈ Finset.univ \ I, p (x j)
A + (∑ i ∈ I, (((F i) \ (S i)).card + (p (u i) - p (x i)))) = B ∧ (A = B ↔ ∀ i ∈ I, S i = F i) := by
  intro n I l r x u S F p K hp hl hr hdis hI R A B
  -- per node: |S| + |F \ S| + (p u - p x) + p x = K + p (x l) + p (x r)
  have hnode : ∀ i ∈ I, (S i).card + ((F i \ S i).card + (p (u i) - p (x i))) + p (x i)
      = K + (p (x (l i)) + p (x (r i))) := by
    intro i hi
    obtain ⟨hSF, hxS, _, _, huF, hcard⟩ := hI i hi
    have h1 : (F i \ S i).card + (S i).card = (F i).card := Finset.card_sdiff_add_card_eq_card hSF
    have h2 : p (x i) ≤ p (u i) := hp (huF (x i) (hSF hxS))
    omega
  have hsumnode := Finset.sum_congr (rfl : I = I) hnode
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsumnode
  have himgl : ∑ i ∈ I, p (x (l i)) = ∑ j ∈ I.image l, p (x j) := (Finset.sum_image (f := fun j => p (x j)) hl).symm
  have himgr : ∑ i ∈ I, p (x (r i)) = ∑ j ∈ I.image r, p (x j) := (Finset.sum_image (f := fun j => p (x j)) hr).symm
  have hunion : ∑ j ∈ I.image l ∪ I.image r, p (x j)
      = ∑ j ∈ I.image l, p (x j) + ∑ j ∈ I.image r, p (x j) := Finset.sum_union hdis
  have hR : ∑ j ∈ R, p (x j) + ∑ j ∈ I.image l ∪ I.image r, p (x j) = ∑ j : Fin n, p (x j) :=
    Finset.sum_sdiff (Finset.subset_univ _)
  have hC : ∑ j ∈ Finset.univ \ I, p (x j) + ∑ j ∈ I, p (x j) = ∑ j : Fin n, p (x j) :=
    Finset.sum_sdiff (Finset.subset_univ _)
  have hmain : A + (∑ i ∈ I, (((F i) \ (S i)).card + (p (u i) - p (x i)))) = B := by
    show (∑ i ∈ I, (S i).card) + ∑ j ∈ R, p (x j)
        + (∑ i ∈ I, (((F i) \ (S i)).card + (p (u i) - p (x i))))
      = I.card * K + ∑ j ∈ Finset.univ \ I, p (x j)
    have hsplit : ∑ i ∈ I, (((F i) \ (S i)).card + (p (u i) - p (x i)))
        = ∑ i ∈ I, ((F i) \ (S i)).card + ∑ i ∈ I, (p (u i) - p (x i)) := Finset.sum_add_distrib
    omega
  refine ⟨hmain, ?_⟩
  constructor
  · intro hAB i hi
    have hzero : ∑ i ∈ I, (((F i) \ (S i)).card + (p (u i) - p (x i))) = 0 := by omega
    have := (Finset.sum_eq_zero_iff.mp hzero) i hi
    have h0 : (F i \ S i).card = 0 := by omega
    have hsub : F i ⊆ S i := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    exact Finset.Subset.antisymm (hI i hi).1 hsub
  · intro hall
    have hzero : ∑ i ∈ I, (((F i) \ (S i)).card + (p (u i) - p (x i))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨hSF, hxS, hxmin, huF, humin, _⟩ := hI i hi
      have hSeq := hall i hi
      have h1 : (F i \ S i).card = 0 := by rw [hSeq]; simp
      have hux : u i = x i := le_antisymm (humin (x i) (hSF hxS)) (hxmin (u i) (by rw [hSeq]; exact huF))
      rw [h1, hux]; simp
    omega

#print axioms X

-- End of nexp-cards/ca96278e7a798.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_7aaa912a
