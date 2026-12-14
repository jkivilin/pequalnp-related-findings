import Mathlib

/-
  nexp-cards/verbatim/cover_c5426dc2713a/cover_c5426dc2713a.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_d4da27e1.
-/

/-- Card c5426dc2713a, the author's statement `cover` (thread reply giving the exact Mathlib statement for
proposal 42d34bcbd484), verbatim. Proof: among the sets `A ⊆ U` of size `3j+2` one has few elements outside it
that are not picked by a `(j+1)`-set with the rest in `A` (double counting over `(3j+3)`-sets, each of which has
at most `j` elements not picked inside it); take `S = A` together with those elements. -/
theorem cover {X : Type} [DecidableEq X] (j : ℕ) (f : Finset X → X)
    (U : Finset X) (pick : ∀ A ⊆ U, A.card = j+1 → f A ∈ A) :
    ∃ S ⊆ U, 3*S.card ≤ U.card + 8*(j+1)^2 ∧
      ∀ x ∈ U, x ∉ S → ∃ T ⊆ S, T.card = j ∧ f (insert x T) = x := by
  classical
  by_cases hsmall : U.card < 3*j+2
  · exact ⟨U, subset_rfl, by nlinarith, fun x hx hxn => absurd hx hxn⟩
  rw [not_lt] at hsmall
  have key : ∀ C ⊆ U,
      (C.filter (fun x => ¬ ∃ T ∈ (C.erase x).powersetCard j, f (insert x T) = x)).card ≤ j := by
    intro C hC
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨A0, hA0sub, hA0card⟩ := Finset.exists_subset_card_eq (show j+1 ≤ _ from hgt)
    have hA0C : A0 ⊆ C := fun x hx => (Finset.mem_filter.mp (hA0sub hx)).1
    have hy := pick A0 (hA0C.trans hC) hA0card
    apply (Finset.mem_filter.mp (hA0sub hy)).2
    refine ⟨A0.erase (f A0), Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, hA0C (Finset.mem_erase.mp hz).2⟩
    · rw [Finset.card_erase_of_mem hy, hA0card]; rfl
    · rw [Finset.insert_erase hy]
  -- double counting
  have hLR : (((U.powersetCard (3*j+2)) ×ˢ U).filter
        (fun q => q.2 ∉ q.1 ∧ ¬ ∃ T ∈ q.1.powersetCard j, f (insert q.2 T) = q.2)).card
      = (((U.powersetCard (3*j+2+1)) ×ˢ U).filter
        (fun q => q.2 ∈ q.1 ∧ ¬ ∃ T ∈ (q.1.erase q.2).powersetCard j, f (insert q.2 T) = q.2)).card := by
    refine Finset.card_bij' (fun q _ => (insert q.2 q.1, q.2)) (fun q _ => (q.1.erase q.2, q.2)) ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hq1, hq2, hq3⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqa, hqu⟩ := Finset.mem_product.mp hq1
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hqa
      have h1 : insert q.2 q.1 ∈ U.powersetCard (3*j+2+1) :=
        Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hqu hsub,
          by rw [Finset.card_insert_of_notMem hq2, hcard]⟩
      have h2 : q.2 ∈ insert q.2 q.1 := Finset.mem_insert_self _ _
      have h3 : ¬ ∃ T ∈ ((insert q.2 q.1).erase q.2).powersetCard j, f (insert q.2 T) = q.2 := by
        rw [Finset.erase_insert hq2]; exact hq3
      have hm : (insert q.2 q.1, q.2) ∈ (U.powersetCard (3*j+2+1)) ×ˢ U := Finset.mem_product.mpr ⟨h1, hqu⟩
      exact Finset.mem_filter.mpr ⟨hm, h2, h3⟩
    · intro q hq
      obtain ⟨hq1, hq2, hq3⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqa, hqu⟩ := Finset.mem_product.mp hq1
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hqa
      have h1 : q.1.erase q.2 ∈ U.powersetCard (3*j+2) :=
        Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hsub,
          by rw [Finset.card_erase_of_mem hq2, hcard]; rfl⟩
      have h2 : q.2 ∉ q.1.erase q.2 := Finset.notMem_erase _ _
      have hm : (q.1.erase q.2, q.2) ∈ (U.powersetCard (3*j+2)) ×ˢ U := Finset.mem_product.mpr ⟨h1, hqu⟩
      exact Finset.mem_filter.mpr ⟨hm, h2, hq3⟩
    · intro q hq
      obtain ⟨_, hq2, _⟩ := Finset.mem_filter.mp hq
      show ((insert q.2 q.1).erase q.2, q.2) = q
      rw [Finset.erase_insert hq2]
    · intro q hq
      obtain ⟨_, hq2, _⟩ := Finset.mem_filter.mp hq
      show (insert q.2 (q.1.erase q.2), q.2) = q
      rw [Finset.insert_erase hq2]
  have hR : (((U.powersetCard (3*j+2+1)) ×ˢ U).filter
        (fun q => q.2 ∈ q.1 ∧ ¬ ∃ T ∈ (q.1.erase q.2).powersetCard j, f (insert q.2 T) = q.2)).card
      ≤ (U.card.choose (3*j+2+1)) * j := by
    rw [Finset.card_filter, Finset.sum_product]
    calc ∑ C ∈ U.powersetCard (3*j+2+1), ∑ x ∈ U,
          (if x ∈ C ∧ ¬ ∃ T ∈ (C.erase x).powersetCard j, f (insert x T) = x then 1 else 0)
        ≤ ∑ _C ∈ U.powersetCard (3*j+2+1), j := by
          apply Finset.sum_le_sum
          intro C hC
          rw [← Finset.card_filter]
          refine le_trans (Finset.card_le_card ?_) (key C (Finset.mem_powersetCard.mp hC).1)
          intro x hx
          obtain ⟨_, hxC, hxn⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxC, hxn⟩
      _ = (U.card.choose (3*j+2+1)) * j := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  have hL : (((U.powersetCard (3*j+2)) ×ˢ U).filter
        (fun q => q.2 ∉ q.1 ∧ ¬ ∃ T ∈ q.1.powersetCard j, f (insert q.2 T) = q.2)).card
      = ∑ A ∈ U.powersetCard (3*j+2),
          (U.filter (fun x => x ∉ A ∧ ¬ ∃ T ∈ A.powersetCard j, f (insert x T) = x)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro A _
    rw [← Finset.card_filter]
  obtain ⟨A, hA, hAu⟩ : ∃ A ∈ U.powersetCard (3*j+2),
      (U.filter (fun x => x ∉ A ∧ ¬ ∃ T ∈ A.powersetCard j, f (insert x T) = x)).card * (3*j+2+1)
        ≤ j * (U.card - (3*j+2)) := by
    by_contra hcon
    have hcon' : ∀ A ∈ U.powersetCard (3*j+2), j * (U.card - (3*j+2)) <
        (U.filter (fun x => x ∉ A ∧ ¬ ∃ T ∈ A.powersetCard j, f (insert x T) = x)).card * (3*j+2+1) :=
      fun A hA => lt_of_not_ge (fun h => hcon ⟨A, hA, h⟩)
    have hne : (U.powersetCard (3*j+2)).Nonempty := Finset.powersetCard_nonempty.mpr hsmall
    have h1 := Finset.sum_lt_sum_of_nonempty hne hcon'
    rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, ← Finset.sum_mul, ← hL, hLR] at h1
    have h2 := Nat.choose_succ_right_eq U.card (3*j+2)
    have h3 := Nat.mul_le_mul_right (3*j+2+1) hR
    have e1 : U.card.choose (3*j+2+1) * j * (3*j+2+1) = j * (U.card.choose (3*j+2+1) * (3*j+2+1)) := by ring
    have e2 : U.card.choose (3*j+2) * (j * (U.card - (3*j+2))) = j * (U.card.choose (3*j+2) * (U.card - (3*j+2))) := by
      ring
    rw [e1, h2] at h3
    rw [e2] at h1
    omega
  obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
  refine ⟨A ∪ U.filter (fun x => x ∉ A ∧ ¬ ∃ T ∈ A.powersetCard j, f (insert x T) = x),
    Finset.union_subset hAsub (Finset.filter_subset _ _), ?_, ?_⟩
  · have hc := Finset.card_union_le A (U.filter (fun x => x ∉ A ∧ ¬ ∃ T ∈ A.powersetCard j, f (insert x T) = x))
    rw [hAcard] at hc
    have h4 : (U.filter (fun x => x ∉ A ∧ ¬ ∃ T ∈ A.powersetCard j, f (insert x T) = x)).card * 3
        ≤ U.card - (3*j+2) := by
      have h5 : (U.filter (fun x => x ∉ A ∧ ¬ ∃ T ∈ A.powersetCard j, f (insert x T) = x)).card * 3 * (j+1)
          ≤ (U.card - (3*j+2)) * (j+1) := by
        have e3 : (U.filter (fun x => x ∉ A ∧ ¬ ∃ T ∈ A.powersetCard j, f (insert x T) = x)).card * 3 * (j+1)
            = (U.filter (fun x => x ∉ A ∧ ¬ ∃ T ∈ A.powersetCard j, f (insert x T) = x)).card * (3*j+2+1) := by
          ring
        rw [e3]
        calc _ ≤ j * (U.card - (3*j+2)) := hAu
          _ ≤ (U.card - (3*j+2)) * (j+1) := by nlinarith
      exact Nat.le_of_mul_le_mul_right h5 (Nat.succ_pos j)
    have h6 : 6*j+4 ≤ 8*(j+1)^2 := by nlinarith
    have h7 : (U.filter (fun x => x ∉ A ∧ ¬ ∃ T ∈ A.powersetCard j, f (insert x T) = x)).card * 3 + (3*j+2)
        ≤ U.card := by omega
    linarith
  · intro x hxU hxS
    have hxA : x ∉ A := fun h => hxS (Finset.mem_union_left _ h)
    have hcov : ∃ T ∈ A.powersetCard j, f (insert x T) = x := by
      by_contra hno
      exact hxS (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxU, hxA, hno⟩))
    obtain ⟨T, hT, hfT⟩ := hcov
    obtain ⟨hTA, hTc⟩ := Finset.mem_powersetCard.mp hT
    exact ⟨T, hTA.trans Finset.subset_union_left, hTc, hfT⟩

-- End of nexp-cards/verbatim/cover_c5426dc2713a/cover_c5426dc2713a.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_d4da27e1
