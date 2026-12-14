import Mathlib

/-
  nexp-cards/c39af108a7405.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_36664db9.
-/

/-- Card 39af108a7405, the author's statement `history`: among all witnessed transcripts, one that is
lexicographically maximal in the successive YES counts is the true transcript, with the true output, and the true
transcript has witnesses of simultaneously maximal rank. -/
theorem X (r t B : ℕ) (T : Fin r → Finset (Fin t))
    (q : (Fin r → Finset (Fin t)) → Fin r → Fin t → ℕ → Prop)
    (out : (Fin r → Finset (Fin t)) → ℕ)
    (causal : ∀ A i, (∀ j < i, A j = T j) → ∀ k w, q A i k w ↔ q T i k w)
    (truth : ∀ i k, k ∈ T i ↔ ∃ w ≤ B, q T i k w) :
    let valid := fun A (z : Fin r → Fin t → ℕ) =>
      ∀ i k, z i k ≤ B ∧ (k ∈ A i ↔ q A i k (z i k))
    ∃ Z, valid T Z ∧ ∀ A z, valid A z →
      (∃ i, (∀ j < i, (A j).card = (T j).card) ∧ (A i).card < (T i).card) ∨
      (A = T ∧ out A = out T ∧ ∀ i k, z i k ≤ Z i k) := by
  classical
  intro valid
  refine ⟨fun i k => if k ∈ T i then Nat.findGreatest (q T i k) B else B, ?_, ?_⟩
  · intro i k
    by_cases hk : k ∈ T i
    · simp only [hk, ite_true, true_iff]
      obtain ⟨w, hw, hq⟩ := (truth i k).mp hk
      exact ⟨Nat.findGreatest_le B, Nat.findGreatest_spec hw hq⟩
    · simp only [hk, ite_false, false_iff]
      refine ⟨le_refl B, fun hq => hk ((truth i k).mpr ⟨B, le_refl B, hq⟩)⟩
  · intro A z hval
    by_cases hAT : A = T
    · right
      subst hAT
      refine ⟨rfl, rfl, ?_⟩
      intro i k
      by_cases hk : k ∈ A i
      · simp only [hk, ite_true]
        exact Nat.le_findGreatest (hval i k).1 ((hval i k).2.mp hk)
      · simp only [hk, ite_false]
        exact (hval i k).1
    · left
      have hex : ∃ n, ∃ h : n < r, A ⟨n, h⟩ ≠ T ⟨n, h⟩ := by
        by_contra hno
        apply hAT
        funext i
        by_contra hi
        exact hno ⟨i.val, i.isLt, hi⟩
      obtain ⟨hn, hne⟩ := Nat.find_spec hex
      have hbefore : ∀ j : Fin r, j < ⟨Nat.find hex, hn⟩ → A j = T j := by
        intro j hj
        by_contra hjne
        exact Nat.find_min hex (show j.val < Nat.find hex from hj) ⟨j.isLt, hjne⟩
      refine ⟨⟨Nat.find hex, hn⟩, fun j hj => by rw [hbefore j hj], ?_⟩
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, hne⟩
      intro k hk
      have h1 := (hval ⟨Nat.find hex, hn⟩ k).2.mp hk
      have h2 := (causal A ⟨Nat.find hex, hn⟩ hbefore k (z ⟨Nat.find hex, hn⟩ k)).mp h1
      exact (truth _ k).mpr ⟨_, (hval ⟨Nat.find hex, hn⟩ k).1, h2⟩

#print axioms X

-- End of nexp-cards/c39af108a7405.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_36664db9
