import Mathlib

/-
  nexp-cards/cc84a571f4503.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_40b4484b.
-/

/-- Card c84a571f4503: with `m` touches (`touch i` is the row touched by the `i`-th touch) and a set `Exc` of at
most `e` exceptional rows, any set of rows each of which is exceptional or touched at least `b` times has at most
`e + ⌊m / b⌋` members. -/
theorem X {Row : Type} [DecidableEq Row] (m b e : ℕ) (hb : 0 < b) (touch : Fin m → Row)
    (Exc : Finset Row) (he : Exc.card ≤ e) (H : Finset Row)
    (hH : ∀ ρ ∈ H, ρ ∈ Exc ∨ b ≤ (Finset.univ.filter fun i => touch i = ρ).card) :
    H.card ≤ e + m / b := by
  have hsub : H ⊆ Exc ∪ H.filter (fun ρ => b ≤ (Finset.univ.filter fun i => touch i = ρ).card) := by
    intro ρ hρ
    rcases hH ρ hρ with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, h⟩)
  have hheavy : (H.filter fun ρ => b ≤ (Finset.univ.filter fun i => touch i = ρ).card).card ≤ m / b := by
    rw [Nat.le_div_iff_mul_le hb]
    set H' := H.filter fun ρ => b ≤ (Finset.univ.filter fun i => touch i = ρ).card with hH'
    have h1 : H'.card * b ≤ ∑ ρ ∈ H', (Finset.univ.filter fun i => touch i = ρ).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    have h2 : ∑ ρ ∈ H', (Finset.univ.filter fun i => touch i = ρ).card
        = (Finset.univ.filter fun i => touch i ∈ H').card := by
      rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun i => touch i ∈ H') (t := H')
        (f := touch) (fun i hi => (Finset.mem_filter.mp hi).2)]
      apply Finset.sum_congr rfl
      intro ρ hρ
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨h ▸ hρ, h⟩
      · rintro ⟨_, h⟩; exact h
    have h3 : (Finset.univ.filter fun i => touch i ∈ H').card ≤ m := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => touch i ∈ H')
      simpa using this
    omega
  calc H.card ≤ (Exc ∪ H.filter (fun ρ => b ≤ (Finset.univ.filter fun i => touch i = ρ).card)).card :=
        Finset.card_le_card hsub
    _ ≤ Exc.card + (H.filter fun ρ => b ≤ (Finset.univ.filter fun i => touch i = ρ).card).card :=
        Finset.card_union_le _ _
    _ ≤ e + m / b := Nat.add_le_add he hheavy

#print axioms X

-- End of nexp-cards/cc84a571f4503.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_40b4484b
