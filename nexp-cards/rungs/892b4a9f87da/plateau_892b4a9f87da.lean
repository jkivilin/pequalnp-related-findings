import Mathlib
/-
  nexp-cards/rungs/892b4a9f87da/plateau_892b4a9f87da.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_f102964e.
-/

open Finset

/-- Card 892b4a9f87da, a lemma for pool strategies. `one j c` says row `j` has a one in column `c`; a pool `C`
of columns misses the rows `miss C` of the group `R` that have no one in `C`. Suppose some pool `CE` of at most
`n` columns hits every eligible row (`E`). If `C` has at most `k` columns and misses as few rows as any pool of
at most `k + n` columns, then `C` hits every eligible row. -/
theorem plateau {Row Col : Type} [DecidableEq Row] [DecidableEq Col] (one : Row → Col → Prop)
    [∀ j c, Decidable (one j c)] (R E : Finset Row) (hE : E ⊆ R) (n k : ℕ)
    (CE : Finset Col) (hCE : CE.card ≤ n) (hhit : ∀ j ∈ E, ∃ c ∈ CE, one j c)
    (C : Finset Col) (hC : C.card ≤ k)
    (hmin : ∀ C' : Finset Col, C'.card ≤ k + n →
      (R.filter (fun j => ∀ c ∈ C, ¬ one j c)).card ≤ (R.filter (fun j => ∀ c ∈ C', ¬ one j c)).card) :
    ∀ j ∈ E, ∃ c ∈ C, one j c := by
  intro j hj
  by_contra hno
  push_neg at hno
  have hsub : R.filter (fun j => ∀ c ∈ C ∪ CE, ¬ one j c) ⊆ (R.filter (fun j => ∀ c ∈ C, ¬ one j c)).erase j := by
    intro i hi
    obtain ⟨hiR, hiall⟩ := mem_filter.mp hi
    refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hiR, fun c hc => hiall c (mem_union_left _ hc)⟩⟩
    rintro rfl
    obtain ⟨c, hc, hone⟩ := hhit i hj
    exact hiall c (mem_union_right _ hc) hone
  have hjmem : j ∈ R.filter (fun j => ∀ c ∈ C, ¬ one j c) := mem_filter.mpr ⟨hE hj, hno⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hjmem] at h1
  have h2 := hmin (C ∪ CE) (le_trans (card_union_le _ _) (by omega))
  have h3 : 0 < (R.filter (fun j => ∀ c ∈ C, ¬ one j c)).card := card_pos.mpr ⟨j, hjmem⟩
  omega

-- End of nexp-cards/rungs/892b4a9f87da/plateau_892b4a9f87da.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_f102964e
