import Mathlib

/-
  nexp-cards/c90f4fe32bd3f_need.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_5fea6fcf.
-/

/-- Card 90f4fe32bd3f. An answer `v` that respects the rejections of column `j` lies inside the tail `{j..m-1}`;
its error at column `j` (Hamming distance to the tail) is then exactly `m - j - |v|`. -/
theorem need_error (m j : ℕ) (v : Finset ℕ) (hv : v ⊆ Finset.Ico j m) :
    (symmDiff v (Finset.Ico j m)).card = m - j - v.card := by
  rw [symmDiff_of_le hv]
  have h := Finset.card_sdiff_add_card_eq_card hv
  rw [Nat.card_Ico] at h
  omega

/-- For a nonempty group `G` sharing `v`: every column has error at most `m - min G - |v|`, the least column has
exactly that error, and `|v| ≤ |I|` for every set `I` containing `v` (in particular the intersection of the
acceptance sets). So the least possible worst error is `m - min G - |I|`, attained at `v = I`. -/
theorem need_group (m : ℕ) (G : Finset ℕ) (hG : G.Nonempty) (v I : Finset ℕ)
    (hv : ∀ j ∈ G, v ⊆ Finset.Ico j m) (hI : v ⊆ I) :
    (∀ j ∈ G, (symmDiff v (Finset.Ico j m)).card ≤ m - G.min' hG - v.card) ∧
    (symmDiff v (Finset.Ico (G.min' hG) m)).card = m - G.min' hG - v.card ∧
    m - G.min' hG - I.card ≤ m - G.min' hG - v.card := by
  refine ⟨?_, need_error m _ v (hv _ (Finset.min'_mem G hG)), ?_⟩
  · intro j hj
    rw [need_error m j v (hv j hj)]
    have := Finset.min'_le G j hj
    omega
  · have := Finset.card_le_card hI
    omega

#print axioms need_error
#print axioms need_group

-- End of nexp-cards/c90f4fe32bd3f_need.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_5fea6fcf
