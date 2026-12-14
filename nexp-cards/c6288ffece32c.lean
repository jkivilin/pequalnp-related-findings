import Mathlib

/-
  nexp-cards/c6288ffece32c.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_67f4ff53.
-/

variable {X Q W : Type} {k : ℕ}
    (base : Q → Fin k) (coord : Q → W ≃ W) (test : Fin k → W → Prop)
    (no : X → Q → Prop) (yes : X → Q → W → Prop)

def passes (x y : X) : Prop :=
  ∀ p w q, yes x p w → no y q → base p = base q →
    ¬ test (base q) (coord q ((coord q).symm (coord p w)))

/-- Card 6288ffece32c, the author's statement `fresh`: along a legal run every corrected negative uses a base
not used by an earlier correction, so there are at most `k` corrections. -/
theorem fresh (m : ℕ) (f : ℕ → X)
    (valid : ∀ x q w, yes x q w → test (base q) (coord q w))
    (ok : ∀ i j, i ≤ j → j ≤ m → passes base coord test no yes (f i) (f j))
    (steps : ∀ i < m, ∃ q w, no (f i) q ∧ yes (f (i+1)) q w) :
    (∃ q : Fin m → Q, (∀ i, no (f i.val) (q i) ∧ ∃ w, yes (f (i.val+1)) (q i) w) ∧
      Function.Injective (base ∘ q)) ∧ m ≤ k := by
  have hch : ∀ i : Fin m, ∃ q w, no (f i.val) q ∧ yes (f (i.val + 1)) q w := fun i => steps i.val i.isLt
  choose q w hq using hch
  have hinj : Function.Injective (base ∘ q) := by
    have key : ∀ i i' : Fin m, i < i' → base (q i) ≠ base (q i') := by
      intro i i' hlt heq
      have hpass := ok (i.val + 1) i'.val hlt (le_of_lt i'.isLt)
      have h1 := hpass (q i) (w i) (q i') (hq i).2 (hq i').1 heq
      rw [Equiv.apply_symm_apply] at h1
      have h2 := valid _ _ _ (hq i).2
      rw [heq] at h2
      exact h1 h2
    intro i i' heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i i' h heq
    · exact key i' i h heq.symm
  refine ⟨⟨q, fun i => ⟨(hq i).1, w i, (hq i).2⟩, hinj⟩, ?_⟩
  have := Fintype.card_le_of_injective _ hinj
  simpa using this

#print axioms fresh

-- End of nexp-cards/c6288ffece32c.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_67f4ff53
