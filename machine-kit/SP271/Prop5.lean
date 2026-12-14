import SP271.PT

/-
  machine-kit/SP271/Prop5.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_b12b7ace.
-/

/-! Proposal 5: composition, pairing and bounded iteration for `ComputableInPolyTime`.
The composition and iteration machines are those of pequalnp-proofs main (Library/Machines), restated. -/

theorem SP271.prop_comp_pair_iter :
    (∀ {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (ec : γ → List γΓ)
        (f : α → β) (g : β → γ),
      PEqualNP.Library.ComputableInPolyTime ea eb f →
      PEqualNP.Library.ComputableInPolyTime eb ec g →
      PEqualNP.Library.ComputableInPolyTime ea ec (fun a => g (f a))) ∧
    (∀ f g : List Bool → List Bool,
      PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f →
      PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g →
      PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) PEqualNP.Library.encodePair
        (fun x => (f x, g x))) ∧
    (∀ (g : List Bool → List Bool) (m : List Bool → ℕ) (a : ℕ),
      PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g →
      (∀ y, m (g y) ≤ m y) → (∀ y, (g y).length ≤ y.length + m y) →
      (∀ y, m y ≤ a * y.length + a) →
      PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair (fun x : List Bool => x)
        (fun p : List Bool × List Bool => g^[p.2.length] p.1)) :=
  ⟨fun _ _ _ _ _ hf hg => SP271.Machines.cpt_comp hf hg,
    fun _ _ hf hg => SP271.Machines.cpt_pair hf hg,
    fun g m a hg hm hlen ha => by
      obtain ⟨c⟩ := hg
      exact SP271.Machines.Iter.iter_polyTime_measure g c m a hm hlen ha⟩

#print axioms SP271.prop_comp_pair_iter

-- End of machine-kit/SP271/Prop5.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_b12b7ace
