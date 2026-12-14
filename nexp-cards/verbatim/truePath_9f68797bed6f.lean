import Mathlib

/-
  nexp-cards/verbatim/truePath_9f68797bed6f.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_7c52cb07.
-/

/-! Card 9f68797bed6f, the author's definitions and statement verbatim (origin proposal). -/

variable {C R : Type} [Fintype R] [Nonempty R] {r : ℕ}

noncomputable def hits (test : R → Prop) : Finset R := by
  classical
  exact Finset.univ.filter test

noncomputable def count (test : R → Prop) : ℕ := (hits test).card

def answer (test : C → R → Prop) (b : Bool) : Prop :=
  (b = true → ∃ c, ∀ z, test c z) ∧
  (b = false → ∀ c, 2 * count (test c) ≤ Fintype.card R)

def ext (a p : Fin r → Bool) (i : Fin r) : Prop :=
  (∀ j < i, a j = p j) ∧ a i = true

def lastBit (a p : Fin r → Bool) (d : Bool) : Prop := a = p ∧ d = true

theorem SP268V.mem_hits (test : R → Prop) (z : R) : z ∈ hits test ↔ test z := by
  unfold hits
  simp

/-- Two sets that each hold more than half of `R` meet. -/
theorem SP268V.inter_of_majorities (X Y : Finset R) (hX : Fintype.card R < 2 * X.card)
    (hY : Fintype.card R < 2 * Y.card) : ∃ z, z ∈ X ∧ z ∈ Y := by
  classical
  by_contra h
  push_neg at h
  have hd : Disjoint X Y := Finset.disjoint_left.mpr h
  have h1 := Finset.card_union_eq_card_add_card.mpr hd
  have h2 := Finset.card_le_univ (X ∪ Y)
  omega

theorem truePath (pass : C → R → Prop) (pre : C → R → Fin r → Bool)
    (bit : C → R → Bool) (p : Fin r → Bool) (b : Bool)
    (honest : ∃ c, ∀ z, pass c z ∧ pre c z = p ∧ bit c z = b)
    (decode : ∀ c, Fintype.card R < 2 * count (pass c) →
      ∃ a d, (∀ i, ext a p i → p i = true) ∧ (a = p → d = b) ∧
        Fintype.card R < 2 * count (fun z => pre c z = a ∧ bit c z = d)) :
    (∀ i, answer (fun c z => pass c z ∧ ext (pre c z) p i) (p i)) ∧
    answer (fun c z => pass c z ∧ lastBit (pre c z) p (bit c z)) b := by
  classical
  obtain ⟨c0, h0⟩ := honest
  have maj : ∀ c (test : R → Prop), (∀ z, test z → pass c z) → Fintype.card R < 2 * count test →
      ∃ a d, (∀ i, ext a p i → p i = true) ∧ (a = p → d = b) ∧
        ∃ z, test z ∧ pre c z = a ∧ bit c z = d := by
    intro c test hsub hbig
    have hle : count test ≤ count (pass c) :=
      Finset.card_le_card (fun z hz => (SP268V.mem_hits _ z).mpr (hsub z ((SP268V.mem_hits _ z).mp hz)))
    obtain ⟨a, d, h1, h2, h3⟩ := decode c (by omega)
    obtain ⟨z, hz1, hz2⟩ := SP268V.inter_of_majorities (hits test)
      (hits fun z => pre c z = a ∧ bit c z = d) hbig h3
    exact ⟨a, d, h1, h2, z, (SP268V.mem_hits _ z).mp hz1, (SP268V.mem_hits _ z).mp hz2⟩
  refine ⟨fun i => ?_, ?_⟩
  · unfold answer
    refine ⟨fun hpi => ⟨c0, fun z => And.intro (h0 z).1 ?_⟩, fun hpi c => ?_⟩
    · rw [(h0 z).2.1]
      exact And.intro (fun j _ => rfl) hpi
    · by_contra hlt
      push_neg at hlt
      obtain ⟨a, d, h1, h2, z, hz, hza, _⟩ := maj c _ (fun z hz => hz.1) hlt
      have hext : ext (pre c z) p i := hz.2
      rw [hza] at hext
      have h3 := h1 i hext
      rw [hpi] at h3
      exact Bool.false_ne_true h3
  · unfold answer
    refine ⟨fun hb => ⟨c0, fun z => And.intro (h0 z).1 ?_⟩, fun hb c => ?_⟩
    · exact And.intro (h0 z).2.1 (by rw [(h0 z).2.2]; exact hb)
    · by_contra hlt
      push_neg at hlt
      obtain ⟨a, d, h1, h2, z, hz, hza, hzd⟩ := maj c _ (fun z hz => hz.1) hlt
      have hlast : pre c z = p ∧ bit c z = true := hz.2
      have hap : a = p := by rw [← hza]; exact hlast.1
      have hdb : d = b := h2 hap
      have h3 : bit c z = true := hlast.2
      rw [hzd, hdb, hb] at h3
      exact Bool.false_ne_true h3

-- End of nexp-cards/verbatim/truePath_9f68797bed6f.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_7c52cb07
