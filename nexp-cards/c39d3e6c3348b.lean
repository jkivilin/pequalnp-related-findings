import Mathlib

/-
  nexp-cards/c39d3e6c3348b.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_ba07737c.
-/

/-! Card 39d3e6c3348b, in a formalisation of the model of the parent 90f4fe32bd3f.
Columns are `0, …, m-1`; `A j` is the support of column `j`, assumed inside `{j, …, m-1}`.
A set `G` of columns sharing one answer is feasible at error `e` when
`m - a ≤ e + |⋂_{j ∈ G} A j|` for every `a ∈ G` (equivalently for the least one). -/
namespace SP268I

/-- The common part of the supports of the columns in `G` (inside `{0, …, m-1}`). -/
def inter (m : ℕ) (A : ℕ → Finset ℕ) (G : Finset ℕ) : Finset ℕ :=
  (Finset.range m).filter fun x => ∀ j ∈ G, x ∈ A j

/-- `G` can share one answer at error `e`. -/
def Feas (m e : ℕ) (A : ℕ → Finset ℕ) (G : Finset ℕ) : Prop :=
  ∀ a ∈ G, m ≤ a + e + (inter m A G).card

theorem feas_subset {m e : ℕ} {A : ℕ → Finset ℕ} {G G' : Finset ℕ} (h : Feas m e A G) (hs : G' ⊆ G) :
    Feas m e A G' := by
  intro a ha
  have h1 := h a (hs ha)
  have h2 : (inter m A G).card ≤ (inter m A G').card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx1, fun j hj => hx2 j (hs hj)⟩
  omega

theorem feas_mono {m e e' : ℕ} {A : ℕ → Finset ℕ} {G : Finset ℕ} (h : Feas m e A G) (he : e ≤ e') :
    Feas m e' A G := by
  intro a ha
  have := h a ha
  omega

/-- The last column of a feasible group is at most `e` beyond any of its columns: `max G ≤ min G + e`. -/
theorem last_le {m e : ℕ} {A : ℕ → Finset ℕ} (hA : ∀ j < m, A j ⊆ Finset.Ico j m) {G : Finset ℕ}
    (h : Feas m e A G) {a b : ℕ} (ha : a ∈ G) (hb : b ∈ G) (hbm : b < m) : b ≤ a + e := by
  have h1 := h a ha
  have h2 : (inter m A G).card ≤ m - b := by
    have hsub : inter m A G ⊆ Finset.Ico b m := by
      intro x hx
      exact hA b hbm ((Finset.mem_filter.mp hx).2 b hb)
    have := Finset.card_le_card hsub
    rwa [Nat.card_Ico] at this
  omega

theorem bool_ne (x y z : Bool) (h1 : x ≠ z) (h2 : y ≠ z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

end SP268I

open SP268I in
/-- Two answers: if the columns can be split into two groups feasible at error `e` (given by a labelling with
values `0` and `1`), then three consecutive groups suffice at error `e`, and two at error `e + 1`,
whatever the gap. The consecutive groups are `[0, c₁)`, `[c₁, c₂)`, `[c₂, m)`. -/
theorem X (m e : ℕ) (A : ℕ → Finset ℕ) (hA : ∀ j < m, A j ⊆ Finset.Ico j m) (lab : ℕ → Bool)
    (h0 : Feas m e A ((Finset.range m).filter fun j => lab j = false))
    (h1 : Feas m e A ((Finset.range m).filter fun j => lab j = true)) :
    (∃ c₁ c₂ : ℕ, c₁ ≤ c₂ ∧ c₂ ≤ m ∧ Feas m e A (Finset.Ico 0 c₁) ∧ Feas m e A (Finset.Ico c₁ c₂) ∧
        Feas m e A (Finset.Ico c₂ m)) ∧
    (∃ c : ℕ, c ≤ m ∧ Feas m (e + 1) A (Finset.Ico 0 c) ∧ Feas m (e + 1) A (Finset.Ico c m)) := by
  -- the class of a label
  have hcls : ∀ b : Bool, Feas m e A ((Finset.range m).filter fun j => lab j = b) := by
    intro b; cases b
    · exact h0
    · exact h1
  by_cases hall : ∀ j < m, lab j = lab 0
  · -- one label only: a single interval
    have hfull : Feas m e A (Finset.Ico 0 m) := by
      apply feas_subset (hcls (lab 0))
      intro j hj
      have hjm : j < m := (Finset.mem_Ico.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hall j hjm⟩
    have hempty : Feas m e A (Finset.Ico m m) := by intro a ha; simp at ha
    refine ⟨⟨m, m, le_refl m, le_refl m, hfull, hempty, hempty⟩, ⟨m, le_refl m, feas_mono hfull (by omega), ?_⟩⟩
    intro a ha; simp at ha
  · -- the first column with the other label
    rw [not_forall] at hall
    have hex : ∃ a, a < m ∧ lab a ≠ lab 0 := by
      obtain ⟨j, hj⟩ := hall
      rw [Classical.not_imp] at hj
      exact ⟨j, hj.1, hj.2⟩
    classical
    obtain ⟨a, ⟨ham, hane⟩, hmin⟩ : ∃ a, (a < m ∧ lab a ≠ lab 0) ∧
        ∀ j < a, ¬ (j < m ∧ lab j ≠ lab 0) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    have hbefore : ∀ j < a, lab j = lab 0 := by
      intro j hj
      by_contra hne
      exact hmin j hj ⟨lt_trans hj ham, hne⟩
    have hmpos : 0 < m := by omega
    -- the last column lies in one of the two classes, whose first columns are 0 and a
    have hlast : m ≤ a + e + 1 := by
      by_cases hl : lab (m - 1) = lab 0
      · have := last_le hA (hcls (lab 0))
          (a := 0) (b := m - 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmpos, rfl⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩) (by omega)
        omega
      · have hl' : lab (m - 1) = lab a := bool_ne _ _ _ hl hane
        have := last_le hA (hcls (lab a))
          (a := a) (b := m - 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ham, rfl⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl'⟩) (by omega)
        omega
    have hpre : Feas m e A (Finset.Ico 0 a) := by
      apply feas_subset (hcls (lab 0))
      intro j hj
      have hja : j < a := (Finset.mem_Ico.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hja ham), hbefore j hja⟩
    have hsing : Feas m e A (Finset.Ico a (a + 1)) := by
      apply feas_subset (hcls (lab a))
      intro j hj
      have hja : j = a := by have := Finset.mem_Ico.mp hj; omega
      rw [hja]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ham, rfl⟩
    have htail : Feas m e A (Finset.Ico (a + 1) m) := by
      intro x hx
      have := (Finset.mem_Ico.mp hx).1
      omega
    have htail1 : Feas m (e + 1) A (Finset.Ico a m) := by
      intro x hx
      have := (Finset.mem_Ico.mp hx).1
      omega
    exact ⟨⟨a, a + 1, by omega, by omega, hpre, hsing, htail⟩,
      ⟨a, by omega, feas_mono hpre (by omega), htail1⟩⟩

#print axioms X

-- End of nexp-cards/c39d3e6c3348b.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_ba07737c
