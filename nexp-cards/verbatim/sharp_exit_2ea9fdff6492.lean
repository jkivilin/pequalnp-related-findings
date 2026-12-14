import Mathlib

/-
  nexp-cards/verbatim/sharp_exit_2ea9fdff6492.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_06d290d6.
-/

/-! Card 2ea9fdff6492, the author's definitions and statement verbatim (origin proposal). -/

def step (A : Finset ℕ) (pins : Finset (ℕ × Bool)) : Finset ℕ :=
  ((A.filter (fun j => (j,false) ∉ pins)) ∪
   ((A.filter (fun j => (j,true) ∉ pins)).image Nat.succ))

def reach (pins : ℕ → Finset (ℕ × Bool)) : ℕ → Finset ℕ
  | 0 => {0}
  | t+1 => step (reach pins t) (pins t)

namespace SP268V

open Finset

theorem mem_step_stay {A : Finset ℕ} {P : Finset (ℕ × Bool)} {j : ℕ} (hj : j ∈ A) (hp : (j, false) ∉ P) :
    j ∈ step A P := by
  unfold step
  exact mem_union_left _ (mem_filter.mpr ⟨hj, hp⟩)

theorem mem_step_move {A : Finset ℕ} {P : Finset (ℕ × Bool)} {j : ℕ} (hj : j ∈ A) (hp : (j, true) ∉ P) :
    j + 1 ∈ step A P := by
  unfold step
  exact mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, hp⟩, rfl⟩)

theorem step_nonempty (A : Finset ℕ) (P : Finset (ℕ × Bool)) (ok : ∀ j, (j, false) ∈ P → (j, true) ∉ P)
    (hA : A.Nonempty) : (step A P).Nonempty := by
  obtain ⟨j, hj⟩ := hA
  by_cases hp : (j, false) ∈ P
  · exact ⟨j + 1, mem_step_move hj (ok j hp)⟩
  · exact ⟨j, mem_step_stay hj hp⟩

/-- Each pin removes at most one successor, and without pins there are `|A| + 1` successors. -/
theorem step_card (A : Finset ℕ) (P : Finset (ℕ × Bool)) (hA : A.Nonempty) :
    A.card + 1 ≤ (step A P).card + P.card := by
  have hsub : insert (A.max' hA + 1) A ⊆ step A P ∪ P.image (fun q => if q.2 then q.1 + 1 else q.1) := by
    intro x hx
    rw [mem_insert] at hx
    rcases hx with rfl | hx
    · by_cases hp : (A.max' hA, true) ∈ P
      · exact mem_union_right _ (mem_image.mpr ⟨_, hp, by simp⟩)
      · exact mem_union_left _ (mem_step_move (max'_mem _ _) hp)
    · by_cases hp : (x, false) ∈ P
      · exact mem_union_right _ (mem_image.mpr ⟨_, hp, by simp⟩)
      · exact mem_union_left _ (mem_step_stay hx hp)
  have hnot : A.max' hA + 1 ∉ A := fun h => by
    have := le_max' A _ h
    omega
  have h1 : (insert (A.max' hA + 1) A).card = A.card + 1 := card_insert_of_notMem hnot
  have h2 := card_le_card hsub
  have h3 := card_union_le (step A P) (P.image (fun q => if q.2 then q.1 + 1 else q.1))
  have h4 : (P.image (fun q : ℕ × Bool => if q.2 then q.1 + 1 else q.1)).card ≤ P.card := card_image_le
  omega

/-- If no successor has parity `b`, every site has a pin. -/
theorem step_parity (A : Finset ℕ) (P : Finset (ℕ × Bool)) (b : ℕ) (hb : b < 2)
    (hno : ∀ j ∈ step A P, j % 2 ≠ b) : A.card ≤ P.card := by
  have hsub : A ⊆ P.image Prod.fst := by
    intro j hj
    by_contra hni
    have h1 : (j, false) ∉ P := fun h => hni (mem_image.mpr ⟨_, h, rfl⟩)
    have h2 : (j, true) ∉ P := fun h => hni (mem_image.mpr ⟨_, h, rfl⟩)
    have a1 := hno j (mem_step_stay hj h1)
    have a2 := hno (j + 1) (mem_step_move hj h2)
    omega
  exact le_trans (card_le_card hsub) card_image_le

end SP268V

theorem sharp_exit (pins : ℕ → Finset (ℕ × Bool))
    (ok : ∀ t j, (j,false) ∈ pins t → (j,true) ∉ pins t) (t : ℕ)
    (budget : ∑ i ∈ Finset.range (t+1), (pins i).card ≤ t)
    (b : ℕ) (bit : b < 2) :
    ∃ j ∈ reach pins (t+1), j % 2 = b := by
  by_contra hcon
  push_neg at hcon
  have ind : ∀ i, (reach pins i).Nonempty ∧
      i + 1 ≤ (reach pins i).card + ∑ i' ∈ Finset.range i, (pins i').card := by
    intro i
    induction i with
    | zero => exact ⟨⟨0, by simp [reach]⟩, by simp [reach]⟩
    | succ i ih =>
      refine ⟨SP268V.step_nonempty _ _ (ok i) ih.1, ?_⟩
      rw [Finset.sum_range_succ]
      have h1 := SP268V.step_card (reach pins i) (pins i) ih.1
      have h2 := ih.2
      show i + 1 + 1 ≤ (step (reach pins i) (pins i)).card + _
      omega
  have h1 := (ind t).2
  have h2 := SP268V.step_parity (reach pins t) (pins t) b bit (fun j hj => hcon j hj)
  rw [Finset.sum_range_succ] at budget
  omega

-- End of nexp-cards/verbatim/sharp_exit_2ea9fdff6492.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_06d290d6
