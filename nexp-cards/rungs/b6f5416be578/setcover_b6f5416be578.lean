import Mathlib

/-
  nexp-cards/rungs/b6f5416be578/setcover_b6f5416be578.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_f0763df1.
-/

namespace SP268S

/-- Block `j`: the `n` consecutive numbers starting at `n + n*j`. -/
def Bk (n j : ℕ) : Finset ℕ := (Finset.range n).image (fun r => n + n*j + r)

def okk (n s : ℕ) (C : ℕ → ℕ → Prop) (i : ℕ) (A : Finset ℕ) : Prop :=
  n+n*s-i ≤ n*s+A.card ∧ ∀ t ∈ A, i < n ∧ ∃ j < s, C i j ∧ t ∈ Bk n j

theorem mem_Bk {n j t : ℕ} : t ∈ Bk n j ↔ ∃ r, r < n ∧ n + n*j + r = t := by
  unfold Bk
  simp only [Finset.mem_image, Finset.mem_range]

theorem Bk_idx {n j t : ℕ} (h : t ∈ Bk n j) : (t - n)/n = j := by
  obtain ⟨r, hr, rfl⟩ := mem_Bk.mp h
  have e : n + n*j + r - n = n*j + r := by omega
  rw [e]
  have h1 := Nat.mul_comm j n
  have h2 : (j+1)*n = n*j + n := by ring
  apply Nat.div_eq_of_lt_le
  · omega
  · omega

theorem Bk_range {n s j t : ℕ} (hj : j < s) (h : t ∈ Bk n j) : n ≤ t ∧ t < n + n*s := by
  obtain ⟨r, hr, rfl⟩ := mem_Bk.mp h
  have := Nat.mul_le_mul_left n (show j + 1 ≤ s from hj)
  rw [Nat.mul_succ] at this
  omega

theorem Bk_card (n j : ℕ) : (Bk n j).card = n := by
  unfold Bk
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  have h' : n + n*j + a = n + n*j + b := h
  omega

theorem ok_block {n s : ℕ} {C : ℕ → ℕ → Prop} {i j : ℕ} (hi : i < n) (hj : j < s) (hc : C i j) :
    okk n s C i (Bk n j) :=
  ⟨by rw [Bk_card]; omega, fun _ ht => ⟨hi, j, hj, hc, ht⟩⟩

theorem ok_empty {n s : ℕ} {C : ℕ → ℕ → Prop} {i : ℕ} (hi : n ≤ i) : okk n s C i ∅ := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_empty]; omega
  · intro t ht; simp at ht

theorem ok_nonempty {n s : ℕ} {C : ℕ → ℕ → Prop} {i : ℕ} {A : Finset ℕ} (hi : i < n)
    (h : okk n s C i A) : A.Nonempty := by
  rw [← Finset.card_pos]
  have := h.1
  omega

theorem ok_C {n s : ℕ} {C : ℕ → ℕ → Prop} {i t : ℕ} {A : Finset ℕ} (h : okk n s C i A)
    (ht : t ∈ A) : (t - n)/n < s ∧ C i ((t - n)/n) := by
  obtain ⟨_, j, hj, hc, hb⟩ := h.2 t ht
  rw [Bk_idx hb]
  exact ⟨hj, hc⟩

theorem uncovered {n s : ℕ} {C : ℕ → ℕ → Prop} {i : ℕ} {A : Finset ℕ} (h : okk n s C i A) :
    ((Finset.range (n+n*s)).filter (fun t => i ≤ t ∧ t ∉ A)).card ≤ n*s := by
  have hsub : (Finset.range (n+n*s)).filter (fun t => i ≤ t ∧ t ∉ A) ∪ A ⊆ Finset.Ico i (n+n*s) := by
    intro t ht
    rcases Finset.mem_union.mp ht with h1 | h1
    · have := Finset.mem_filter.mp h1
      exact Finset.mem_Ico.mpr ⟨this.2.1, Finset.mem_range.mp this.1⟩
    · obtain ⟨hin, j, hj, _, hb⟩ := h.2 t h1
      have := Bk_range hj hb
      exact Finset.mem_Ico.mpr ⟨by omega, this.2⟩
  have hdisj : Disjoint ((Finset.range (n+n*s)).filter (fun t => i ≤ t ∧ t ∉ A)) A := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    exact (Finset.mem_filter.mp h1).2.2 h2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_eq_card_add_card.mpr hdisj, Nat.card_Ico] at hc
  have := h.1
  omega

/-- The block index of the least element of `A`. -/
noncomputable def pick (n : ℕ) (A : Finset ℕ) : ℕ :=
  if h : A.Nonempty then (A.min' h - n)/n else 0

theorem cover_of_family {n s : ℕ} {C : ℕ → ℕ → Prop} (D : Finset (Finset ℕ))
    (hD : ∀ i < n, ∃ A ∈ D, okk n s C i A) :
    ∃ J : Finset ℕ, J.card ≤ D.card ∧ ∀ i < n, ∃ j ∈ J, j < s ∧ C i j := by
  classical
  refine ⟨D.image (pick n), Finset.card_image_le, ?_⟩
  intro i hi
  obtain ⟨A, hA, hok⟩ := hD i hi
  have hne := ok_nonempty hi hok
  have hp : pick n A = (A.min' hne - n)/n := by unfold pick; rw [dif_pos hne]
  have := ok_C hok (Finset.min'_mem A hne)
  exact ⟨pick n A, Finset.mem_image_of_mem _ hA, by rw [hp]; exact this.1, by rw [hp]; exact this.2⟩

theorem family_of_cover {n s : ℕ} {C : ℕ → ℕ → Prop} (J : Finset ℕ)
    (hJ : ∀ i < n, ∃ j ∈ J, j < s ∧ C i j) :
    ∃ F : Finset (Finset ℕ), F.card ≤ J.card+1 ∧ ∀ i < n+n*s, ∃ A ∈ F, okk n s C i A := by
  classical
  refine ⟨insert ∅ (J.image (Bk n)), ?_, ?_⟩
  · exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_image_le)
  · intro i _
    rcases Nat.lt_or_ge i n with hi | hi
    · obtain ⟨j, hj, hjs, hc⟩ := hJ i hi
      exact ⟨Bk n j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj), ok_block hi hjs hc⟩
    · exact ⟨∅, Finset.mem_insert_self _ _, ok_empty hi⟩

theorem strip {n s : ℕ} {C : ℕ → ℕ → Prop} (hn : 0 < n) (hs : 0 < s) (F : Finset (Finset ℕ))
    (hF : ∀ i < n+n*s, ∃ A ∈ F, okk n s C i A) :
    ∃ D : Finset (Finset ℕ), D.card+1 ≤ F.card ∧ ∀ A, A ∈ D ↔ A ∈ F ∧ ∃ i < n, okk n s C i A := by
  classical
  have hns : 0 < n*s := Nat.mul_pos hn hs
  obtain ⟨A0, hA0, hok0⟩ := hF n (by omega)
  have hnot : ¬ ∃ i < n, okk n s C i A0 := by
    rintro ⟨i, hi, hok⟩
    obtain ⟨t, ht⟩ := ok_nonempty hi hok
    have := (hok0.2 t ht).1
    omega
  refine ⟨F.filter (fun A => ∃ i < n, okk n s C i A), ?_, fun A => Finset.mem_filter⟩
  have hsub : F.filter (fun A => ∃ i < n, okk n s C i A) ⊆ F.erase A0 := by
    intro A hA
    have := Finset.mem_filter.mp hA
    exact Finset.mem_erase.mpr ⟨fun e => hnot (by rw [← e]; exact this.2), this.1⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hA0] at h1
  have h2 : 0 < F.card := Finset.card_pos.mpr ⟨A0, hA0⟩
  omega

theorem cover_of_full {n s : ℕ} {C : ℕ → ℕ → Prop} (hn : 0 < n) (hs : 0 < s) (F : Finset (Finset ℕ))
    (hF : ∀ i < n+n*s, ∃ A ∈ F, okk n s C i A) :
    ∃ J : Finset ℕ, J.card+1 ≤ F.card ∧ ∀ i < n, ∃ j ∈ J, j < s ∧ C i j := by
  obtain ⟨D, hD, hmem⟩ := strip hn hs F hF
  obtain ⟨J, hJ, hc⟩ := cover_of_family (n := n) (s := s) (C := C) D (fun i hi => by
    obtain ⟨A, hA, hok⟩ := hF i (by omega)
    exact ⟨A, (hmem A).mpr ⟨hA, i, hi, hok⟩, hok⟩)
  exact ⟨J, by omega, hc⟩

end SP268S

/-- Hub task 9dea19aef09a (open prove task in the subtree of 45b8128cc4bc). -/
theorem X : ∀ (n s : ℕ) (C : ℕ → ℕ → Prop), let B := fun j : ℕ => (Finset.range n).image (fun r => n + n*j + r)
let ok := fun (i : ℕ) (A : Finset ℕ) => n+n*s-i ≤ n*s+A.card ∧ ∀ t ∈ A, i < n ∧ ∃ j < s, C i j ∧ t ∈ B j
0 < n → 0 < s → ∀ k : ℕ, (∃ F : Finset (Finset ℕ), F.card ≤ k+1 ∧ ∀ i < n+n*s, ∃ A ∈ F, ok i A) ↔ ∃ J : Finset ℕ, J.card ≤ k ∧ ∀ i < n, ∃ j ∈ J, j < s ∧ C i j := by
  intro n s C B ok hn hs k
  constructor
  · rintro ⟨F, hFk, hF⟩
    obtain ⟨J, hJ, hc⟩ := SP268S.cover_of_full (C := C) hn hs F hF
    exact ⟨J, by omega, hc⟩
  · rintro ⟨J, hJk, hJ⟩
    obtain ⟨F, hF, hc⟩ := SP268S.family_of_cover (n := n) (s := s) (C := C) J hJ
    exact ⟨F, by omega, hc⟩

-- End of nexp-cards/rungs/b6f5416be578/setcover_b6f5416be578.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_f0763df1
