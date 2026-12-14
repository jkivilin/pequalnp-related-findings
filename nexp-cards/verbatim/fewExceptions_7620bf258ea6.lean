import Mathlib

/-
  nexp-cards/verbatim/fewExceptions_7620bf258ea6.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_4f12cac9.
-/

theorem SP268V.count_lemma (T : ℕ) (s : ℕ → ℕ) (B : ℝ) (hB : 0 < B) (hmono : ∀ t < T, s (t + 1) ≤ s t) (hreal : 1 ≤ s T) :
    (((Finset.range T).filter fun t => (s t : ℝ) ≤ B * ((s t : ℝ) - (s (t + 1) : ℝ))).card : ℝ)
      ≤ B * Real.log (s 0) := by
  have key : ∀ T' : ℕ, T' ≤ T →
      (∑ t ∈ Finset.range T', (if (s t : ℝ) ≤ B * ((s t : ℝ) - (s (t + 1) : ℝ)) then (1 : ℝ) else 0))
        ≤ B * (Real.log (s 0) - Real.log (s T')) ∧ 1 ≤ s T' := by
    have hpos : ∀ T' : ℕ, T' ≤ T → 1 ≤ s T' := by
      intro T' hT'
      induction' h : T - T' with k ih generalizing T'
      · have : T' = T := by omega
        rw [this]; exact hreal
      · have h1 := ih (T' + 1) (by omega) (by omega)
        exact le_trans h1 (hmono T' (by omega))
    intro T' hT'
    refine ⟨?_, hpos T' hT'⟩
    induction T' with
    | zero => simp
    | succ T' ih =>
      have ih' := ih (by omega)
      rw [Finset.sum_range_succ]
      have h1 : (1 : ℝ) ≤ (s (T' + 1) : ℝ) := by exact_mod_cast hpos (T' + 1) hT'
      have h0 : (1 : ℝ) ≤ (s T' : ℝ) := by exact_mod_cast hpos T' (by omega)
      have hle : (s (T' + 1) : ℝ) ≤ (s T' : ℝ) := by exact_mod_cast hmono T' (by omega)
      have hstep : (if (s T' : ℝ) ≤ B * ((s T' : ℝ) - (s (T' + 1) : ℝ)) then (1 : ℝ) else 0)
          ≤ B * (Real.log (s T') - Real.log (s (T' + 1))) := by
        have hlogmono : Real.log (s (T' + 1)) ≤ Real.log (s T') := Real.log_le_log (by linarith) hle
        split_ifs with hheavy
        · -- log (a / c) ≥ 1 - c / a = (a - c) / a ≥ 1 / B
          have ha : (0 : ℝ) < (s T' : ℝ) := by linarith
          have hc : (0 : ℝ) < (s (T' + 1) : ℝ) := by linarith
          have hl := Real.one_sub_inv_le_log_of_pos (div_pos ha hc)
          rw [Real.log_div ha.ne' hc.ne', inv_div] at hl
          have h2 : 1 / B ≤ 1 - (s (T' + 1) : ℝ) / (s T' : ℝ) := by
            rw [div_le_iff₀ hB, sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le,
              ← le_sub_iff_add_le', div_le_iff₀ ha]
            nlinarith
          have h3 : 1 / B ≤ Real.log (s T') - Real.log (s (T' + 1)) := le_trans h2 hl
          calc (1 : ℝ) = B * (1 / B) := by field_simp
            _ ≤ B * (Real.log (s T') - Real.log (s (T' + 1))) := mul_le_mul_of_nonneg_left h3 hB.le
        · exact mul_nonneg hB.le (by linarith)
      have : B * (Real.log (s 0) - Real.log (s (T' + 1)))
          = B * (Real.log (s 0) - Real.log (s T')) + B * (Real.log (s T') - Real.log (s (T' + 1))) := by ring
      rw [this]
      exact add_le_add ih' hstep
  obtain ⟨hk, hpos⟩ := key T (le_refl T)
  rw [Finset.card_filter]
  push_cast
  have hlog : 0 ≤ Real.log (s T) := Real.log_nonneg (by exact_mod_cast hpos)
  calc _ ≤ B * (Real.log (s 0) - Real.log (s T)) := hk
    _ ≤ B * Real.log (s 0) := by nlinarith

/-! Card 7620bf258ea6, the author's setup and statement verbatim (origin proposal), in a fresh namespace as he
asks. -/

namespace FewExceptions

open Finset
variable {C W : Type} [Fintype C] [DecidableEq W]
    (word : C → ℕ → W) (y : ℕ → W)

def pool (i : ℕ) : Finset C := by
  classical
  exact univ.filter (fun c => ∀ j < i, word c j = y j)

theorem mem_pool (i : ℕ) (c : C) : c ∈ pool word y i ↔ ∀ j < i, word c j = y j := by
  unfold pool
  simp

theorem fewExceptions (realizable : ∃ c, ∀ i, word c i = y i)
    (T : ℕ) (B : ℝ) (pos : 0 < B) :
    ∃ S : Finset ℕ, (S.card : ℝ) ≤ B * Real.log (Fintype.card C) ∧
      ∀ i < T, i ∉ S → 1 - 1 / B <
        ((pool word y (i+1)).card : ℝ) / (pool word y i).card := by
  classical
  obtain ⟨c0, hc0⟩ := realizable
  have hone : ∀ i, 1 ≤ (pool word y i).card := fun i =>
    Finset.card_pos.mpr ⟨c0, (mem_pool word y i c0).mpr (fun j _ => hc0 j)⟩
  have hmono : ∀ t < T, (pool word y (t + 1)).card ≤ (pool word y t).card := by
    intro t _
    apply Finset.card_le_card
    intro c hc
    rw [mem_pool] at hc ⊢
    exact fun j hj => hc j (by omega)
  have h0 : (pool word y 0).card = Fintype.card C := by
    have : pool word y 0 = Finset.univ := by
      ext c
      simp [mem_pool]
    rw [this, Finset.card_univ]
  have hcount := SP268V.count_lemma T (fun i => (pool word y i).card) B pos hmono (hone T)
  refine ⟨(Finset.range T).filter fun t => ((pool word y t).card : ℝ)
      ≤ B * (((pool word y t).card : ℝ) - ((pool word y (t + 1)).card : ℝ)), ?_, ?_⟩
  · have := hcount
    simp only [h0] at this
    exact this
  · intro i hi hiS
    have hnot : ¬ ((pool word y i).card : ℝ)
        ≤ B * (((pool word y i).card : ℝ) - ((pool word y (i + 1)).card : ℝ)) := by
      intro hle
      exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hle⟩)
    have hpos : (0 : ℝ) < ((pool word y i).card : ℝ) := by exact_mod_cast hone i
    rw [lt_div_iff₀ hpos]
    have e : (1 - 1 / B) * ((pool word y i).card : ℝ)
        = (B * ((pool word y i).card : ℝ) - ((pool word y i).card : ℝ)) / B := by
      field_simp
    rw [e, div_lt_iff₀ pos]
    push_neg at hnot
    nlinarith

end FewExceptions

-- End of nexp-cards/verbatim/fewExceptions_7620bf258ea6.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_4f12cac9
