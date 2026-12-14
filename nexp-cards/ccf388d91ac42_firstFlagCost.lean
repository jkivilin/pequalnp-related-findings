import Mathlib

/-
  nexp-cards/ccf388d91ac42_firstFlagCost.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_de5a9550.
-/

open Finset Module

/-- Card cf388d91ac42, the author's statement `firstFlagCost`. -/
theorem X {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (n H : ℕ) (B : ℕ → Submodule K E)
    (D : ℕ → ℕ → Submodule K E)
    (start : ∀ j, D 0 (j+1) = ⊥)
    (flag : ∀ i, Antitone (D i))
    (step : ∀ i < n, ∀ j < H,
      D (i+1) (j+1) ≤ D i (j+1) ⊔ (D i j ⊓ B i))
    (full : D n H = ⊤) :
    H * finrank K E ≤ ∑ i ∈ range n, finrank K (B i) := by
  -- one step raises the potential Σ_{j<H} dim D i (j+1) by at most dim B i
  have hstep : ∀ i < n, ∑ j ∈ range H, finrank K (D (i + 1) (j + 1))
      ≤ ∑ j ∈ range H, finrank K (D i (j + 1)) + finrank K (B i) := by
    intro i hi
    have hj : ∀ j ∈ range H, finrank K (D (i + 1) (j + 1)) + finrank K ↥(D i (j + 1) ⊓ B i)
        ≤ finrank K (D i (j + 1)) + finrank K ↥(D i j ⊓ B i) := by
      intro j hj
      have h1 := Submodule.finrank_mono (step i hi j (Finset.mem_range.mp hj))
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (D i (j + 1)) (D i j ⊓ B i)
      have h3 : D i (j + 1) ⊓ (D i j ⊓ B i) = D i (j + 1) ⊓ B i := by
        rw [← inf_assoc, inf_eq_left.mpr (flag i (Nat.le_succ j))]
      rw [h3] at h2
      omega
    have hsum := Finset.sum_le_sum hj
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have htel : ∑ j ∈ range H, finrank K ↥(D i (j + 1) ⊓ B i) + finrank K ↥(D i 0 ⊓ B i)
        = ∑ j ∈ range H, finrank K ↥(D i j ⊓ B i) + finrank K ↥(D i H ⊓ B i) := by
      rw [← Finset.sum_range_succ' (fun j => finrank K ↥(D i j ⊓ B i)) H,
        Finset.sum_range_succ (fun j => finrank K ↥(D i j ⊓ B i)) H]
    have h0 : finrank K ↥(D i 0 ⊓ B i) ≤ finrank K (B i) := Submodule.finrank_mono inf_le_right
    omega
  have hind : ∀ i, i ≤ n → ∑ j ∈ range H, finrank K (D i (j + 1)) ≤ ∑ i' ∈ range i, finrank K (B i') := by
    intro i
    induction i with
    | zero =>
      intro _
      have : ∀ j ∈ range H, finrank K (D 0 (j + 1)) = 0 := by
        intro j _; rw [start j]; simp
      rw [Finset.sum_congr rfl this]; simp
    | succ i ih =>
      intro hi
      rw [Finset.sum_range_succ]
      exact le_trans (hstep i (by omega)) (Nat.add_le_add_right (ih (by omega)) _)
  have htop : ∀ j ∈ range H, finrank K (D n (j + 1)) = finrank K E := by
    intro j hj
    have hle : D n H ≤ D n (j + 1) := flag n (by have := Finset.mem_range.mp hj; omega)
    rw [full] at hle
    rw [top_le_iff.mp hle]; simp
  have := hind n (le_refl n)
  rw [Finset.sum_congr rfl htop, Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  exact this

#print axioms X

-- End of nexp-cards/ccf388d91ac42_firstFlagCost.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_de5a9550
