import SP276.Table

/-!
# Every coefficient of every L-polynomial, from the table

`aC_table`: for a mask `cm` and `n < 20`, `aC Q (toPoly (pc NB cm)) n = acoef cm n`, a kernel-computable sum.
-/

namespace SP276

open Polynomial
open scoped Classical

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

theorem lows_eq (hcard : Fintype.card F = 2) :
    lows F 10 = (Finset.range 1024).image (toPoly F) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact mem_lows.mpr (degree_toPoly_lt (k := 10) (by simpa using Finset.mem_range.mp hr))
  · rw [card_lows, hcard, Finset.card_image_of_injective _ (fun a b h => toPoly_injective h)]
    simp

theorem sum_units (hcard : Fintype.card F = 2) (f : F[X] → ℤ) :
    (∑ ρ ∈ unitsQ (Qm F), f ρ) =
      ∑ r ∈ Finset.range 1024, if IsCoprime (toPoly F r) (Qm F) then f (toPoly F r) else 0 := by
  unfold unitsQ
  rw [Qm_natDegree, lows_eq hcard, Finset.sum_filter,
    Finset.sum_image (fun a _ b _ h => toPoly_injective h)]

theorem sum_range_list (f : ℕ → ℤ) (n : ℕ) : (∑ r ∈ Finset.range n, f r) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem sum_filterMap {α : Type} (g : ℕ → Option α) (c : α → ℤ) (l : List ℕ) :
    (l.map (fun r => match g r with | none => 0 | some e => c e)).sum = ((l.filterMap g).map c).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filterMap_cons]
    cases g a <;> simp

omit [Fintype F] [CharP F 2] in
theorem natDegree_toPoly_aux {r m : ℕ} (h1 : 2 ^ m ≤ r) (h2 : r < 2 ^ (m + 1)) :
    (toPoly F r).natDegree = m := by
  have hbit : r.testBit m = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : r / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by simpa using h1) (by rw [pow_succ] at h2; omega)
    simp [this]
  have hc : (toPoly F r).coeff m ≠ 0 := by rw [coeff_toPoly, hbit]; simp
  have hne : toPoly F r ≠ 0 := fun h => hc (by rw [h]; simp)
  have hlt : (toPoly F r).natDegree < m + 1 :=
    (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (degree_toPoly_lt (k := m + 1) h2)
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by omega) hc

omit [Fintype F] [CharP F 2] in
theorem natDegree_toPoly {r n : ℕ} (hr : r ≠ 0) :
    (toPoly F r).natDegree = n ↔ 2 ^ n ≤ r ∧ r < 2 ^ (n + 1) := by
  have h1 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 hr
  have h2 : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
  have h3 := natDegree_toPoly_aux (F := F) h1 h2
  constructor
  · intro h
    rw [h3] at h
    subst h
    exact ⟨h1, h2⟩
  · rintro ⟨ha, hb⟩
    exact natDegree_toPoly_aux ha hb

omit [Fintype F] [CharP F 2] in
theorem sgn_b2F (b : Bool) : sgn (b2F F b) = if b then -1 else 1 := by
  cases b <;> simp [sgn, b2F]

omit [Fintype F] [CharP F 2] in
theorem b2F_eq_zero (b : Bool) : b2F F b = 0 ↔ b = false := by
  cases b <;> simp [b2F]

/-- **Every coefficient from the table.** -/
theorem aC_table (h2 : ∀ z : F, z = 0 ∨ z = 1) (hcard : Fintype.card F = 2) (cm n : ℕ) (hn : n < 20) :
    aC (Qm F) (toPoly F (pc NB cm)) n = acoef cm n := by
  have hQ : (Qm F).Monic := Qm_monic
  have hD : (Qm F).natDegree = 10 := Qm_natDegree
  unfold acoef
  rw [← table_eq, ← sum_filterMap entry (contrib cm n), ← sum_range_list]
  by_cases hlow : n < 10
  · rw [aC_low h2 hQ (by rw [hD]; exact hlow), Finset.sum_filter, sum_units hcard]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r < 1024 := Finset.mem_range.mp hr
    obtain ⟨hs, hnone⟩ := entry_sem (F := F) r hr' cm
    cases he : entry r with
    | none => simp [hnone he]
    | some e =>
      obtain ⟨he1, hcop, hlam, -⟩ := hs e he
      have hr0 : r ≠ 0 := by
        rintro rfl
        rw [toPoly_zero] at hcop
        have hu : IsUnit (Qm F) := isCoprime_zero_left.mp hcop
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      simp only [if_pos hcop, contrib, if_pos hlow, he1, hlam, sgn_b2F]
      by_cases hdeg : (toPoly F r).natDegree = n
      · rw [if_pos hdeg, if_pos ((natDegree_toPoly hr0).mp hdeg)]
      · rw [if_neg hdeg, if_neg (fun h => hdeg ((natDegree_toPoly hr0).mpr h))]
  · have hn10 : 10 ≤ n := by omega
    rw [aC_high h2 hcard hQ (by rw [hD]; exact hn10), hD, sum_units hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r < 1024 := Finset.mem_range.mp hr
    obtain ⟨hs, hnone⟩ := entry_sem (F := F) r hr' cm
    cases he : entry r with
    | none => simp [hnone he]
    | some e =>
      obtain ⟨he1, hcop, hlam, hB⟩ := hs e he
      have hcond : (∀ i < n - 10, Bmap (Qm F) (toPoly F (pc NB cm)) (toPoly F r) (X ^ i) = 0) ↔
          (List.range (n - 10)).all (fun j => !(pc e.2 cm).testBit (j + 1)) = true := by
        rw [List.all_eq_true]
        constructor
        · intro h j hj
          have hj' : j < n - 10 := List.mem_range.mp hj
          have := h j hj'
          rw [hB j (by omega), b2F_eq_zero] at this
          simp [this]
        · intro h i hi
          have := h i (List.mem_range.mpr hi)
          rw [hB i (by omega), b2F_eq_zero]
          simpa using this
      have hn9 : n - 9 = (n - 10) + 1 := by omega
      simp only [if_pos hcop, contrib, if_neg hlow]
      by_cases hc : (List.range (n - 10)).all (fun j => !(pc e.2 cm).testBit (j + 1)) = true
      · rw [if_pos (hcond.mpr hc), if_pos hc, hlam, hB (n - 10) (by omega), ← b2F_xor, sgn_b2F, hn9]
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]

end SP276

#print axioms SP276.aC_table
