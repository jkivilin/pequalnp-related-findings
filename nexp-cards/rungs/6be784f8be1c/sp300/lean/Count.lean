import SP300.Vote

/-!
# Card 6be784f8be1c: the vote test with a free ratio, part 2 (counts, moments, a good ratio)

`kap k lam = ∑_{x ∉ {0,1}} sg(tr(lam/x + lam/(x+1)))`. The class sizes are `(q - 2 ∓ kap)/4`, the sum of `kap` over
`lam ≠ 0` is `-(q-2)`, the sum of squares is at least `(q-2)(q+2)`, and with the character-sum bound some `lam` has
`kap ≤ -12`.
-/

namespace SP300

open SP282

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- The character sum attached to the ratio `lam`. -/
def kap (k : ℕ) (lam : K) : ℤ := ∑ x ∈ Dpts K, sg (trK k (lam / x + lam / (x + 1)))

omit [CharP K 2] in
theorem univ_eq : (Finset.univ : Finset K) = insert 0 (insert 1 (Dpts K)) := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, mem_Dpts, true_iff]
  by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp [h0, h1]

omit [CharP K 2] in
theorem zero_notMem : (0 : K) ∉ insert 1 (Dpts K) := by
  simp [mem_Dpts]

omit [CharP K 2] in
theorem one_notMem : (1 : K) ∉ Dpts K := by
  simp [mem_Dpts]

omit [CharP K 2] in
theorem Dpts_card : (Dpts K).card + 2 = Fintype.card K := by
  rw [← Finset.card_univ, univ_eq, Finset.card_insert_of_notMem zero_notMem,
    Finset.card_insert_of_notMem one_notMem]

omit [Fintype K] [CharP K 2] in
theorem sg_zero : sg (0 : K) = 1 := by simp [sg]

omit [Fintype K] [CharP K 2] in
theorem sg_one : sg (1 : K) = -1 := by simp [sg]

omit [Fintype K] [CharP K 2] in
theorem sg_cases (z : K) : sg z = 1 ∨ sg z = -1 := by
  unfold sg; split_ifs <;> simp

omit [DecidableEq K] [Fintype K] in
theorem ne_add_one (x : K) : x ≠ x + 1 := by
  intro h
  have := congrArg (fun t => t + x) h
  simp only [CharTwo.add_self_eq_zero] at this
  have e : x + 1 + x = 1 := by rw [add_comm x 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [e] at this
  exact one_ne_zero this.symm

theorem sum_s2 (k : ℕ) (lam : K) :
    ∑ x ∈ Dpts K, sg (trK k (lam / (x + 1))) = ∑ x ∈ Dpts K, sg (trK k (lam / x)) := by
  refine Finset.sum_nbij' (fun x => x + 1) (fun x => x + 1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨a, b⟩ := (mem_Dpts x).mp hx
    exact (mem_Dpts _).mpr ⟨(ne1_iff x).mpr b, (ne0_iff x).mpr a⟩
  · intro x hx
    obtain ⟨a, b⟩ := (mem_Dpts x).mp hx
    exact (mem_Dpts _).mpr ⟨(ne1_iff x).mpr b, (ne0_iff x).mpr a⟩
  · intro x _; exact add11 x
  · intro x _; exact add11 x
  · intro x _; rfl

theorem sum_s1 {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (lam : K) (hlam : lam ≠ 0) :
    ∑ x ∈ Dpts K, sg (trK k (lam / x)) = -1 - sg (trK k lam) := by
  have h1 : ∑ x ∈ Dpts K, sg (trK k (lam / x)) = ∑ y ∈ Dpts K, sg (trK k (lam * y)) := by
    refine Finset.sum_nbij' (fun x => x⁻¹) (fun x => x⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨a, b⟩ := (mem_Dpts x).mp hx
      exact (mem_Dpts _).mpr ⟨inv_ne_zero a, fun h => b (inv_eq_one.mp h)⟩
    · intro x hx
      obtain ⟨a, b⟩ := (mem_Dpts x).mp hx
      exact (mem_Dpts _).mpr ⟨inv_ne_zero a, fun h => b (inv_eq_one.mp h)⟩
    · intro x _; exact inv_inv x
    · intro x _; exact inv_inv x
    · intro x _; rw [div_eq_mul_inv]
  have h2 := lin_sum_zero hK hk lam hlam
  rw [univ_eq, Finset.sum_insert zero_notMem, Finset.sum_insert one_notMem, mul_zero, trK_zero, mul_one,
    sg_zero] at h2
  rw [h1]; linarith

omit [CharP K 2] [Fintype K] [DecidableEq K] in
theorem sum_expand (s : Finset K) (a b : K → ℤ) (e1 e2 : ℤ) :
    ∑ x ∈ s, (1 + e1 * a x) * (1 + e2 * b x) =
      s.card + e1 * ∑ x ∈ s, a x + e2 * ∑ x ∈ s, b x + e1 * e2 * ∑ x ∈ s, a x * b x := by
  have h : ∀ x, (1 + e1 * a x) * (1 + e2 * b x) = 1 + e1 * a x + e2 * b x + e1 * e2 * (a x * b x) :=
    fun x => by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp

/-- **The class sizes.** -/
theorem counts {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (lam : K) (hlam : lam ≠ 0) :
    4 * ((D01 k lam).card : ℤ) = (Fintype.card K : ℤ) - 2 - kap k lam ∧
    4 * ((D10 k lam).card : ℤ) = (Fintype.card K : ℤ) - 2 - kap k lam ∧
    4 * ((D00 k lam).card : ℤ) ≤ (Fintype.card K : ℤ) - 2 + kap k lam := by
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have hn : ((Dpts K).card : ℤ) = (Fintype.card K : ℤ) - 2 := by
    have := Dpts_card (K := K)
    have h' : (((Dpts K).card + 2 : ℕ) : ℤ) = (Fintype.card K : ℤ) := by exact_mod_cast this
    push_cast at h'; linarith
  have hP : kap k lam = ∑ x ∈ Dpts K, sg (trK k (lam / x)) * sg (trK k (lam / (x + 1))) := by
    unfold kap
    exact Finset.sum_congr rfl fun x _ => sg_add hK _ _
  have hS2 := sum_s2 k lam
  have hS1 := sum_s1 hK hk lam hlam
  have hsg := sg_cases (trK k lam)
  have c01 : 4 * ((D01 k lam).card : ℤ) =
      ∑ x ∈ Dpts K, (1 + 1 * sg (trK k (lam / x))) * (1 + (-1) * sg (trK k (lam / (x + 1)))) := by
    unfold D01
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases trK_01 hK (lam / x) with a | a <;> rcases trK_01 hK (lam / (x + 1)) with b | b <;>
      simp [a, b, sg, h10]
  have c10 : 4 * ((D10 k lam).card : ℤ) =
      ∑ x ∈ Dpts K, (1 + (-1) * sg (trK k (lam / x))) * (1 + 1 * sg (trK k (lam / (x + 1)))) := by
    unfold D10
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases trK_01 hK (lam / x) with a | a <;> rcases trK_01 hK (lam / (x + 1)) with b | b <;>
      simp [a, b, sg, h10]
  have c00 : 4 * ((D00 k lam).card : ℤ) =
      ∑ x ∈ Dpts K, (1 + 1 * sg (trK k (lam / x))) * (1 + 1 * sg (trK k (lam / (x + 1)))) := by
    unfold D00
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases trK_01 hK (lam / x) with a | a <;> rcases trK_01 hK (lam / (x + 1)) with b | b <;>
      simp [a, b, sg, h10]
  rw [sum_expand] at c01 c10 c00
  rw [← hP, hS2, hS1, hn] at c01 c10 c00
  refine ⟨by linarith, by linarith, ?_⟩
  rcases hsg with h | h <;> rw [h] at c00 <;> linarith

/-- The points with `lam ≠ 0`. -/
def Lam (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset K := (Finset.univ : Finset K).erase 0

omit [CharP K 2] in
theorem Lam_card : ((Lam K).card : ℤ) = (Fintype.card K : ℤ) - 1 := by
  unfold Lam
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have : 1 ≤ Fintype.card K := Fintype.card_pos
  push_cast [Nat.cast_sub this]
  ring

theorem nzsum {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (μ : K) (hμ : μ ≠ 0) :
    ∑ lam ∈ Lam K, sg (trK k (lam * μ)) = -1 := by
  have h := lin_sum_zero hK hk μ hμ
  have h2 : ∑ lam ∈ Lam K, sg (trK k (μ * lam)) =
      ∑ lam : K, sg (trK k (μ * lam)) - sg (trK k (μ * 0)) :=
    Finset.sum_erase_eq_sub (Finset.mem_univ 0)
  rw [h, mul_zero, trK_zero, sg_zero] at h2
  rw [← h2.trans (by norm_num : (0 : ℤ) - 1 = -1)]
  exact Finset.sum_congr rfl fun lam _ => by rw [mul_comm]

omit [CharP K 2] in
theorem zsum (k : ℕ) : ∑ lam ∈ Lam K, sg (trK k (lam * 0)) = (Fintype.card K : ℤ) - 1 := by
  simp only [mul_zero, trK_zero, sg_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Lam_card

theorem kap_eq (k : ℕ) (lam : K) :
    kap k lam = ∑ x ∈ Dpts K, sg (trK k (lam * (x⁻¹ + (x + 1)⁻¹))) := by
  unfold kap
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_add]

omit [Fintype K] [DecidableEq K] in
theorem w_ne (x : K) : x⁻¹ + (x + 1)⁻¹ ≠ 0 := by
  intro h
  have h' := inv_injective (CharTwo.add_eq_zero.mp h)
  exact ne_add_one x h'

/-- **First moment.** -/
theorem moment1 {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) :
    ∑ lam ∈ Lam K, kap k lam = -((Dpts K).card : ℤ) := by
  simp_rw [kap_eq]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun x _ => nzsum hK hk _ (w_ne x))]
  simp

/-- **Second moment, lower bound.** -/
theorem moment2 {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) :
    ((Dpts K).card : ℤ) * (2 * (Fintype.card K : ℤ) - (Dpts K).card) ≤ ∑ lam ∈ Lam K, kap k lam ^ 2 := by
  have hsq : ∀ lam : K, kap k lam ^ 2 = ∑ x ∈ Dpts K, ∑ x' ∈ Dpts K,
      sg (trK k (lam * ((x⁻¹ + (x + 1)⁻¹) + (x'⁻¹ + (x' + 1)⁻¹)))) := by
    intro lam
    rw [kap_eq, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [mul_add lam (x⁻¹ + (x + 1)⁻¹) (x'⁻¹ + (x' + 1)⁻¹), sg_add hK]
  have hswap : ∑ lam ∈ Lam K, kap k lam ^ 2 = ∑ x ∈ Dpts K, ∑ x' ∈ Dpts K, ∑ lam ∈ Lam K,
      sg (trK k (lam * ((x⁻¹ + (x + 1)⁻¹) + (x'⁻¹ + (x' + 1)⁻¹)))) := by
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  have hg : ∀ μ : K, (-1 : ℤ) ≤ ∑ lam ∈ Lam K, sg (trK k (lam * μ)) := by
    intro μ
    by_cases hμ : μ = 0
    · rw [hμ, zsum]
      have : (1 : ℤ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
      linarith
    · rw [nzsum hK hk μ hμ]
  have hrow : ∀ x ∈ Dpts K, 2 * (Fintype.card K : ℤ) - (Dpts K).card ≤ ∑ x' ∈ Dpts K, ∑ lam ∈ Lam K,
      sg (trK k (lam * ((x⁻¹ + (x + 1)⁻¹) + (x'⁻¹ + (x' + 1)⁻¹)))) := by
    intro x hx
    obtain ⟨a, b⟩ := (mem_Dpts x).mp hx
    have hx1 : x + 1 ∈ Dpts K := (mem_Dpts _).mpr ⟨(ne1_iff x).mpr b, (ne0_iff x).mpr a⟩
    have hsub : ({x, x + 1} : Finset K) ⊆ Dpts K := by
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]; exact hx
      · rw [Finset.mem_singleton.mp h]; exact hx1
    have h1 : ∑ x' ∈ ({x, x + 1} : Finset K), ((∑ lam ∈ Lam K,
        sg (trK k (lam * ((x⁻¹ + (x + 1)⁻¹) + (x'⁻¹ + (x' + 1)⁻¹))))) + 1) ≤
        ∑ x' ∈ Dpts K, ((∑ lam ∈ Lam K,
        sg (trK k (lam * ((x⁻¹ + (x + 1)⁻¹) + (x'⁻¹ + (x' + 1)⁻¹))))) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => by linarith [hg ((x⁻¹ + (x + 1)⁻¹) + (y⁻¹ + (y + 1)⁻¹))])
    rw [Finset.sum_pair (ne_add_one x)] at h1
    have e1 : (x⁻¹ + (x + 1)⁻¹) + (x⁻¹ + (x + 1)⁻¹) = 0 := CharTwo.add_self_eq_zero _
    have e2 : (x⁻¹ + (x + 1)⁻¹) + ((x + 1)⁻¹ + (x + 1 + 1)⁻¹) = 0 := by
      rw [add11, add_comm (x + 1)⁻¹ x⁻¹]; exact CharTwo.add_self_eq_zero _
    rw [e1, e2, zsum] at h1
    rw [Finset.sum_add_distrib] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    linarith
  rw [hswap]
  calc ((Dpts K).card : ℤ) * (2 * (Fintype.card K : ℤ) - (Dpts K).card)
      = ∑ _x ∈ Dpts K, (2 * (Fintype.card K : ℤ) - (Dpts K).card) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hrow

/-- **A good ratio exists.** -/
theorem exists_lam {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (hW : WeilAt K k) (w : ℕ)
    (hqw : Fintype.card K ≤ w * w) (hbig : 20 * w + 21 < Fintype.card K) :
    ∃ lam : K, lam ≠ 0 ∧ kap k lam ≤ -12 := by
  by_contra hno
  push Not at hno
  have hn : ((Dpts K).card : ℤ) = (Fintype.card K : ℤ) - 2 := by
    have := Dpts_card (K := K)
    have h' : (((Dpts K).card + 2 : ℕ) : ℤ) = (Fintype.card K : ℤ) := by exact_mod_cast this
    push_cast at h'; linarith
  have hpt : ∀ lam ∈ Lam K, kap k lam ^ 2 ≤ (2 * (w : ℤ) + 1 - 11) * kap k lam + 11 * (2 * (w : ℤ) + 1) := by
    intro lam hl
    have hl0 : lam ≠ 0 := Finset.ne_of_mem_erase hl
    have h1 : -12 < kap k lam := hno lam hl0
    have h2 : |kap k lam| ≤ 2 * (w : ℤ) + 1 := two_poles k hW lam lam hl0 hl0 w hqw
    have h3 := (abs_le.mp h2).2
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ kap k lam + 11 by linarith) (show (0 : ℤ) ≤ 2 * (w : ℤ) + 1 - kap k lam by linarith)]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, moment1 hK hk, Finset.sum_const, nsmul_eq_mul, Lam_card, hn] at hsum
  have hm2 := moment2 hK hk
  rw [hn] at hm2
  have hq : (20 * (w : ℤ) + 21) < (Fintype.card K : ℤ) := by exact_mod_cast hbig
  have hw0 : (0 : ℤ) ≤ w := Nat.cast_nonneg w
  nlinarith [mul_pos (show (0 : ℤ) < (Fintype.card K : ℤ) by linarith) (show (0 : ℤ) < (Fintype.card K : ℤ) - 20 * w - 21 by linarith)]

end SP300
