import SP300.Base

/-!
# Card 6be784f8be1c: the vote test with a free ratio, part 1 (definitions, votes, fibres, lines)

`K` has `2^k` elements, `h = 1`, `d = lam`. `test k lam x v` holds when `x ∉ {0, 1}` and at least three of the four
trace votes vanish. This part proves the two invariances, the bound on each fibre, and the lower bound on each line.
-/

namespace SP300

open SP282

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- One vote. -/
def vote (k : ℕ) (s v : K) : ℕ := if trK k (v / s) = 0 then 1 else 0

/-- The test, with `h = 1` and `d = lam`. -/
def test (k : ℕ) (lam x v : K) : Prop :=
  x ≠ 0 ∧ x ≠ 1 ∧ 3 ≤ vote k x v + vote k x (v + lam) + vote k (x + 1) v + vote k (x + 1) (v + lam)

omit [Fintype K] [DecidableEq K] in
theorem add11 (x : K) : x + 1 + 1 = x := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit [Fintype K] [DecidableEq K] in
theorem ne1_iff (x : K) : x + 1 ≠ 0 ↔ x ≠ 1 := by
  constructor
  · intro h hx; apply h; rw [hx]; exact CharTwo.add_self_eq_zero 1
  · intro h hx; apply h
    have := congrArg (· + 1) hx
    simp only [add11, zero_add] at this
    exact this

omit [Fintype K] [DecidableEq K] in
theorem ne0_iff (x : K) : x + 1 ≠ 1 ↔ x ≠ 0 := by
  constructor
  · intro h hx; apply h; rw [hx, zero_add]
  · intro h hx; apply h
    have := congrArg (· + 1) hx
    simp only [add11] at this
    rw [this]; exact CharTwo.add_self_eq_zero 1

omit [Fintype K] in
theorem test_shift_x (k : ℕ) (lam x v : K) : test k lam (x + 1) v ↔ test k lam x v := by
  unfold test
  rw [add11]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨(ne0_iff x).mp b, (ne1_iff x).mp a, by omega⟩
  · rintro ⟨a, b, c⟩; exact ⟨(ne1_iff x).mpr b, (ne0_iff x).mpr a, by omega⟩

omit [Fintype K] in
theorem test_shift_v (k : ℕ) (lam x v : K) : test k lam x (v + lam) ↔ test k lam x v := by
  have e : v + lam + lam = v := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  unfold test
  rw [e]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, by omega⟩

/-- The vote condition in terms of the two bits of `x` and the two bits of `v`. -/
theorem votes_iff {k : ℕ} (hK : Fintype.card K = 2 ^ k) (lam x v : K) :
    3 ≤ vote k x v + vote k x (v + lam) + vote k (x + 1) v + vote k (x + 1) (v + lam) ↔
      (trK k (lam / x) = 0 ∧ trK k (lam / (x + 1)) = 0 ∧ trK k (v / x) = 0 ∧ trK k (v / (x + 1)) = 0) ∨
      (trK k (lam / x) = 0 ∧ trK k (lam / (x + 1)) = 1 ∧ trK k (v / x) = 0) ∨
      (trK k (lam / x) = 1 ∧ trK k (lam / (x + 1)) = 0 ∧ trK k (v / (x + 1)) = 0) := by
  have h11 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  unfold vote
  rw [add_div, add_div, trK_add, trK_add]
  rcases trK_01 hK (lam / x) with a | a <;> rcases trK_01 hK (lam / (x + 1)) with b | b <;>
    rcases trK_01 hK (v / x) with c | c <;> rcases trK_01 hK (v / (x + 1)) with d | d <;>
    simp [a, b, c, d, h11, h10]

/-- The three classes of points that carry accepted pairs. -/
def D00 (k : ℕ) (lam : K) : Finset K :=
  (Dpts K).filter fun x => trK k (lam / x) = 0 ∧ trK k (lam / (x + 1)) = 0
def D01 (k : ℕ) (lam : K) : Finset K :=
  (Dpts K).filter fun x => trK k (lam / x) = 0 ∧ trK k (lam / (x + 1)) = 1
def D10 (k : ℕ) (lam : K) : Finset K :=
  (Dpts K).filter fun x => trK k (lam / x) = 1 ∧ trK k (lam / (x + 1)) = 0

omit [CharP K 2] in
theorem mem_Dpts (x : K) : x ∈ Dpts K ↔ x ≠ 0 ∧ x ≠ 1 := by
  simp [Dpts]

/-- **Fibres.** For every `x`, four times the number of accepted `v` is at most `q` times the weight of `x`. -/
theorem fibre_le {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (lam x : K) (Fx : Finset K)
    (hF : ∀ v, v ∈ Fx → test k lam x v) :
    4 * Fx.card ≤ Fintype.card K * ((if x ∈ D00 k lam then 1 else 0) + 2 * (if x ∈ D01 k lam then 1 else 0) +
      2 * (if x ∈ D10 k lam then 1 else 0)) := by
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  by_cases hx : x ≠ 0 ∧ x ≠ 1
  · obtain ⟨hx0, hx1⟩ := hx
    have hx1' : x + 1 ≠ 0 := (ne1_iff x).mpr hx1
    have hD : x ∈ Dpts K := (mem_Dpts x).mpr ⟨hx0, hx1⟩
    have hl1 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have hl2 : (x + 1)⁻¹ ≠ 0 := inv_ne_zero hx1'
    have hl12 : x⁻¹ ≠ (x + 1)⁻¹ := by
      intro h
      have h' := inv_injective h
      have : (1 : K) = 0 := by
        have := congrArg (fun t => t + x) h'
        simp only [CharTwo.add_self_eq_zero] at this
        have e : x + 1 + x = 1 := by rw [add_comm x 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [e] at this; exact this.symm
      exact h10 this
    have e1 : ∀ v : K, v / x = x⁻¹ * v := fun v => by rw [div_eq_inv_mul]
    have e2 : ∀ v : K, v / (x + 1) = (x + 1)⁻¹ * v := fun v => by rw [div_eq_inv_mul]
    have hq := quarter_count hK hk x⁻¹ (x + 1)⁻¹ hl1 hl2 hl12
    have hh1 := half_count hK hk x⁻¹ hl1
    have hh2 := half_count hK hk (x + 1)⁻¹ hl2
    rcases trK_01 hK (lam / x) with a | a <;> rcases trK_01 hK (lam / (x + 1)) with b | b
    · -- (0,0)
      have hsub : Fx ⊆ Finset.univ.filter fun v => trK k (x⁻¹ * v) = 0 ∧ trK k ((x + 1)⁻¹ * v) = 0 := by
        intro v hv
        have ht := (hF v hv).2.2
        rw [votes_iff hK] at ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← e1, ← e2]
        rcases ht with ⟨_, _, c, d⟩ | ⟨_, b', _⟩ | ⟨a', _, _⟩
        · exact ⟨c, d⟩
        · exact absurd (b.symm.trans b') (Ne.symm h10)
        · exact absurd (a.symm.trans a') (Ne.symm h10)
      have hc := Finset.card_le_card hsub
      have m00 : x ∈ D00 k lam := Finset.mem_filter.mpr ⟨hD, a, b⟩
      have m01 : x ∉ D01 k lam := fun h => h10 ((Finset.mem_filter.mp h).2.2.symm.trans b)
      have m10 : x ∉ D10 k lam := fun h => h10 ((Finset.mem_filter.mp h).2.1.symm.trans a)
      rw [if_pos m00, if_neg m01, if_neg m10]
      omega
    · -- (0,1)
      have hsub : Fx ⊆ Finset.univ.filter fun v => trK k (x⁻¹ * v) = 0 := by
        intro v hv
        have ht := (hF v hv).2.2
        rw [votes_iff hK] at ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← e1]
        rcases ht with ⟨_, _, c, _⟩ | ⟨_, _, c⟩ | ⟨a', _, _⟩
        · exact c
        · exact c
        · exact absurd (a.symm.trans a') (Ne.symm h10)
      have hc := Finset.card_le_card hsub
      have m00 : x ∉ D00 k lam := fun h => h10 (b.symm.trans (Finset.mem_filter.mp h).2.2)
      have m01 : x ∈ D01 k lam := Finset.mem_filter.mpr ⟨hD, a, b⟩
      have m10 : x ∉ D10 k lam := fun h => h10 ((Finset.mem_filter.mp h).2.1.symm.trans a)
      rw [if_neg m00, if_pos m01, if_neg m10]
      omega
    · -- (1,0)
      have hsub : Fx ⊆ Finset.univ.filter fun v => trK k ((x + 1)⁻¹ * v) = 0 := by
        intro v hv
        have ht := (hF v hv).2.2
        rw [votes_iff hK] at ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← e2]
        rcases ht with ⟨_, _, _, d⟩ | ⟨a', _, _⟩ | ⟨_, _, d⟩
        · exact d
        · exact absurd (a'.symm.trans a) (Ne.symm h10)
        · exact d
      have hc := Finset.card_le_card hsub
      have m00 : x ∉ D00 k lam := fun h => h10 (a.symm.trans (Finset.mem_filter.mp h).2.1)
      have m01 : x ∉ D01 k lam := fun h => h10 (a.symm.trans (Finset.mem_filter.mp h).2.1)
      have m10 : x ∈ D10 k lam := Finset.mem_filter.mpr ⟨hD, a, b⟩
      rw [if_neg m00, if_neg m01, if_pos m10]
      omega
    · -- (1,1)
      have hemp : Fx = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
        have ht := (hF v hv).2.2
        rw [votes_iff hK] at ht
        rcases ht with ⟨a', _, _, _⟩ | ⟨a', _, _⟩ | ⟨_, b', _⟩
        · exact h10 (a.symm.trans a')
        · exact h10 (a.symm.trans a')
        · exact h10 (b.symm.trans b')
      rw [hemp]; simp
  · have hemp : Fx = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      exact hx ⟨(hF v hv).1, (hF v hv).2.1⟩
    rw [hemp]; simp

/-- **Density.** -/
theorem dens_le {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (lam : K) (S : Finset (K × K))
    (hS : ∀ z, z ∈ S → test k lam z.1 z.2) :
    4 * S.card ≤ Fintype.card K * ((D00 k lam).card + 2 * (D01 k lam).card + 2 * (D10 k lam).card) := by
  have hcard : S.card = ∑ x : K, (Finset.univ.filter fun v : K => (x, v) ∈ S).card := by
    have h1 : S.card = ∑ z : K × K, (if z ∈ S then 1 else 0) := by simp
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have hI : ∀ D : Finset K, ∑ x : K, (if x ∈ D then 1 else 0) = D.card := fun D => by simp
  rw [hcard, Finset.mul_sum]
  calc ∑ x : K, 4 * (Finset.univ.filter fun v : K => (x, v) ∈ S).card
      ≤ ∑ x : K, Fintype.card K * ((if x ∈ D00 k lam then 1 else 0) + 2 * (if x ∈ D01 k lam then 1 else 0) +
          2 * (if x ∈ D10 k lam then 1 else 0)) :=
        Finset.sum_le_sum fun x _ => fibre_le hK hk lam x _ (fun v hv => hS (x, v) (Finset.mem_filter.mp hv).2)
    _ = Fintype.card K * ((D00 k lam).card + 2 * (D01 k lam).card + 2 * (D10 k lam).card) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hI, hI, hI]

/-- **Lines.** On the line `v = c x` with `tr c = 0`, at least `|D01| + q/4 - 2` points are accepted. -/
theorem line_ge {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (lam : K) (hlam : lam ≠ 0) (c : K)
    (htc : trK k c = 0) (L : Finset K) (hL : ∀ x, test k lam x (c * x) → x ∈ L) :
    Fintype.card K + 4 * (D01 k lam).card ≤ 4 * L.card + 8 := by
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  -- the solutions of the two linear conditions
  have hG : Fintype.card K ≤
      4 * (Finset.univ.filter fun u : K => trK k (lam * u) = 0 ∧ trK k (c * u) = 0).card := by
    have hh := half_count hK hk lam hlam
    by_cases hc0 : c = 0
    · have : (Finset.univ.filter fun u : K => trK k (lam * u) = 0 ∧ trK k (c * u) = 0) =
          Finset.univ.filter fun u : K => trK k (lam * u) = 0 := by
        ext u; simp [hc0, trK_zero]
      rw [this]; omega
    · by_cases hcl : c = lam
      · have : (Finset.univ.filter fun u : K => trK k (lam * u) = 0 ∧ trK k (c * u) = 0) =
            Finset.univ.filter fun u : K => trK k (lam * u) = 0 := by
          ext u; simp [hcl]
        rw [this]; omega
      · have := quarter_count hK hk lam c hlam hc0 (Ne.symm hcl)
        omega
  -- the second family of accepted points
  have hB : (Finset.univ.filter fun u : K => trK k (lam * u) = 0 ∧ trK k (c * u) = 0).card ≤
      ((Dpts K).filter fun x => trK k (lam / (x + 1)) = 0 ∧ trK k (c / (x + 1)) = 0).card + 2 := by
    have hsub : (Finset.univ.filter fun u : K => trK k (lam * u) = 0 ∧ trK k (c * u) = 0) \ {0, 1} ⊆
        ((Dpts K).filter fun x => trK k (lam / (x + 1)) = 0 ∧ trK k (c / (x + 1)) = 0).image
          (fun x => (x + 1)⁻¹) := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨-, hu3, hu4⟩ := Finset.mem_filter.mp hu1
      have hu0 : u ≠ 0 := fun h => hu2 (by simp [h])
      have hu1' : u ≠ 1 := fun h => hu2 (by simp [h])
      refine Finset.mem_image.mpr ⟨u⁻¹ + 1, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨(mem_Dpts _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [ne1_iff]
          intro h; exact hu1' (inv_eq_one.mp h)
        · rw [ne0_iff]
          exact inv_ne_zero hu0
        · rw [add11, div_eq_mul_inv, inv_inv]; exact hu3
        · rw [add11, div_eq_mul_inv, inv_inv]; exact hu4
      · rw [add11, inv_inv]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := (Dpts K).filter fun x => trK k (lam / (x + 1)) = 0 ∧
      trK k (c / (x + 1)) = 0) (f := fun x => (x + 1)⁻¹)
    have h3 := Finset.le_card_sdiff ({0, 1} : Finset K)
      (Finset.univ.filter fun u : K => trK k (lam * u) = 0 ∧ trK k (c * u) = 0)
    have h4 : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
    omega
  -- both families lie in L and are disjoint
  have hA : D01 k lam ⊆ L := by
    intro x hx
    obtain ⟨hD, a, b⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx0, hx1⟩ := (mem_Dpts x).mp hD
    refine hL x ⟨hx0, hx1, ?_⟩
    rw [votes_iff hK]
    right; left
    refine ⟨a, b, ?_⟩
    rw [mul_div_cancel_right₀ _ hx0]; exact htc
  have hBL : ((Dpts K).filter fun x => trK k (lam / (x + 1)) = 0 ∧ trK k (c / (x + 1)) = 0) ⊆ L := by
    intro x hx
    obtain ⟨hD, b, d⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx0, hx1⟩ := (mem_Dpts x).mp hD
    have hx1' : x + 1 ≠ 0 := (ne1_iff x).mpr hx1
    refine hL x ⟨hx0, hx1, ?_⟩
    rw [votes_iff hK]
    have hα : trK k (c * x / x) = 0 := by rw [mul_div_cancel_right₀ _ hx0]; exact htc
    have hβ : trK k (c * x / (x + 1)) = 0 := by
      have e : c * x / (x + 1) = c + c / (x + 1) := by
        have : c * x = c * (x + 1) + c := by
          rw [mul_add, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [this, add_div, mul_div_cancel_right₀ _ hx1']
      rw [e, trK_add, htc, d, add_zero]
    rcases trK_01 hK (lam / x) with a | a
    · left; exact ⟨a, b, hα, hβ⟩
    · right; right; exact ⟨a, b, hβ⟩
  have hdisj : Disjoint (D01 k lam)
      ((Dpts K).filter fun x => trK k (lam / (x + 1)) = 0 ∧ trK k (c / (x + 1)) = 0) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact h10 ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hU := Finset.card_le_card (Finset.union_subset hA hBL)
  rw [Finset.card_union_of_disjoint hdisj] at hU
  omega

end SP300
