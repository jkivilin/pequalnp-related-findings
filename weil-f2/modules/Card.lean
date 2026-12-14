import SP276.Glue

/-!
# The statement of hub task 6734ad13ad24
-/

namespace SP276

open Polynomial

/-- The mask of a list of bits, lowest first. -/
def cmL : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * cmL l

theorem cmL_lt : ∀ l : List Bool, cmL l < 2 ^ l.length
  | [] => by simp [cmL]
  | b :: l => by
      have := cmL_lt l
      rw [cmL, List.length_cons, pow_succ]
      cases b <;> simp <;> omega

theorem cmL_pos : ∀ l : List Bool, (∃ b ∈ l, b = true) → 0 < cmL l
  | [], h => by simp at h
  | b :: l, h => by
      rw [cmL]
      cases b with
      | true => simp
      | false =>
        obtain ⟨b', hb', hbt⟩ := h
        rcases List.mem_cons.mp hb' with rfl | hmem
        · simp at hbt
        · have := cmL_pos l ⟨b', hmem, hbt⟩
          simp; omega

theorem pc_cmL_cons (p : ℕ) (ps : List ℕ) (b : Bool) (bs : List Bool) :
    pc (p :: ps) (cmL (b :: bs)) = (if b then p else 0) ^^^ pc ps (cmL bs) := by
  rw [cmL, pc]
  cases b
  · have h1 : (0 + 2 * cmL bs) % 2 ≠ 1 := by omega
    have h2 : (0 + 2 * cmL bs) / 2 = cmL bs := by omega
    simp [h2]
  · have h1 : (1 + 2 * cmL bs) % 2 = 1 := by omega
    have h2 : (1 + 2 * cmL bs) / 2 = cmL bs := by omega
    simp [h1, h2]

theorem toPoly_pc_cons {F : Type*} [Field F] [CharP F 2] (p : ℕ) (ps : List ℕ) (b : Bool)
    (bs : List Bool) :
    toPoly F (pc (p :: ps) (cmL (b :: bs))) = (if b then toPoly F p else 0) + toPoly F (pc ps (cmL bs)) := by
  rw [pc_cmL_cons, toPoly_xor]
  cases b <;> simp [toPoly_zero]

theorem pc_nil (cm : ℕ) : pc [] cm = 0 := rfl

open scoped Classical in
/-- `count` for any finset with the right membership. -/
theorem count' {F : Type*} [Field F] [Fintype F] [CharP F 2] {K : Type*} [Field K] [Fintype K] [Algebra F K]
    {Q N : F[X]} (hQ : Q.Monic) (hN : N.natDegree < Q.natDegree) (T : Finset K)
    (hT : ∀ x, x ∈ T ↔ aeval x Q ≠ 0) (f : K → ℤ)
    (hf : ∀ x ∈ T, f x = sgn (Algebra.trace F K (aeval x N / aeval x Q))) :
    (∑ x ∈ T, f x) = sC Q N (Module.finrank F K) := by
  unfold sC
  rw [← count hQ hN]
  have hTeq : T = Finset.univ.filter (fun x : K => aeval x Q ≠ 0) := by
    ext x
    rw [hT x]
    simp
  exact Finset.sum_congr hTeq (fun x hx => hf x (by rw [hTeq]; exact hx))

theorem zmod2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

end SP276

open SP276 Polynomial in
theorem X : open Finset Classical in
∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (k : ℕ),
  Fintype.card K = 2^k →
  let q := Fintype.card K
  let tr := fun x : K => ∑ i ∈ range k, x^((2 : ℕ)^i)
  let s := fun x : K => x^2+x
  let P := fun x : K => (s x)^4+s x+1
  let g := fun (i : Fin 6) (x : K) => if i.val = 0 then 1/x else if i.val = 1 then 1/(x+1) else (s x)^(i.val-2) / P x
  let S := fun c : Fin 6 → ZMod 2 => ∑ x ∈ univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1 ∧ P x ≠ 0),
    (if tr (∑ i, if c i = 0 then 0 else g i x) = 0 then (1 : ℤ) else -1)
  ∀ c : Fin 6 → ZMod 2, c ≠ 0 → (S c)^2 ≤ 400 * (q : ℤ) := by
  intro K _ _ _ _ k hK q tr s P g S c hc
  letI algI : Algebra (ZMod 2) K := ZMod.algebra K 2
  have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hfin : Module.finrank (ZMod 2) K = k := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hK, hcard2] at h
    exact (Nat.pow_right_injective (le_refl 2) h).symm
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := Fintype.one_lt_card (α := K)
    rw [hK] at this
    simp at this
  -- the mask
  obtain ⟨bs, hbs⟩ : ∃ bs : List Bool, bs = [decide (c 0 ≠ 0), decide (c 1 ≠ 0), decide (c 2 ≠ 0),
      decide (c 3 ≠ 0), decide (c 4 ≠ 0), decide (c 5 ≠ 0)] := ⟨_, rfl⟩
  have hcm64 : cmL bs < 64 := by
    have := cmL_lt bs
    rw [hbs] at this ⊢
    simpa using this
  have hcm1 : 1 ≤ cmL bs := by
    apply cmL_pos
    have : ∃ i, c i ≠ 0 := by
      by_contra hno
      push_neg at hno
      exact hc (funext hno)
    obtain ⟨i, hi⟩ := this
    rw [hbs]
    fin_cases i
    · exact ⟨decide (c 0 ≠ 0), by simp, by simpa using hi⟩
    · exact ⟨decide (c 1 ≠ 0), by simp, by simpa using hi⟩
    · exact ⟨decide (c 2 ≠ 0), by simp, by simpa using hi⟩
    · exact ⟨decide (c 3 ≠ 0), by simp, by simpa using hi⟩
    · exact ⟨decide (c 4 ≠ 0), by simp, by simpa using hi⟩
    · exact ⟨decide (c 5 ≠ 0), by simp, by simpa using hi⟩
  -- the numerator
  have hNx : ∀ x : K, aeval x (toPoly (ZMod 2) (pc NB (cmL bs))) =
      (if c 0 = 0 then 0 else (x + 1) * ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) +
      ((if c 1 = 0 then 0 else x * ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) +
      ((if c 2 = 0 then 0 else x * (x + 1)) +
      ((if c 3 = 0 then 0 else x * (x + 1) * (x ^ 2 + x)) +
      ((if c 4 = 0 then 0 else x * (x + 1) * (x ^ 2 + x) ^ 2) +
      ((if c 5 = 0 then 0 else x * (x + 1) * (x ^ 2 + x) ^ 3)))))) := by
    intro x
    rw [hbs]
    simp only [NB, toPoly_pc_cons, pc_nil, toPoly_zero, add_zero, map_add]
    have hite : ∀ (b : Prop) [Decidable b] (n : ℕ) (t : K), aeval x (toPoly (ZMod 2) n) = t →
        aeval x (if decide (¬ b) = true then toPoly (ZMod 2) n else 0) = if b then 0 else t := by
      intro b _ n t ht
      by_cases hb : b <;> simp [hb, ht]
    rw [hite _ _ _ (aN0 x), hite _ _ _ (aN1 x), hite _ _ _ (aN2 x), hite _ _ _ (aN3 x), hite _ _ _ (aN4 x),
      hite _ _ _ (aN5 x)]
  have hQx : ∀ x : K, aeval x (Qm (ZMod 2)) = x * (x + 1) * ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1) :=
    fun x => aQ x
  have hNdeg : (toPoly (ZMod 2) (pc NB (cmL bs))).natDegree < (Qm (ZMod 2)).natDegree := by
    rw [Qm_natDegree]
    by_cases h0 : toPoly (ZMod 2) (pc NB (cmL bs)) = 0
    · rw [h0]; simp
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
        (degree_toPoly_lt (k := 10) (by simpa using pc_lt NB (cmL bs) NB_lt))
  -- the trace
  have htr : ∀ y : K, tr y = algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K y) := by
    intro y
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hfin, Nat.card_eq_fintype_card, hcard2]
  have hsgn : ∀ y : K, (if tr y = 0 then (1 : ℤ) else -1) = sgn (Algebra.trace (ZMod 2) K y) := by
    intro y
    rw [htr y]
    unfold sgn
    by_cases h0 : Algebra.trace (ZMod 2) K y = 0
    · simp [h0]
    · have : algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K y) ≠ 0 := by
        rw [Ne, map_eq_zero_iff _ (algebraMap (ZMod 2) K).injective]
        exact h0
      simp [h0, this]
  -- the sum of the card is the polynomial-side sum
  have hS : S c = sC (Qm (ZMod 2)) (toPoly (ZMod 2) (pc NB (cmL bs))) k := by
    rw [← hfin]
    refine count' (F := ZMod 2) (K := K) Qm_monic hNdeg _ ?_ _ ?_
    · intro x
      rw [Finset.mem_filter, hQx x]
      simp only [Finset.mem_univ, true_and]
      show x ≠ 0 ∧ x ≠ 1 ∧ (x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1 ≠ 0 ↔ _
      have h1 : x + 1 = 0 ↔ x = 1 := CharTwo.add_eq_zero
      constructor
      · rintro ⟨hx0, hx1, hP⟩
        exact mul_ne_zero (mul_ne_zero hx0 (fun h => hx1 (h1.mp h))) hP
      · intro h
        refine ⟨fun h0 => h (by rw [h0]; ring), fun hx1 => h ?_, fun hP => h ?_⟩
        · rw [h1.mpr hx1]; ring
        · rw [hP]; ring
    · intro x hx
      have hQne : x ≠ 0 ∧ x ≠ 1 ∧ (x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1 ≠ 0 := by
        rw [Finset.mem_filter] at hx
        exact hx.2
      have hx0 : x ≠ 0 := hQne.1
      have hx1 : x + 1 ≠ 0 := fun h => hQne.2.1 (CharTwo.add_eq_zero.mp h)
      have hP : (x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1 ≠ 0 := hQne.2.2
      show (if tr (∑ i, if c i = 0 then 0 else g i x) = 0 then (1 : ℤ) else -1) = _
      rw [hsgn]
      congr 2
      rw [hNx x, hQx x, Fin.sum_univ_six]
      simp only [g, s, P]
      have e0 : (if c 0 = 0 then (0 : K) else 1 / x) =
          (if c 0 = 0 then 0 else (x + 1) * ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) /
            (x * (x + 1) * ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) := by
        by_cases h : c 0 = 0
        · rw [if_pos h, if_pos h, zero_div]
        · rw [if_neg h, if_neg h, div_eq_div_iff hx0 (mul_ne_zero (mul_ne_zero hx0 hx1) hP)]
          ring
      have e1 : (if c 1 = 0 then (0 : K) else 1 / (x + 1)) =
          (if c 1 = 0 then 0 else x * ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) /
            (x * (x + 1) * ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) := by
        by_cases h : c 1 = 0
        · rw [if_pos h, if_pos h, zero_div]
        · rw [if_neg h, if_neg h, div_eq_div_iff hx1 (mul_ne_zero (mul_ne_zero hx0 hx1) hP)]
          ring
      have e2 : (if c 2 = 0 then (0 : K) else (x ^ 2 + x) ^ 0 / ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) =
          (if c 2 = 0 then 0 else x * (x + 1)) /
            (x * (x + 1) * ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) := by
        by_cases h : c 2 = 0
        · rw [if_pos h, if_pos h, zero_div]
        · rw [if_neg h, if_neg h, div_eq_div_iff hP (mul_ne_zero (mul_ne_zero hx0 hx1) hP)]
          ring
      have e3 : (if c 3 = 0 then (0 : K) else (x ^ 2 + x) ^ 1 / ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) =
          (if c 3 = 0 then 0 else x * (x + 1) * (x ^ 2 + x)) /
            (x * (x + 1) * ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) := by
        by_cases h : c 3 = 0
        · rw [if_pos h, if_pos h, zero_div]
        · rw [if_neg h, if_neg h, div_eq_div_iff hP (mul_ne_zero (mul_ne_zero hx0 hx1) hP)]
          ring
      have e4 : (if c 4 = 0 then (0 : K) else (x ^ 2 + x) ^ 2 / ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) =
          (if c 4 = 0 then 0 else x * (x + 1) * (x ^ 2 + x) ^ 2) /
            (x * (x + 1) * ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) := by
        by_cases h : c 4 = 0
        · rw [if_pos h, if_pos h, zero_div]
        · rw [if_neg h, if_neg h, div_eq_div_iff hP (mul_ne_zero (mul_ne_zero hx0 hx1) hP)]
          ring
      have e5 : (if c 5 = 0 then (0 : K) else (x ^ 2 + x) ^ 3 / ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) =
          (if c 5 = 0 then 0 else x * (x + 1) * (x ^ 2 + x) ^ 3) /
            (x * (x + 1) * ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)) := by
        by_cases h : c 5 = 0
        · rw [if_pos h, if_pos h, zero_div]
        · rw [if_neg h, if_neg h, div_eq_div_iff hP (mul_ne_zero (mul_ne_zero hx0 hx1) hP)]
          ring
      simp only [add_div]
      rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5]
      simp
      ring
  rw [hS]
  have hmain := main_bound (F := ZMod 2) zmod2_cases hcard2 (cmL bs) hcm1 hcm64 k
  rcases hmain with h | h
  · have hq : (q : ℤ) = 2 ^ k := by
      show ((Fintype.card K : ℕ) : ℤ) = 2 ^ k
      rw [hK]; push_cast; rfl
    rw [hq]
    exact h
  · exact absurd h hk0

#print axioms X
