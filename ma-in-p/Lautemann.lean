import Mathlib

/-
  ma-in-p/Lautemann.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_6a17cbd9.
-/

/-!
# covering by shifts, and the numbers

Mathlib only. `cover_all` and `no_cover` are Lautemann's two counting facts for an operation
that is injective in each argument; `ma_core` applies them to the product set `A^t` under
bitwise XOR.
-/

namespace SP87

open Finset

section cover

variable {G : Type} [Fintype G] [DecidableEq G] (op : G → G → G)

theorem card_shiftL (hL : ∀ r, Function.Injective (fun s => op r s)) (A : Finset G) (r : G) :
    (univ.filter (fun s => op r s ∈ A)).card = A.card := by
  have hs : Function.Surjective (fun s => op r s) := Finite.injective_iff_surjective.mp (hL r)
  refine Finset.card_bij (fun s _ => op r s) (fun s hs' => (Finset.mem_filter.mp hs').2)
    (fun s _ s' _ h => hL r h) (fun a ha => ?_)
  obtain ⟨s, rfl⟩ := hs a
  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

theorem card_shiftR (hR : ∀ s, Function.Injective (fun r => op r s)) (A : Finset G) (s : G) :
    (univ.filter (fun r => op r s ∈ A)).card = A.card := by
  have hs : Function.Surjective (fun r => op r s) := Finite.injective_iff_surjective.mp (hR s)
  refine Finset.card_bij (fun r _ => op r s) (fun r hr' => (Finset.mem_filter.mp hr').2)
    (fun r _ r' _ h => hR s h) (fun a ha => ?_)
  obtain ⟨r, rfl⟩ := hs a
  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

/-- Some shift covers at least the average. -/
theorem exists_good_shift [Nonempty G] (hL : ∀ r, Function.Injective (fun s => op r s))
    (U A : Finset G) :
    ∃ s, U.card * A.card ≤ Fintype.card G * (U.filter (fun r => op r s ∈ A)).card := by
  have hsum : ∑ s : G, (U.filter (fun r => op r s ∈ A)).card = U.card * A.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ r ∈ U, (∑ s : G, if op r s ∈ A then 1 else 0) = A.card := by
      intro r _
      rw [← Finset.card_filter]
      exact card_shiftL op hL A r
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  have hle : ∑ _s : G, U.card * A.card
      ≤ ∑ s : G, Fintype.card G * (U.filter (fun r => op r s ∈ A)).card := by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hsum, Finset.card_univ]
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  exact ⟨s, hs⟩

/-- Greedy choice of `k` shifts. -/
theorem cover_exists [Nonempty G] (hL : ∀ r, Function.Injective (fun s => op r s))
    (A : Finset G) : ∀ k : ℕ, ∃ sh : Fin k → G,
      (univ.filter (fun r => ∀ i, op r (sh i) ∉ A)).card * Fintype.card G ^ k
        ≤ Fintype.card G * (Fintype.card G - A.card) ^ k := by
  intro k
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨sh, hsh⟩ := ih
    obtain ⟨U, hU⟩ : ∃ U : Finset G, U = univ.filter (fun r => ∀ i, op r (sh i) ∉ A) := ⟨_, rfl⟩
    rw [← hU] at hsh
    obtain ⟨s, hs⟩ := exists_good_shift op hL U A
    refine ⟨Fin.cons s sh, ?_⟩
    have hset : univ.filter (fun r => ∀ i, op r ((Fin.cons s sh : Fin (k + 1) → G) i) ∉ A)
        = U.filter (fun r => ¬ op r s ∈ A) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hU, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [hset]
    have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun r => op r s ∈ A)
    have hA : A.card ≤ Fintype.card G := Finset.card_le_univ A
    generalize (U.filter (fun r => op r s ∈ A)).card = cov at hs hsplit
    generalize (U.filter (fun r => ¬ op r s ∈ A)).card = U' at hsplit ⊢
    generalize Fintype.card G = g at hs hsh hA ⊢
    generalize A.card = a at hs hsh hA ⊢
    generalize U.card = u at hs hsh hsplit
    have h1 : U' * g + cov * g = u * g := by rw [← Nat.add_mul, Nat.add_comm, hsplit]
    have h3 : u * (g - a) + u * a = u * g := by rw [← Nat.mul_add, Nat.sub_add_cancel hA]
    have h2 : u * a ≤ cov * g := by rw [Nat.mul_comm cov g]; exact hs
    have h4 : U' * g ≤ u * (g - a) := by omega
    calc U' * g ^ (k + 1) = (U' * g) * g ^ k := by rw [pow_succ]; ring
      _ ≤ (u * (g - a)) * g ^ k := Nat.mul_le_mul_right _ h4
      _ = (u * g ^ k) * (g - a) := by ring
      _ ≤ (g * (g - a) ^ k) * (g - a) := Nat.mul_le_mul_right _ hsh
      _ = g * (g - a) ^ (k + 1) := by rw [pow_succ]; ring

/-- Enough shifts cover everything. -/
theorem cover_all [Nonempty G] (hL : ∀ r, Function.Injective (fun s => op r s))
    (A : Finset G) (m : ℕ)
    (h : Fintype.card G * (Fintype.card G - A.card) ^ m < Fintype.card G ^ m) :
    ∃ sh : Fin m → G, ∀ r, ∃ i, op r (sh i) ∈ A := by
  obtain ⟨sh, hsh⟩ := cover_exists op hL A m
  refine ⟨sh, fun r => ?_⟩
  by_contra hr
  have hr' : ∀ i, op r (sh i) ∉ A := fun i hi => hr ⟨i, hi⟩
  have hmem : r ∈ univ.filter (fun r => ∀ i, op r (sh i) ∉ A) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
  have hpos : 1 ≤ (univ.filter (fun r => ∀ i, op r (sh i) ∉ A)).card :=
    Finset.card_pos.mpr ⟨r, hmem⟩
  have := Nat.mul_le_mul_right (Fintype.card G ^ m) hpos
  omega

/-- Too few shifts leave something uncovered. -/
theorem no_cover (hR : ∀ s, Function.Injective (fun r => op r s)) (A : Finset G) (m : ℕ)
    (sh : Fin m → G) (h : m * A.card < Fintype.card G) : ∃ r, ∀ i, op r (sh i) ∉ A := by
  by_contra hc
  have hall : ∀ r, ∃ i, op r (sh i) ∈ A := by
    intro r
    by_contra hr
    exact hc ⟨r, fun i hi => hr ⟨i, hi⟩⟩
  have hsub : (univ : Finset G) ⊆ univ.biUnion (fun i : Fin m => univ.filter (fun r => op r (sh i) ∈ A)) := by
    intro r _
    obtain ⟨i, hi⟩ := hall r
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := (univ : Finset (Fin m)))
    (t := fun i => univ.filter (fun r => op r (sh i) ∈ A))
  have h3 : ∑ i : Fin m, (univ.filter (fun r => op r (sh i) ∈ A)).card = m * A.card := by
    rw [Finset.sum_congr rfl (fun i _ => card_shiftR op hR A (sh i)), Finset.sum_const,
      smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_univ] at h1
  omega

end cover

/-! ## The numbers -/

theorem bern (a b : ℕ) : ∀ k : ℕ, a ^ (k + 1) + (k + 1) * a ^ k * b ≤ (a + b) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := bern a b k
    calc a ^ (k + 2) + (k + 2) * a ^ (k + 1) * b
        ≤ (a ^ (k + 1) + (k + 1) * a ^ k * b) * (a + b) := by
          have e : (a ^ (k + 1) + (k + 1) * a ^ k * b) * (a + b)
              = a ^ (k + 2) + (k + 2) * a ^ (k + 1) * b + (k + 1) * a ^ k * b * b := by ring
          rw [e]
          exact Nat.le_add_right _ _
      _ ≤ (a + b) ^ (k + 1) * (a + b) := Nat.mul_le_mul_right _ ih
      _ = (a + b) ^ (k + 2) := by ring

theorem half_pow (x y : ℕ) (hy : 1 ≤ y) (hyx : y ≤ x) (h : x - y ≤ y * y) :
    2 * (x - y) ^ y ≤ x ^ y := by
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
  have hb := bern (x - (k + 1)) (k + 1) k
  rw [Nat.sub_add_cancel hyx] at hb
  have h2 : (x - (k + 1)) ^ (k + 1) ≤ (k + 1) * (x - (k + 1)) ^ k * (k + 1) := by
    rw [pow_succ]
    calc (x - (k + 1)) ^ k * (x - (k + 1)) ≤ (x - (k + 1)) ^ k * ((k + 1) * (k + 1)) :=
          Nat.mul_le_mul_left _ h
      _ = (k + 1) * (x - (k + 1)) ^ k * (k + 1) := by ring
  omega

/-- The completeness numbers: `m = 2^t (t n + 1)` shifts suffice. -/
theorem comp_num (t n a : ℕ) (ha : 2 * 2 ^ n ≤ 3 * a) :
    (2 ^ n) ^ t * ((2 ^ n) ^ t - a ^ t) ^ (2 ^ t * (t * n + 1))
      < ((2 ^ n) ^ t) ^ (2 ^ t * (t * n + 1)) := by
  obtain ⟨T, hT⟩ : ∃ T, T = (2 ^ n) ^ t := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ t * (t * n + 1) := ⟨_, rfl⟩
  rw [← hT, ← hm]
  have h1 : 2 ^ t * T ≤ 3 ^ t * a ^ t := by
    rw [hT, ← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left ha t
  have hYX : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t
  have h2 : 3 ^ t * (T - a ^ t) ≤ (3 ^ t - 2 ^ t) * T := by
    rw [Nat.mul_sub, Nat.sub_mul]
    exact Nat.sub_le_sub_left h1 _
  have h3 : 2 * (3 ^ t - 2 ^ t) ^ (2 ^ t) ≤ (3 ^ t) ^ (2 ^ t) := by
    apply half_pow _ _ (Nat.one_le_two_pow) hYX
    have : 3 ^ t ≤ 2 ^ t * 2 ^ t := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by norm_num) t
    exact (Nat.sub_le _ _).trans this
  have h4 : 2 ^ (t * n + 1) * (3 ^ t - 2 ^ t) ^ m ≤ (3 ^ t) ^ m := by
    rw [hm, pow_mul, pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left h3 _
  have hTn : T = 2 ^ (t * n) := by rw [hT, ← pow_mul, Nat.mul_comm]
  have h5 : (3 ^ t) ^ m * (T * (T - a ^ t) ^ m) ≤ T * (3 ^ t - 2 ^ t) ^ m * T ^ m := by
    calc (3 ^ t) ^ m * (T * (T - a ^ t) ^ m) = T * (3 ^ t * (T - a ^ t)) ^ m := by
          rw [Nat.mul_pow]; ring
      _ ≤ T * ((3 ^ t - 2 ^ t) * T) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 m)
      _ = T * (3 ^ t - 2 ^ t) ^ m * T ^ m := by rw [Nat.mul_pow]; ring
  have h6 : 2 * (T * (3 ^ t - 2 ^ t) ^ m * T ^ m) ≤ (3 ^ t) ^ m * T ^ m := by
    calc 2 * (T * (3 ^ t - 2 ^ t) ^ m * T ^ m)
        = (2 ^ (t * n + 1) * (3 ^ t - 2 ^ t) ^ m) * T ^ m := by rw [hTn, pow_succ]; ring
      _ ≤ (3 ^ t) ^ m * T ^ m := Nat.mul_le_mul_right _ h4
  have hpos : 0 < (3 ^ t) ^ m * T ^ m := by
    rw [hT]
    positivity
  have h7 : (3 ^ t) ^ m * (T * (T - a ^ t) ^ m) < (3 ^ t) ^ m * T ^ m := by omega
  exact Nat.lt_of_mul_lt_mul_left h7

/-- The soundness numbers. -/
theorem sound_num (t n a m : ℕ) (ha : 3 * a ≤ 2 ^ n) (hm : m < 3 ^ t) :
    m * a ^ t < (2 ^ n) ^ t := by
  have h1 : 3 ^ t * a ^ t ≤ (2 ^ n) ^ t := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left ha t
  have hpos : 0 < (2 ^ n) ^ t := by positivity
  have h2 : 3 ^ t * (m * a ^ t) < 3 ^ t * (2 ^ n) ^ t := by
    calc 3 ^ t * (m * a ^ t) = m * (3 ^ t * a ^ t) := by ring
      _ ≤ m * (2 ^ n) ^ t := Nat.mul_le_mul_left _ h1
      _ < 3 ^ t * (2 ^ n) ^ t := Nat.mul_lt_mul_of_pos_right hm hpos
  exact Nat.lt_of_mul_lt_mul_left h2

/-- The choice of the number of repetitions. -/
theorem param_num (n lam : ℕ) (h1 : n + 2 ≤ 2 ^ lam) (h2 : lam ≤ n + 2) :
    2 ^ (4 * lam + 6) * ((4 * lam + 6) * n + 1) < 3 ^ (4 * lam + 6) := by
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * lam + 3 := ⟨_, rfl⟩
  have et : 4 * lam + 6 = 2 * j := by omega
  have e2 : 2 ^ j = 8 * (2 ^ lam * 2 ^ lam) := by
    rw [hj, show 2 * lam + 3 = lam + lam + 3 by ring, pow_add, pow_add]
    ring
  have hsq : (n + 2) * (n + 2) ≤ 2 ^ lam * 2 ^ lam := Nat.mul_le_mul h1 h1
  have hb : (4 * lam + 6) * n + 1 < 8 * ((n + 2) * (n + 2)) := by
    have : (4 * lam + 6) * n ≤ (4 * (n + 2) + 6) * n := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h3 : (4 * lam + 6) * n + 1 < 2 ^ j := by omega
  have h4 : (4 : ℕ) ^ j * 2 ^ j ≤ 9 ^ j := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) j
  rw [et, pow_mul, pow_mul]
  calc (2 ^ 2) ^ j * (2 * j * n + 1) < (2 ^ 2) ^ j * 2 ^ j := by
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        rw [← et]
        exact h3
    _ ≤ (3 ^ 2) ^ j := h4

/-! ## The product set under XOR -/

section core

variable (n t : ℕ)

/-- Bitwise XOR of `t` blocks of `n` bits. -/
def xop (r s : Fin t → Fin n → Bool) : Fin t → Fin n → Bool := fun j k => xor (r j k) (s j k)

theorem xop_injL (r : Fin t → Fin n → Bool) : Function.Injective (fun s => xop n t r s) := by
  intro s s' h
  funext j k
  have := congrFun (congrFun h j) k
  simp only [xop] at this
  cases hr : r j k <;> rw [hr] at this <;> simpa using this

theorem xop_injR (s : Fin t → Fin n → Bool) : Function.Injective (fun r => xop n t r s) := by
-- github.com/jkivilin/pequalnp-related-findings · ma-in-p/Lautemann.lean · wm__gh_jkivilin_6a17cbd9_1
  intro r r' h
  funext j k
  have := congrFun (congrFun h j) k
  simp only [xop] at this
  cases hs : s j k <;> rw [hs] at this <;> simpa using this

private theorem wm__gh_jkivilin_6a17cbd9_1 : True := trivial

theorem card_G : Fintype.card (Fin t → Fin n → Bool) = (2 ^ n) ^ t := by
  simp [Fintype.card_pi]

/-- Lautemann's two facts for the product set `A^t`. -/
theorem ma_core (A : Finset (Fin n → Bool)) :
    (2 * 2 ^ n ≤ 3 * A.card →
      ∃ sh : Fin (2 ^ t * (t * n + 1)) → Fin t → Fin n → Bool,
        ∀ r : Fin t → Fin n → Bool, ∃ i, ∀ j, (fun k => xor (r j k) (sh i j k)) ∈ A) ∧
    (3 * A.card ≤ 2 ^ n → ∀ m : ℕ, m < 3 ^ t → ∀ sh : Fin m → Fin t → Fin n → Bool,
        ∃ r : Fin t → Fin n → Bool, ∀ i, ∃ j, (fun k => xor (r j k) (sh i j k)) ∉ A) := by
  have hcardA : (Fintype.piFinset (fun _ : Fin t => A)).card = A.card ^ t := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ r s : Fin t → Fin n → Bool, xop n t r s ∈ Fintype.piFinset (fun _ : Fin t => A)
      ↔ ∀ j, (fun k => xor (r j k) (s j k)) ∈ A := fun r s => Fintype.mem_piFinset
  constructor
  · intro ha
    have h := comp_num t n A.card ha
    rw [← card_G n t, ← hcardA] at h
    obtain ⟨sh, hsh⟩ := cover_all (xop n t) (xop_injL n t) _ _ h
    exact ⟨sh, fun r => (hsh r).imp (fun i hi => (hmem r (sh i)).mp hi)⟩
  · intro ha m hm sh
    have h := sound_num t n A.card m ha hm
    rw [← card_G n t, ← hcardA] at h
    obtain ⟨r, hr⟩ := no_cover (xop n t) (xop_injR n t) _ m sh h
    refine ⟨r, fun i => ?_⟩
    have := hr i
    rw [hmem] at this
    exact not_forall.mp this

end core

end SP87

#print axioms SP87.ma_core
#print axioms SP87.param_num

-- End of ma-in-p/Lautemann.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_6a17cbd9
