import Mathlib

/-
  nexp-cards/rungs/43e51eb39810/sp288/Decoder.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_7b32fc16.
-/

/-!
# Card 43e51eb39810: the algebraic core of the constant-tolerance local decoder

`K` a field of characteristic 2, `y : (Fin n → Bool) → Bool`. `F y` is the multilinear extension as a function
on `K^n`, `G y s` its derivative in coordinate `s`. Statements: interpolation (`F_bool`), affineness in each
coordinate (`F_update`), axis lines are Hadamard words (`half_count`, `axis_diff`, `unique_slope`, `axis_same`), the
telescoping
identity (`telescope`, `decode_identity`), and the degree of `G` along a line (`G_line`).
-/

namespace SP288

open Finset

variable {K : Type*} [Field K] [CharP K 2] {n : ℕ}

/-- One factor of a basis monomial: `w` if the bit is set, `1 + w` otherwise. -/
def fac (a : Bool) (t : K) : K := if a then t else 1 + t

/-- The multilinear extension of `y`, as a function. -/
def F (y : (Fin n → Bool) → Bool) (w : Fin n → K) : K :=
  ∑ a : Fin n → Bool, (if y a then (1 : K) else 0) * ∏ i, fac (a i) (w i)

/-- The derivative of `F y` in coordinate `s`. -/
def G (y : (Fin n → Bool) → Bool) (s : Fin n) (w : Fin n → K) : K :=
  ∑ a : Fin n → Bool, (if y a then (1 : K) else 0) * ∏ i ∈ univ.erase s, fac (a i) (w i)

/-- A Boolean point of `K^n`. -/
def bpt (b : Fin n → Bool) : Fin n → K := fun i => if b i then 1 else 0

theorem fac_bpt (a b : Bool) : fac a (if b then (1 : K) else 0) = if a = b then 1 else 0 := by
  have h11 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  cases a <;> cases b <;> simp [fac, h11]

/-- **Interpolation.** -/
theorem F_bool (y : (Fin n → Bool) → Bool) (b : Fin n → Bool) :
    F y (bpt b : Fin n → K) = if y b then 1 else 0 := by
  unfold F bpt
  have hprod : ∀ a : Fin n → Bool, (∏ i, fac (a i) (if b i then (1 : K) else 0)) = if a = b then 1 else 0 := by
    intro a
    simp only [fac_bpt]
    rw [Finset.prod_boole]
    by_cases h : a = b
    · simp [h]
    · rw [if_neg h, if_neg]
      intro hall
      exact h (funext fun i => hall i (mem_univ i))
  simp only [hprod]
  simp

omit [CharP K 2] in
theorem fac_add (a : Bool) (t : K) : fac a t = fac a 0 + t := by
  cases a <;> simp [fac]

omit [CharP K 2] in
theorem prod_update (a : Fin n → Bool) (w : Fin n → K) (s : Fin n) (t : K) :
    ∏ i, fac (a i) (Function.update w s t i) = fac (a s) t * ∏ i ∈ univ.erase s, fac (a i) (w i) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ s), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

omit [CharP K 2] in
/-- **`F` is affine in each coordinate, with slope `G`.** -/
theorem F_update (y : (Fin n → Bool) → Bool) (w : Fin n → K) (s : Fin n) (t : K) :
    F y (Function.update w s t) = F y (Function.update w s 0) + t * G y s w := by
  unfold F G
  simp only [prod_update]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fac_add (a s) t]
  ring

omit [CharP K 2] in
/-- `G y s` does not depend on coordinate `s`. -/
theorem G_update (y : (Fin n → Bool) → Bool) (w : Fin n → K) (s : Fin n) (t : K) :
    G y s (Function.update w s t) = G y s w := by
  unfold G
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Changing coordinate `s` from `u` to `t` changes `F` by `(t + u) * G`. -/
theorem F_step (y : (Fin n → Bool) → Bool) (w : Fin n → K) (s : Fin n) (t u : K) :
    F y (Function.update w s t) = F y (Function.update w s u) + (t + u) * G y s w := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [F_update y w s t, F_update y w s u]
  linear_combination (-(u * G y s w)) * h2

section hadamard

variable [Fintype K] [DecidableEq K] (l : K →+ ZMod 2) (hl : l 1 = 1)
include hl

/-- **A nonzero linear functional of the form `t ↦ l (t β)` is balanced.** -/
theorem half_count (β : K) (hβ : β ≠ 0) :
    2 * (univ.filter fun t : K => l (t * β) = 1).card = Fintype.card K := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hshift : ∀ t : K, l ((t + β⁻¹) * β) = l (t * β) + 1 := by
    intro t
    rw [add_mul, inv_mul_cancel₀ hβ, map_add, hl]
  have hbij : (univ.filter fun t : K => l (t * β) = 0).card = (univ.filter fun t : K => l (t * β) = 1).card := by
    refine Finset.card_nbij' (fun t => t + β⁻¹) (fun t => t - β⁻¹) ?_ ?_ ?_ ?_
    · intro t ht
      have := (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨mem_univ _, by rw [hshift, this, zero_add]⟩
    · intro t ht
      have h1 := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      have h2 := hshift (t - β⁻¹)
      rw [sub_add_cancel, h1] at h2
      rcases hcases (l ((t - β⁻¹) * β)) with h | h
      · exact h
      · rw [h] at h2; exact absurd h2 (by decide)
    · intro t _; simp
    · intro t _; simp
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset K)) (fun t : K => l (t * β) = 1)
  have hneg : (univ.filter fun t : K => ¬ l (t * β) = 1) = univ.filter fun t : K => l (t * β) = 0 := by
    ext t
    simp only [Finset.mem_filter, mem_univ, true_and]
    rcases hcases (l (t * β)) with h | h <;> simp [h]
  rw [hneg, Finset.card_univ, hbij] at hsplit
  omega

/-- **Axis words with different slopes differ on exactly half of the points.** -/
theorem axis_diff (a a' : ZMod 2) (B B' : K) (hB : B ≠ B') :
    2 * (univ.filter fun t : K => a + l (t * B) ≠ a' + l (t * B')).card = Fintype.card K := by
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hβ : B + B' ≠ 0 := by
    intro h
    apply hB
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    linear_combination h - B' * h2
  have hsum : ∀ t : K, l (t * (B + B')) = l (t * B) + l (t * B') := by
    intro t; rw [mul_add, map_add]
  have hhalf := half_count l hl (B + B') hβ
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset K))
    (fun t : K => l (t * (B + B')) = 1)
  rw [Finset.card_univ] at hsplit
  have key : ∀ x x' : ZMod 2, (a + x ≠ a' + x') ↔ ((a + a' = 0 ∧ x + x' = 1) ∨ (a + a' = 1 ∧ ¬ x + x' = 1)) := by
    revert a a'; decide
  rcases hcases (a + a') with h0 | h1
  · have hset : (univ.filter fun t : K => a + l (t * B) ≠ a' + l (t * B')) =
        univ.filter fun t : K => l (t * (B + B')) = 1 := by
      ext t
      simp only [Finset.mem_filter, mem_univ, true_and]
      rw [key, hsum]
      simp [h0]
    rw [hset]; exact hhalf
  · have hset : (univ.filter fun t : K => a + l (t * B) ≠ a' + l (t * B')) =
        univ.filter fun t : K => ¬ l (t * (B + B')) = 1 := by
      ext t
      simp only [Finset.mem_filter, mem_univ, true_and]
      rw [key, hsum]
      simp [h1]
    rw [hset]; omega

/-- **Unique decoding of the slope.** If a received line `r` disagrees with the word of `(a, B)` and with the
word of `(a', B')` on fewer than a quarter of the points each, then `B = B'`. The constants `a`, `a'` absorb a
complement of the word. -/
theorem unique_slope (r : K → ZMod 2) (a a' : ZMod 2) (B B' : K)
    (h1 : 4 * (univ.filter fun t : K => r t ≠ a + l (t * B)).card < Fintype.card K)
    (h2 : 4 * (univ.filter fun t : K => r t ≠ a' + l (t * B')).card < Fintype.card K) : B = B' := by
  by_contra hB
  have hd := axis_diff l hl a a' B B' hB
  have hsub : (univ.filter fun t : K => a + l (t * B) ≠ a' + l (t * B')) ⊆
      (univ.filter fun t : K => r t ≠ a + l (t * B)) ∪ (univ.filter fun t : K => r t ≠ a' + l (t * B')) := by
    intro t ht
    have hne := (Finset.mem_filter.mp ht).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hno
    push_neg at hno
    exact hne ((hno.1 (mem_univ t)).symm.trans (hno.2 (mem_univ t)))
  have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  omega

omit [Fintype K] [DecidableEq K] [CharP K 2] hl in
/-- **Axis words with the same slope are equal or complementary.** -/
theorem axis_same (a a' : ZMod 2) (B : K) :
    (∀ t : K, a + l (t * B) = a' + l (t * B)) ∨ (∀ t : K, a + l (t * B) = a' + l (t * B) + 1) := by
  have key : ∀ a a' : ZMod 2, a = a' ∨ a = a' + 1 := by decide
  rcases key a a' with h | h
  · left; intro t; rw [h]
  · right; intro t; rw [h]; ring

end hadamard

/-- The hybrid point: the first `s` coordinates from `b`, the others from `p`. -/
def hyb (b : Fin n → Bool) (p : Fin n → K) (s : ℕ) : Fin n → K :=
  fun i => if i.val < s then bpt b i else p i

omit [CharP K 2] in
theorem hyb_zero (b : Fin n → Bool) (p : Fin n → K) : hyb b p 0 = p := by
  funext i; simp [hyb]

omit [CharP K 2] in
theorem hyb_top (b : Fin n → Bool) (p : Fin n → K) : hyb b p n = bpt b := by
  funext i; simp [hyb, i.isLt]

theorem hyb_step (y : (Fin n → Bool) → Bool) (b : Fin n → Bool) (p : Fin n → K) (s : Fin n) :
    F y (hyb b p (s.val + 1)) = F y (hyb b p s.val) + (bpt b s + p s) * G y s (hyb b p s.val) := by
  have e1 : hyb b p (s.val + 1) = Function.update (hyb b p s.val) s (bpt b s) := by
    funext i
    by_cases hi : i = s
    · subst hi; simp [hyb]
    · rw [Function.update_of_ne hi]
      have : i.val ≠ s.val := fun h => hi (Fin.ext h)
      unfold hyb
      by_cases h1 : i.val < s.val
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  have e2 : hyb b p s.val = Function.update (hyb b p s.val) s (p s) := by
    have hs : hyb b p s.val s = p s := by simp [hyb]
    rw [← hs, Function.update_eq_self]
  rw [e1]
  conv_rhs => rw [e2]
  rw [G_update]
  exact F_step y (hyb b p s.val) s (bpt b s) (p s)

/-- **The telescoping identity (Lemma 2), in `K`.** -/
theorem telescope (y : (Fin n → Bool) → Bool) (b : Fin n → Bool) (p : Fin n → K) :
    (if y b then (1 : K) else 0) = F y p + ∑ s : Fin n, (bpt b s + p s) * G y s (hyb b p s.val) := by
  have key : ∀ m : ℕ, m ≤ n → F y (hyb b p m) = F y p + ∑ s ∈ univ.filter (fun s : Fin n => s.val < m),
      (bpt b s + p s) * G y s (hyb b p s.val) := by
    intro m
    induction m with
    | zero => intro _; simp [hyb_zero]
    | succ m ih =>
      intro hm
      have hmn : m < n := hm
      have hset : univ.filter (fun s : Fin n => s.val < m + 1) =
          insert (⟨m, hmn⟩ : Fin n) (univ.filter (fun s : Fin n => s.val < m)) := by
        ext s
        simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          by_cases hs : s.val = m
          · left; exact Fin.ext hs
          · right; omega
        · rintro (h | h)
          · rw [h]; simp
          · omega
      have hnot : (⟨m, hmn⟩ : Fin n) ∉ univ.filter (fun s : Fin n => s.val < m) := by simp
      rw [hset, Finset.sum_insert hnot]
      have hstep := hyb_step y b p ⟨m, hmn⟩
      simp only at hstep
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/43e51eb39810/sp288/Decoder.lean · wm__gh_jkivilin_7b32fc16_1
      rw [hstep, ih (by omega)]
      ring
  have h := key n le_rfl
  rw [hyb_top, F_bool] at h
  have hall : univ.filter (fun s : Fin n => s.val < n) = univ := by
    ext s; simp [s.isLt]
  rw [hall] at h
  exact h

/-- **Lemma 2 in the form used by the decoder.** -/
theorem decode_identity (l : K →+ ZMod 2) (hl : l 1 = 1) (y : (Fin n → Bool) → Bool) (b : Fin n → Bool)
    (p : Fin n → K) :
    (if y b then (1 : ZMod 2) else 0) = l (F y p) + ∑ s : Fin n, l ((bpt b s + p s) * G y s (hyb b p s.val)) := by
  have h := congrArg l (telescope y b p)
  rw [map_add, map_sum] at h
  rw [← h]
  by_cases hy : y b
  · simp [hy, hl]
  · simp [hy]

omit [CharP K 2] in
/-- **Degree along a line.** If the direction `v` is supported on `T` and `s ∉ T`, then `t ↦ G y s (c + t v)` is a
polynomial function of degree at most `|T|`. -/
theorem G_line (y : (Fin n → Bool) → Bool) (s : Fin n) (c v : Fin n → K) (T : Finset (Fin n))
    (hv : ∀ i, i ∉ T → v i = 0) :
    ∃ P : Polynomial K, P.natDegree ≤ T.card ∧ ∀ t : K, P.eval t = G y s (fun i => c i + t * v i) := by
  classical
  refine ⟨∑ a : Fin n → Bool, Polynomial.C (if y a then (1 : K) else 0) *
    ∏ i ∈ univ.erase s, (Polynomial.C (fac (a i) (c i)) + Polynomial.C (v i) * Polynomial.X), ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun a _ => ?_)
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hfac : ∀ i ∈ univ.erase s,
        (Polynomial.C (fac (a i) (c i)) + Polynomial.C (v i) * Polynomial.X : Polynomial K).natDegree ≤
          if i ∈ T then 1 else 0 := by
      intro i _
      by_cases hi : i ∈ T
      · rw [if_pos hi]; compute_degree
      · rw [if_neg hi, hv i hi]
        simp
    refine le_trans (Finset.sum_le_sum hfac) ?_
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    exact Finset.card_le_card (fun i hi => (Finset.mem_filter.mp hi).2)
  · intro t
    unfold G
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    rw [fac_add (a i) (c i + t * v i), fac_add (a i) (c i)]
    ring

end SP288

-- End of nexp-cards/rungs/43e51eb39810/sp288/Decoder.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_7b32fc16
