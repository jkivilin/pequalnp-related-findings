import Mathlib

/-
  caxm-chlltv/CaxmDensity.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_823ea8df.
-/

namespace SP264

/-- Majority of `l` bits: more than half are `true`. -/
def maj {l : ℕ} (b : Fin l → Bool) : Bool :=
  decide (l < 2 * (Finset.univ.filter fun j => b j = true).card)

/-- The XOR of the majorities of `k` blocks, as "the number of blocks with majority `true` is odd in `ZMod 2`". -/
def blk {k l : ℕ} (y : Fin k → Fin l → Bool) : Bool :=
  decide ((∑ j, if maj (y j) = true then (1 : ZMod 2) else 0) = 1)

theorem maj_not {l : ℕ} (hl : Odd l) (b : Fin l → Bool) : maj (fun j => !b j) = !maj b := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin l)))
    (fun j => b j = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
  have h2 : (Finset.univ.filter fun j : Fin l => (!b j) = true)
      = Finset.univ.filter fun j : Fin l => b j = false := by
    apply Finset.filter_congr; intro j _; simp
  obtain ⟨r, hr⟩ := hl
  unfold maj
  rw [h2]
  by_cases hc : l < 2 * (Finset.univ.filter fun j : Fin l => b j = true).card
  · simp only [hc, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
  · simp only [hc, decide_false, Bool.not_false, decide_eq_true_eq]; omega

/-- Negate every bit of block `i`. -/
def flipB {k l : ℕ} (i : Fin k) (y : Fin k → Fin l → Bool) : Fin k → Fin l → Bool :=
  Function.update y i (fun j => !y i j)

theorem flipB_flipB {k l : ℕ} (i : Fin k) (y : Fin k → Fin l → Bool) : flipB i (flipB i y) = y := by
  funext a j
  by_cases ha : a = i
  · subst ha; simp [flipB]
  · simp [flipB, ha]

theorem blk_flipB {k l : ℕ} (hl : Odd l) (i : Fin k) (y : Fin k → Fin l → Bool) :
    blk (flipB i y) = !blk y := by
  have e1 := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
    (fun j => if maj (y j) = true then (1 : ZMod 2) else 0) (Finset.mem_univ i)
  have e2 := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
    (fun j => if maj (flipB i y j) = true then (1 : ZMod 2) else 0) (Finset.mem_univ i)
  have e3 : ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i,
        (if maj (flipB i y j) = true then (1 : ZMod 2) else 0)
      = ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, (if maj (y j) = true then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [flipB, hne]
  have e4 : maj (flipB i y i) = !maj (y i) := by
    have : flipB i y i = fun j => !y i j := by simp [flipB]
    rw [this]; exact maj_not hl (y i)
  have e5 : (if maj (flipB i y i) = true then (1 : ZMod 2) else 0)
      = (if maj (y i) = true then (1 : ZMod 2) else 0) + 1 := by
    rw [e4]; cases maj (y i) <;> first | (simp; done) | (simp; decide)
  have e6 : (∑ j, if maj (flipB i y j) = true then (1 : ZMod 2) else 0)
      = (∑ j, if maj (y j) = true then (1 : ZMod 2) else 0) + 1 := by
    rw [← e2, ← e1, e3, e5]; ring
  unfold blk
  rw [e6]
  generalize (∑ j, if maj (y j) = true then (1 : ZMod 2) else 0) = v
  revert v; decide

theorem half {k l : ℕ} (hl : Odd l) (hk : 0 < k) :
    (Finset.univ.filter fun y : Fin k → Fin l → Bool => blk y = true).card * 2 = 2 ^ (k * l) := by
  have hbij : (Finset.univ.filter fun y : Fin k → Fin l → Bool => blk y = true).card
      = (Finset.univ.filter fun y : Fin k → Fin l → Bool => ¬ blk y = true).card := by
    apply Finset.card_bij' (fun y _ => flipB ⟨0, hk⟩ y) (fun y _ => flipB ⟨0, hk⟩ y)
    · intro y hy
      have := (Finset.mem_filter.mp hy).2
      simp [blk_flipB hl, this]
    · intro y hy
      have := (Finset.mem_filter.mp hy).2
      simp only [Bool.not_eq_true] at this
      simp [blk_flipB hl, this]
    · intro y _; exact flipB_flipB _ y
    · intro y _; exact flipB_flipB _ y
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k → Fin l → Bool)))
    (fun y => blk y = true)
  rw [← hbij, Finset.card_univ] at htot
  have hcard : Fintype.card (Fin k → Fin l → Bool) = 2 ^ (k * l) := by
    simp [← pow_mul, mul_comm]
  omega

theorem density_main (n k l : ℕ) (hl : Odd l) (hk : 0 < k) :
    (Finset.univ.filter fun x : Fin n → Fin k → Fin l → Bool => ∀ i, blk (x i) = true).card * 2 ^ n
      = 2 ^ (n * (k * l)) := by
  have hset : (Finset.univ.filter fun x : Fin n → Fin k → Fin l → Bool => ∀ i, blk (x i) = true)
      = Fintype.piFinset (fun _ : Fin n => Finset.univ.filter fun y : Fin k → Fin l → Bool => blk y = true) := by
    ext x; simp [Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow,
    half hl hk, ← pow_mul, mul_comm]

end SP264

/-- For odd `l` and `k ≥ 1`, the AND over `n` groups of [XOR of `k` majorities of `l` bits = 1] accepts exactly a
`2^(-n)` fraction of the `2^(n*k*l)` inputs. -/
theorem X (n k l : ℕ) (hl : Odd l) (hk : 0 < k) :
    (Finset.univ.filter fun x : Fin n → Fin k → Fin l → Bool =>
      ∀ i, decide ((∑ j, if decide (l < 2 * (Finset.univ.filter fun a => x i j a = true).card) = true
        then (1 : ZMod 2) else 0) = 1) = true).card * 2 ^ n = 2 ^ (n * (k * l)) :=
  SP264.density_main n k l hl hk

#print axioms X

-- End of caxm-chlltv/CaxmDensity.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_823ea8df
