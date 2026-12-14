import SP276.LogDeriv

/-!
# Polynomials of degree below `e`, and character sums of additive maps over them
-/

namespace SP276

open Polynomial
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The polynomials of degree below `e`. -/
noncomputable def lows (F : Type*) [Field F] [Fintype F] (e : ℕ) : Finset F[X] :=
  (Finset.univ : Finset (Fin e → F)).image (fun v => ∑ i : Fin e, C (v i) * X ^ (i : ℕ))

theorem mem_lows {e : ℕ} {p : F[X]} : p ∈ lows F e ↔ p.degree < e := by
  unfold lows
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, -, rfl⟩
    exact Polynomial.degree_sum_fin_lt v
  · intro hp
    refine ⟨fun i => p.coeff i, Finset.mem_univ _, ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) e]
    by_cases h0 : p = 0
    · simp [h0]
    · have hnat : p.natDegree < e := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hp
      conv_rhs => rw [p.as_sum_range' e hnat]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← C_mul_X_pow_eq_monomial]

theorem monics_eq_image (e : ℕ) : monics F e = (lows F e).image (fun t => X ^ e + t) := by
  unfold monics lows
  rw [Finset.image_image]
  rfl

theorem coeff_lowsum {e : ℕ} (v : Fin e → F) (j : Fin e) :
    (∑ i : Fin e, C (v i) * X ^ (i : ℕ)).coeff j = v j := by
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem card_lows (e : ℕ) : (lows F e).card = Fintype.card F ^ e := by
  unfold lows
  rw [Finset.card_image_of_injective]
  · simp
  · intro v w hvw
    funext j
    have := congrArg (fun p => p.coeff (j : ℕ)) hvw
    simp only [coeff_lowsum] at this
    exact this

theorem add_mem_lows {e : ℕ} {p q : F[X]} (hp : p ∈ lows F e) (hq : q ∈ lows F e) : p + q ∈ lows F e := by
  rw [mem_lows] at *
  exact lt_of_le_of_lt (Polynomial.degree_add_le p q) (max_lt hp hq)

theorem X_pow_mem_lows {e i : ℕ} (hi : i < e) : (X ^ i : F[X]) ∈ lows F e := by
  rw [mem_lows, degree_X_pow]
  exact_mod_cast hi

variable [CharP F 2]

/-- The character sum of an additive map over the polynomials of degree below `e`. -/
theorem char_sum (h2 : ∀ z : F, z = 0 ∨ z = 1) (hcard : Fintype.card F = 2) (φ : F[X] →+ F) (e : ℕ) :
    (∑ t ∈ lows F e, sgn (φ t)) = if ∀ i < e, φ (X ^ i) = 0 then (2 : ℤ) ^ e else 0 := by
  by_cases hall : ∀ i < e, φ (X ^ i) = 0
  · rw [if_pos hall]
    have hzero : ∀ t ∈ lows F e, φ t = 0 := by
      intro t ht
      unfold lows at ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ht
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases h2 (v i) with h | h
      · simp [h]
      · rw [h, map_one, one_mul]; exact hall i i.isLt
    rw [Finset.sum_congr rfl (fun t ht => by rw [hzero t ht, sgn_zero]), Finset.sum_const, card_lows, hcard]
    simp
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨i0, hi0, hφ⟩ := hall
    have h1 : φ (X ^ i0) = 1 := (h2 _).resolve_left hφ
    refine Finset.sum_involution (fun t _ => t + X ^ i0) ?_ ?_ ?_ ?_
    · intro t _
      rw [map_add, h1, sgn_add h2]
      have : sgn (1 : F) = -1 := by simp [sgn]
      rw [this]; ring
    · intro t _ _ heq
      have : (X ^ i0 : F[X]) = 0 := by
        have := congrArg (fun p => p - t) heq
        simpa using this
      exact (pow_ne_zero i0 X_ne_zero) this
    · intro t ht
      exact add_mem_lows ht (X_pow_mem_lows hi0)
    · intro t _
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

end SP276

#print axioms SP276.char_sum
#print axioms SP276.mem_lows
