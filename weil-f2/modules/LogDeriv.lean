import SP276.Mangoldt

/-!
# The logarithmic-derivative identity

`aC n` is the sum of the character over monic polynomials of degree `n` coprime to `Q`; `sC m` is the
polynomial-side form of the character sum over the field of `2^m` elements (see `count`). Then
`n * aC n = ∑_{m=1}^{n} sC m * aC (n - m)`: in generating functions, `T L' = S L`.
-/

namespace SP276

open Polynomial
open scoped Classical

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

/-- The character. -/
noncomputable def chi (Q N h : F[X]) : ℤ := sgn (lam Q N h)

/-- Monic polynomials of degree `n` coprime to `Q`. -/
noncomputable def cop (Q : F[X]) (n : ℕ) : Finset F[X] := (monics F n).filter fun h => IsCoprime h Q

theorem mem_cop {Q : F[X]} {n : ℕ} {h : F[X]} :
    h ∈ cop Q n ↔ (h.Monic ∧ h.natDegree = n) ∧ IsCoprime h Q := by
  unfold cop
  rw [Finset.mem_filter, mem_monics]

/-- The coefficients of the L-polynomial. -/
noncomputable def aC (Q N : F[X]) (n : ℕ) : ℤ := ∑ h ∈ cop Q n, chi Q N h

/-- The character sums, polynomial side. -/
noncomputable def sC (Q N : F[X]) (m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, ∑ π ∈ irrcop Q d, (d : ℤ) * sgn ((m / d) • lam Q N π)

theorem lam_pow {Q N π : F[X]} (hQ : Q.Monic) (hcop : IsCoprime π Q) (j : ℕ) :
    lam Q N (π ^ j) = j • lam Q N π := by
  induction j with
  | zero => simp [lam_one]
  | succ j ih => rw [pow_succ, lam_mul hQ (hcop.pow_left) hcop, ih, succ_nsmul]

theorem irrcop_eq (Q : F[X]) (d : ℕ) : irrcop Q d = (irr F d).filter fun π => IsCoprime π Q := by
  ext π
  rw [mem_irrcop, Finset.mem_filter, mem_irr]
  tauto

/-- Multiples of a prime power among the coprime monic polynomials of degree `n`. -/
theorem sum_multiples (h2 : ∀ z : F, z = 0 ∨ z = 1) {Q N π : F[X]} (hQ : Q.Monic) {d j n : ℕ}
    (hπ : π ∈ irrcop Q d) (hjd : j * d ≤ n) :
    (∑ h ∈ cop Q n, if π ^ j ∣ h then chi Q N h else 0) = sgn (j • lam Q N π) * aC Q N (n - j * d) := by
  obtain ⟨⟨hπm, hπd⟩, hπirr, hπcop⟩ := mem_irrcop.mp hπ
  have hpm : (π ^ j).Monic := hπm.pow j
  have hpdeg : (π ^ j).natDegree = j * d := by rw [natDegree_pow, hπd]
  have hpcop : IsCoprime (π ^ j) Q := hπcop.pow_left
  rw [← Finset.sum_filter, aC, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun h' _ => π ^ j * h') ?_ ?_ ?_ ?_
  · intro h' hh'
    obtain ⟨⟨hm, hdeg⟩, hc⟩ := mem_cop.mp hh'
    refine Finset.mem_filter.mpr ⟨mem_cop.mpr ⟨⟨hpm.mul hm, ?_⟩, hpcop.mul_left hc⟩, Dvd.intro _ rfl⟩
    rw [hpm.natDegree_mul hm, hpdeg, hdeg]
    omega
  · intro a _ b _ hab
    exact mul_left_cancel₀ hpm.ne_zero hab
  · intro h hh
    obtain ⟨hmem, ⟨h', rfl⟩⟩ := Finset.mem_filter.mp hh
    obtain ⟨⟨hm, hdeg⟩, hc⟩ := mem_cop.mp hmem
    have hm' : h'.Monic := hpm.of_mul_monic_left hm
    refine ⟨h', mem_cop.mpr ⟨⟨hm', ?_⟩, IsCoprime.of_mul_left_right hc⟩, rfl⟩
    rw [hpm.natDegree_mul hm', hpdeg] at hdeg
    omega
  · intro h' hh'
    obtain ⟨-, hc⟩ := mem_cop.mp hh'
    unfold chi
    rw [lam_mul hQ hpcop hc, sgn_add h2, lam_pow hQ hπcop]

/-- **The logarithmic-derivative identity.** -/
theorem logderiv (h2 : ∀ z : F, z = 0 ∨ z = 1) {Q N : F[X]} (hQ : Q.Monic) (n : ℕ) :
    (n : ℤ) * aC Q N n = ∑ m ∈ Finset.Icc 1 n, sC Q N m * aC Q N (n - m) := by
  -- right-hand side, reindexed by (d, j)
  have hR : (∑ m ∈ Finset.Icc 1 n, sC Q N m * aC Q N (n - m)) =
      ∑ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (n / d), ∑ π ∈ irrcop Q d,
        (d : ℤ) * (sgn (j • lam Q N π) * aC Q N (n - j * d)) := by
    have h1 : ∀ m ∈ Finset.Icc 1 n, sC Q N m * aC Q N (n - m) =
        ∑ d ∈ m.divisors, ∑ π ∈ irrcop Q d,
          (d : ℤ) * (sgn ((m / d) • lam Q N π) * aC Q N (n - m)) := by
      intro m _
      unfold sC
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun π _ => ?_
      ring
    rw [Finset.sum_congr rfl h1,
      sum_div_reindex n (fun m d => ∑ π ∈ irrcop Q d,
        (d : ℤ) * (sgn ((m / d) • lam Q N π) * aC Q N (n - m)))]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun j _ => ?_
    have hd1 : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [Nat.mul_div_cancel j hd1]
  -- left-hand side through the weight
  have hL : (n : ℤ) * aC Q N n = ∑ h ∈ cop Q n, chi Q N h * wt n h := by
    unfold aC
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    obtain ⟨⟨hm, hdeg⟩, -⟩ := mem_cop.mp hh
    rw [degree_sum n n h hm hdeg le_rfl, mul_comm]
  rw [hL, hR]
  unfold wt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm, irrcop_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjd : j * d ≤ n := by
    calc j * d ≤ (n / d) * d := Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hj).2
      _ ≤ n := Nat.div_mul_le_self n d
  by_cases hc : IsCoprime π Q
  · rw [if_pos hc]
    have hπ' : π ∈ irrcop Q d := by rw [irrcop_eq]; exact Finset.mem_filter.mpr ⟨hπ, hc⟩
    rw [← sum_multiples h2 hQ hπ' hjd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hdv : π ^ j ∣ h <;> simp [hdv, mul_comm]
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun h hh => ?_
    rw [if_neg, mul_zero]
    intro hdv
    obtain ⟨-, hcQ⟩ := mem_cop.mp hh
    exact hc (hcQ.of_isCoprime_of_dvd_left ((dvd_pow_self π (by omega)).trans hdv))

end SP276

#print axioms SP276.sum_multiples
#print axioms SP276.logderiv
