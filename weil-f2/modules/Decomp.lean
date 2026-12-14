import SP276.Lows

/-!
# The coefficients of the L-polynomial through residues modulo `Q`

Write a monic `h` of degree `n ≥ D = deg Q` as `Q * (X^e + t') + ρ` with `e = n - D`. The character is
`sgn (lam ρ + B_ρ (X^e) + B_ρ t')` with `B_ρ` additive, so the sum over `t'` is `2^e` or `0` (`aC_high`).
For `n ≥ 2 D` it vanishes whenever `Q ∤ N Q'` (`aC_vanish`). For `n < D` the sum runs over the units of that
degree (`aC_low`).
-/

namespace SP276

open Polynomial
open scoped Classical

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

theorem EQ_zero (Q : F[X]) : EQ Q 0 = 0 := by simp [EQ]

/-- Residues coprime to `Q`. -/
noncomputable def unitsQ (Q : F[X]) : Finset F[X] := (lows F Q.natDegree).filter fun ρ => IsCoprime ρ Q

theorem mem_unitsQ {Q ρ : F[X]} : ρ ∈ unitsQ Q ↔ ρ.degree < Q.natDegree ∧ IsCoprime ρ Q := by
  unfold unitsQ
  rw [Finset.mem_filter, mem_lows]

/-- The additive map `t ↦ EQ Q (N Q' ρ⁻¹ t)`. -/
noncomputable def Bmap (Q N ρ : F[X]) : F[X] →+ F :=
  AddMonoidHom.mk' (fun t => EQ Q (N * derivative Q * invQ Q ρ * t)) (fun a b => by
    rw [mul_add, EQ_add])

theorem Bmap_apply (Q N ρ t : F[X]) : Bmap Q N ρ t = EQ Q (N * derivative Q * invQ Q ρ * t) := rfl

theorem monic_of_ne_zero (h2 : ∀ z : F, z = 0 ∨ z = 1) {p : F[X]} (hp : p ≠ 0) : p.Monic :=
  (h2 p.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hp)

/-- The character on `Q t + ρ`. -/
theorem lam_decomp {Q N ρ t : F[X]} (hQ : Q.Monic) (hρ : IsCoprime ρ Q) :
    lam Q N (Q * t + ρ) = lam Q N ρ + Bmap Q N ρ t := by
  have hc : IsCoprime (Q * t + ρ) Q := IsCoprime.mul_add_left_left_iff.mpr hρ
  obtain ⟨u, hu⟩ := invQ_spec hρ
  have hg : Q ∣ invQ Q ρ * (Q * t + ρ) - 1 := ⟨invQ Q ρ * t + u, by linear_combination hu⟩
  rw [lam_eq hQ hc hg, Bmap_apply]
  unfold lam
  rw [← EQ_add]
  apply EQ_congr hQ
  refine ⟨N * derivative t * invQ Q ρ, ?_⟩
  simp only [derivative_add, derivative_mul]
  ring

theorem aC_decomp (h2 : ∀ z : F, z = 0 ∨ z = 1) {Q N : F[X]} (hQ : Q.Monic) {n : ℕ}
    (hn : Q.natDegree ≤ n) :
    aC Q N n = ∑ ρ ∈ unitsQ Q, ∑ t' ∈ lows F (n - Q.natDegree),
      sgn (lam Q N ρ + Bmap Q N ρ (X ^ (n - Q.natDegree)) + Bmap Q N ρ t') := by
  unfold aC
  rw [← Finset.sum_product']
  symm
  have hmon : ∀ t' ∈ lows F (n - Q.natDegree), (X ^ (n - Q.natDegree) + t').Monic ∧
      (X ^ (n - Q.natDegree) + t').natDegree = n - Q.natDegree := by
    intro t' ht'
    refine mem_monics.mp ?_
    rw [monics_eq_image]
    exact Finset.mem_image.mpr ⟨t', ht', rfl⟩
  refine Finset.sum_bij (fun p _ => Q * (X ^ (n - Q.natDegree) + p.2) + p.1) ?_ ?_ ?_ ?_
  · rintro ⟨ρ, t'⟩ hp
    obtain ⟨hρ, ht'⟩ := Finset.mem_product.mp hp
    obtain ⟨hρdeg, hρc⟩ := mem_unitsQ.mp hρ
    obtain ⟨htm, htd⟩ := hmon t' ht'
    have hQt : (Q * (X ^ (n - Q.natDegree) + t')).Monic := hQ.mul htm
    have hQtd : (Q * (X ^ (n - Q.natDegree) + t')).natDegree = n := by
      rw [hQ.natDegree_mul htm, htd]; omega
    have hlt : ρ.degree < (Q * (X ^ (n - Q.natDegree) + t')).degree := by
      rw [Polynomial.degree_eq_natDegree hQt.ne_zero, hQtd]
      exact lt_of_lt_of_le hρdeg (by exact_mod_cast hn)
    refine mem_cop.mpr ⟨⟨hQt.add_of_left hlt, ?_⟩, IsCoprime.mul_add_left_left_iff.mpr hρc⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hQtd]
  · rintro ⟨ρ1, t1⟩ hp1 ⟨ρ2, t2⟩ hp2 heq
    obtain ⟨hρ1, -⟩ := Finset.mem_product.mp hp1
    obtain ⟨hρ2, -⟩ := Finset.mem_product.mp hp2
    have hd1 : ρ1.degree < Q.degree := by
      rw [Polynomial.degree_eq_natDegree hQ.ne_zero]; exact (mem_unitsQ.mp hρ1).1
    have hd2 : ρ2.degree < Q.degree := by
      rw [Polynomial.degree_eq_natDegree hQ.ne_zero]; exact (mem_unitsQ.mp hρ2).1
    simp only at heq
    have u1 := Polynomial.div_modByMonic_unique (X ^ (n - Q.natDegree) + t1) ρ1 hQ
      ⟨by rw [add_comm], hd1⟩
    have u2 := Polynomial.div_modByMonic_unique (X ^ (n - Q.natDegree) + t2) ρ2 hQ
      ⟨by rw [add_comm], hd2⟩
    rw [heq] at u1
    have ht : X ^ (n - Q.natDegree) + t1 = X ^ (n - Q.natDegree) + t2 := u1.1.symm.trans u2.1
    have hρ : ρ1 = ρ2 := u1.2.symm.trans u2.2
    rw [hρ, add_left_cancel ht]
  · intro h hh
    obtain ⟨⟨hm, hdeg⟩, hc⟩ := mem_cop.mp hh
    have hsplit : h %ₘ Q + Q * (h /ₘ Q) = h := Polynomial.modByMonic_add_div h Q
    have hQ1 : Q ≠ 1 ∨ Q = 1 := (em (Q = 1)).symm
    have hrdeg : (h %ₘ Q).degree < Q.degree := Polynomial.degree_modByMonic_lt h hQ
    have htdeg : (h /ₘ Q).natDegree = n - Q.natDegree := by
      rw [Polynomial.natDegree_divByMonic h hQ, hdeg]
    have htne : h /ₘ Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at hsplit
      rw [hsplit, Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.degree_eq_natDegree hQ.ne_zero,
        hdeg] at hrdeg
      have : n < Q.natDegree := by exact_mod_cast hrdeg
      omega
    have htm : (h /ₘ Q) ∈ monics F (n - Q.natDegree) := mem_monics.mpr ⟨monic_of_ne_zero h2 htne, htdeg⟩
    rw [monics_eq_image] at htm
    obtain ⟨t', ht', htt⟩ := Finset.mem_image.mp htm
    have hcop : IsCoprime (h %ₘ Q) Q := by
      rw [← hsplit, add_comm] at hc
      exact IsCoprime.mul_add_left_left_iff.mp hc
    refine ⟨(h %ₘ Q, t'), Finset.mem_product.mpr ⟨mem_unitsQ.mpr ⟨?_, hcop⟩, ht'⟩, ?_⟩
    · rwa [Polynomial.degree_eq_natDegree hQ.ne_zero] at hrdeg
    · simp only
      rw [htt, add_comm]
      exact hsplit
  · rintro ⟨ρ, t'⟩ hp
    obtain ⟨hρ, -⟩ := Finset.mem_product.mp hp
    simp only
    unfold chi
    rw [lam_decomp hQ (mem_unitsQ.mp hρ).2, map_add, add_assoc]

/-- **The coefficients at degree at least `D`.** -/
theorem aC_high (h2 : ∀ z : F, z = 0 ∨ z = 1) (hcard : Fintype.card F = 2) {Q N : F[X]}
    (hQ : Q.Monic) {n : ℕ} (hn : Q.natDegree ≤ n) :
    aC Q N n = (2 : ℤ) ^ (n - Q.natDegree) * ∑ ρ ∈ unitsQ Q,
      if ∀ i < n - Q.natDegree, Bmap Q N ρ (X ^ i) = 0
        then sgn (lam Q N ρ + Bmap Q N ρ (X ^ (n - Q.natDegree))) else 0 := by
  rw [aC_decomp h2 hQ hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h1 : ∀ t' ∈ lows F (n - Q.natDegree),
      sgn (lam Q N ρ + Bmap Q N ρ (X ^ (n - Q.natDegree)) + Bmap Q N ρ t') =
        sgn (lam Q N ρ + Bmap Q N ρ (X ^ (n - Q.natDegree))) * sgn (Bmap Q N ρ t') :=
    fun t' _ => sgn_add h2 _ _
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, char_sum h2 hcard]
  split_ifs <;> ring

/-- **Vanishing beyond degree `2 D - 1`.** -/
theorem aC_vanish (h2 : ∀ z : F, z = 0 ∨ z = 1) (hcard : Fintype.card F = 2) {Q N : F[X]}
    (hQ : Q.Monic) (hND : ¬ Q ∣ N * derivative Q) {n : ℕ} (hn : 2 * Q.natDegree ≤ n) :
    aC Q N n = 0 := by
  rw [aC_high h2 hcard hQ (by omega)]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ρ hρ => ?_)
  rw [if_neg]
  intro hall
  apply hND
  obtain ⟨-, hρc⟩ := mem_unitsQ.mp hρ
  -- the remainder w of N Q' ρ⁻¹ is zero
  have hw : (N * derivative Q * invQ Q ρ) %ₘ Q = 0 := by
    by_contra hne
    have hwdeg : ((N * derivative Q * invQ Q ρ) %ₘ Q).degree < Q.degree :=
      Polynomial.degree_modByMonic_lt _ hQ
    have hnat : ((N * derivative Q * invQ Q ρ) %ₘ Q).natDegree < Q.natDegree :=
      Polynomial.natDegree_lt_natDegree hne hwdeg
    have hi := hall (Q.natDegree - 1 - ((N * derivative Q * invQ Q ρ) %ₘ Q).natDegree) (by omega)
    rw [Bmap_apply] at hi
    have hcong : EQ Q (N * derivative Q * invQ Q ρ *
          X ^ (Q.natDegree - 1 - ((N * derivative Q * invQ Q ρ) %ₘ Q).natDegree)) =
        EQ Q ((N * derivative Q * invQ Q ρ) %ₘ Q *
          X ^ (Q.natDegree - 1 - ((N * derivative Q * invQ Q ρ) %ₘ Q).natDegree)) := by
      apply EQ_congr hQ
      have := Polynomial.modByMonic_add_div (N * derivative Q * invQ Q ρ) Q
      refine ⟨((N * derivative Q * invQ Q ρ) /ₘ Q) *
        X ^ (Q.natDegree - 1 - ((N * derivative Q * invQ Q ρ) %ₘ Q).natDegree), ?_⟩
      linear_combination (-(X ^ (Q.natDegree - 1 - ((N * derivative Q * invQ Q ρ) %ₘ Q).natDegree))) * this
    rw [hcong] at hi
    unfold EQ at hi
    have hdeg2 : ((N * derivative Q * invQ Q ρ) %ₘ Q *
        X ^ (Q.natDegree - 1 - ((N * derivative Q * invQ Q ρ) %ₘ Q).natDegree)).natDegree =
          Q.natDegree - 1 := by
      rw [Polynomial.natDegree_mul_X_pow _ hne]
      omega
    have hself : ((N * derivative Q * invQ Q ρ) %ₘ Q *
        X ^ (Q.natDegree - 1 - ((N * derivative Q * invQ Q ρ) %ₘ Q).natDegree)) %ₘ Q =
        (N * derivative Q * invQ Q ρ) %ₘ Q *
        X ^ (Q.natDegree - 1 - ((N * derivative Q * invQ Q ρ) %ₘ Q).natDegree) := by
      rw [Polynomial.modByMonic_eq_self_iff hQ]
      have hne2 : (N * derivative Q * invQ Q ρ) %ₘ Q *
          X ^ (Q.natDegree - 1 - ((N * derivative Q * invQ Q ρ) %ₘ Q).natDegree) ≠ 0 :=
        mul_ne_zero hne (pow_ne_zero _ X_ne_zero)
      rw [Polynomial.degree_eq_natDegree hne2, Polynomial.degree_eq_natDegree hQ.ne_zero, hdeg2]
      have : 0 < Q.natDegree := by omega
      exact_mod_cast Nat.sub_lt this Nat.one_pos
    rw [hself] at hi
    have hi' : ((N * derivative Q * invQ Q ρ) %ₘ Q *
        X ^ (Q.natDegree - 1 - ((N * derivative Q * invQ Q ρ) %ₘ Q).natDegree)).leadingCoeff = 0 := by
      unfold Polynomial.leadingCoeff
      rw [hdeg2]
      exact hi
    exact (mul_ne_zero hne (pow_ne_zero _ X_ne_zero)) (leadingCoeff_eq_zero.mp hi')
  have hdvd : Q ∣ N * derivative Q * invQ Q ρ := (Polynomial.modByMonic_eq_zero_iff_dvd hQ).mp hw
  obtain ⟨u, hu⟩ := invQ_spec hρc
  obtain ⟨v, hv⟩ := hdvd
  exact ⟨v * ρ - N * derivative Q * u, by linear_combination ρ * hv - N * derivative Q * hu⟩

/-- **The coefficients below degree `D`.** -/
theorem aC_low (h2 : ∀ z : F, z = 0 ∨ z = 1) {Q N : F[X]} (hQ : Q.Monic) {n : ℕ}
    (hn : n < Q.natDegree) :
    aC Q N n = ∑ ρ ∈ (unitsQ Q).filter (fun ρ => ρ.natDegree = n), sgn (lam Q N ρ) := by
  unfold aC chi
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext h
  rw [mem_cop, Finset.mem_filter, mem_unitsQ]
  constructor
  · rintro ⟨⟨hm, hdeg⟩, hc⟩
    refine ⟨⟨?_, hc⟩, hdeg⟩
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hdeg]
    exact_mod_cast hn
  · rintro ⟨⟨-, hc⟩, hdeg⟩
    have hne : h ≠ 0 := by
      rintro rfl
      have hu : IsUnit Q := isCoprime_zero_left.mp hc
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    exact ⟨⟨monic_of_ne_zero h2 hne, hdeg⟩, hc⟩

end SP276

#print axioms SP276.aC_high
#print axioms SP276.aC_vanish
#print axioms SP276.aC_low
