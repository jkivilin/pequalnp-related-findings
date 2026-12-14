import SP276.Monics

/-!
# The degree as a sum over prime-power divisors

For a monic polynomial `h` over a finite field and `N ≥ deg h`:
`deg h = ∑_{d ≤ N} ∑_{j ≤ N/d} ∑_{π monic irreducible of degree d, π^j ∣ h} d`  (`degree_sum`).
Also the reindexing of a double sum over `(m, d ∣ m)` as a sum over `(d, j)` with `m = j d`.
-/

namespace SP276

open Polynomial
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- Monic irreducible polynomials of degree `d`. -/
noncomputable def irr (F : Type*) [Field F] [Fintype F] (d : ℕ) : Finset F[X] :=
  (monics F d).filter fun π => Irreducible π

theorem mem_irr {d : ℕ} {π : F[X]} : π ∈ irr F d ↔ (π.Monic ∧ π.natDegree = d) ∧ Irreducible π := by
  unfold irr
  rw [Finset.mem_filter, mem_monics]

/-- Reindexing `(m, d ∣ m)` as `(d, j)` with `m = j * d`. -/
theorem sum_div_reindex {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    (∑ m ∈ Finset.Icc 1 n, ∑ d ∈ m.divisors, f m d) =
      ∑ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (n / d), f (j * d) d := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 / p.2⟩) (fun p _ => ⟨p.2 * p.1, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hm1, hmn⟩, ⟨hdm, hm0⟩⟩ := h
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
    have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdm
    refine ⟨⟨hdpos, by omega⟩, Nat.div_pos hdle hdpos, Nat.div_le_div_right hmn⟩
  · rintro ⟨d, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hd1, hdn⟩, ⟨hj1, hjn⟩⟩ := h
    have h1 : j * d ≤ n := by
      calc j * d ≤ (n / d) * d := Nat.mul_le_mul_right _ hjn
        _ ≤ n := Nat.div_mul_le_self n d
    have h2 : 1 ≤ j * d := Nat.mul_pos hj1 hd1
    exact ⟨⟨h2, h1⟩, Dvd.intro_left j rfl, by omega⟩
  · rintro ⟨m, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
    obtain ⟨-, ⟨hdm, -⟩⟩ := h
    simp [Nat.div_mul_cancel hdm]
  · rintro ⟨d, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    obtain ⟨⟨hd1, -⟩, -⟩ := h
    simp [Nat.mul_div_cancel j hd1]
  · rintro ⟨m, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
    obtain ⟨-, ⟨hdm, -⟩⟩ := h
    simp [Nat.div_mul_cancel hdm]

/-- The weight: prime-power divisors of `h`, counted with the degree of the prime. -/
noncomputable def wt (N : ℕ) (h : F[X]) : ℤ :=
  ∑ d ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N / d), ∑ π ∈ irr F d, if π ^ j ∣ h then (d : ℤ) else 0

theorem wt_one (N : ℕ) : wt N (1 : F[X]) = 0 := by
  unfold wt
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun π hπ => ?_
  have hirr := (mem_irr.mp hπ).2
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [if_neg]
  intro hdvd
  have hu : IsUnit (π ^ j) := isUnit_of_dvd_one hdvd
  exact hirr.not_isUnit ((isUnit_pow_iff (by omega)).mp hu)

/-- Multiplying by a monic irreducible `p` adds `deg p` to the weight. -/
theorem wt_mul_irr (N : ℕ) {p h : F[X]} (hp : p.Monic) (hirr : Irreducible p) (hh : h.Monic)
    (hN : (p * h).natDegree ≤ N) : wt N (p * h) = wt N h + p.natDegree := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have he : 0 < p.natDegree := hirr.natDegree_pos
  have hdegmul : (p * h).natDegree = p.natDegree + h.natDegree := hp.natDegree_mul hh
  have heN : p.natDegree ≤ N := by omega
  -- the difference, term by term
  have hterm : ∀ d ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 (N / d), ∀ π ∈ irr F d,
      (if π ^ j ∣ p * h then (d : ℤ) else 0) =
        (if π ^ j ∣ h then (d : ℤ) else 0) +
          (if π = p then ((if p ^ (j - 1) ∣ h then (d : ℤ) else 0) - (if p ^ j ∣ h then (d : ℤ) else 0))
            else 0) := by
    intro d _ j hj π hπ
    obtain ⟨⟨hπm, _⟩, hπirr⟩ := mem_irr.mp hπ
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    by_cases hπp : π = p
    · subst hπp
      rw [if_pos rfl]
      have hiff : π ^ j ∣ π * h ↔ π ^ (j - 1) ∣ h := by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ', Nat.add_sub_cancel]
        exact mul_dvd_mul_iff_left hp0
      by_cases h1 : π ^ (j - 1) ∣ h <;> by_cases h2 : π ^ j ∣ h <;> simp [hiff, h1, h2]
    · rw [if_neg hπp, add_zero]
      have hcop : IsCoprime (π ^ j) p := by
        refine IsCoprime.pow_left ?_
        rw [hπirr.coprime_iff_not_dvd]
        intro hdvd
        exact hπp (eq_of_monic_of_associated hπm hp (hπirr.associated_of_dvd hirr hdvd))
      have hiff : π ^ j ∣ p * h ↔ π ^ j ∣ h := ⟨fun hd => hcop.dvd_of_dvd_mul_left hd, fun hd => Dvd.dvd.mul_left hd p⟩
      simp [hiff]
  unfold wt
  rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun j hj =>
    Finset.sum_congr rfl (fun π hπ => hterm d hd j hj π hπ)))]
  simp only [Finset.sum_add_distrib]
  congr 1
  -- only d = deg p and π = p contribute
  have hpin : p ∈ irr F p.natDegree := mem_irr.mpr ⟨⟨hp, rfl⟩, hirr⟩
  have hinner : ∀ d ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 (N / d),
      (∑ π ∈ irr F d, if π = p then ((if p ^ (j - 1) ∣ h then (d : ℤ) else 0) -
          (if p ^ j ∣ h then (d : ℤ) else 0)) else 0) =
        if d = p.natDegree then ((if p ^ (j - 1) ∣ h then (d : ℤ) else 0) -
          (if p ^ j ∣ h then (d : ℤ) else 0)) else 0 := by
    intro d _ j _
    by_cases hd : d = p.natDegree
    · subst hd
      rw [if_pos rfl, Finset.sum_ite_eq' (irr F p.natDegree) p, if_pos hpin]
    · rw [if_neg hd]
      refine Finset.sum_eq_zero fun π hπ => ?_
      rw [if_neg]
      rintro rfl
      exact hd (mem_irr.mp hπ).1.2.symm
  rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun j hj => hinner d hd j hj))]
  have hsw : ∀ d ∈ Finset.Icc 1 N,
      (∑ j ∈ Finset.Icc 1 (N / d), if d = p.natDegree then ((if p ^ (j - 1) ∣ h then (d : ℤ) else 0) -
          (if p ^ j ∣ h then (d : ℤ) else 0)) else 0) =
        if d = p.natDegree then (∑ j ∈ Finset.Icc 1 (N / p.natDegree),
          ((if p ^ (j - 1) ∣ h then (p.natDegree : ℤ) else 0) -
            (if p ^ j ∣ h then (p.natDegree : ℤ) else 0))) else 0 := by
    intro d _
    by_cases hd : d = p.natDegree
    · subst hd; simp
    · simp [hd]
  rw [Finset.sum_congr rfl hsw, Finset.sum_ite_eq' (Finset.Icc 1 N) p.natDegree,
    if_pos (Finset.mem_Icc.mpr ⟨he, heN⟩)]
  -- telescoping
  have htel : ∀ J : ℕ, (∑ j ∈ Finset.Icc 1 J,
      ((if p ^ (j - 1) ∣ h then (p.natDegree : ℤ) else 0) - (if p ^ j ∣ h then (p.natDegree : ℤ) else 0))) =
        (if p ^ 0 ∣ h then (p.natDegree : ℤ) else 0) - (if p ^ J ∣ h then (p.natDegree : ℤ) else 0) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
      ring
  rw [htel]
  have hnot : ¬ p ^ (N / p.natDegree) ∣ h := by
    intro hdvd
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hh.ne_zero
    rw [natDegree_pow] at h1
    have h2 : N < (N / p.natDegree) * p.natDegree + p.natDegree := Nat.lt_div_mul_add he
    omega
  simp [hnot]

/-- **The degree as a sum over prime-power divisors.** -/
theorem degree_sum (N : ℕ) : ∀ (n : ℕ) (h : F[X]), h.Monic → h.natDegree = n → n ≤ N →
    wt N h = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h hh hdeg hN
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have : h = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
        have hc : h.coeff 0 = 1 := by
          have := hh.coeff_natDegree
          rwa [hdeg] at this
        rw [hc, map_one]
      rw [this, wt_one]; rfl
    · have hnu : ¬ IsUnit h := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      obtain ⟨p, hpm, hpirr, hpdvd⟩ := Polynomial.exists_monic_irreducible_factor h hnu
      obtain ⟨h1, rfl⟩ := hpdvd
      have hh1 : h1.Monic := hpm.of_mul_monic_left hh
      have hd := hpm.natDegree_mul hh1
      have he : 0 < p.natDegree := hpirr.natDegree_pos
      rw [wt_mul_irr N hpm hpirr hh1 (by omega), ih h1.natDegree (by omega) h1 hh1 rfl (by omega)]
      rw [← hdeg, hd]
      push_cast
      ring

end SP276

#print axioms SP276.sum_div_reindex
#print axioms SP276.degree_sum
