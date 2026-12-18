import Mathlib

/-
  pathfinding/sp360/lean/ProbArc.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_129565f2.
-/

/-!
# SP360, file 5: the arc bound of Theorem B (step B1)

Offsets `e = exp(i θ)` with `θ` uniform on `(-π, π]`. For a fixed complex `u`, the probability
that `e u` is NOT at least `β` inside some sector of angle `2π/q` is at most `(q + 1) β / π`.
(The exact value is `q β / π`; the extra `β / π` comes from counting the arcs that meet the
interval `(-π, π]` without using periodicity.)
-/

open MeasureTheory Complex

noncomputable section

namespace SP360A

/-- `zeta = exp(2 pi i / q)` (the same definition as in DecoderQ.lean). -/
def zeta (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

/-- The offset `exp(i θ)`. -/
def eOf (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem eOf_ne_zero (θ : ℝ) : eOf θ ≠ 0 := Complex.exp_ne_zero _

theorem measurable_eOf : Measurable eOf := by
  unfold eOf
  exact Complex.measurable_exp.comp (Complex.measurable_ofReal.mul_const _)

/-- **Key step.** If `θ + arg u` is at distance at least `β` from every boundary angle
`(2j+1)π/q`, then `e u` is at least `β` inside some sector. -/
theorem good_angle {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q)
    {u : ℂ} (hu : u ≠ 0) (θ : ℝ)
    (hfar : ∀ j : ℤ, β ≤ |θ + Complex.arg u - (2 * (j : ℝ) + 1) * Real.pi / q|) :
    ∃ k : ℕ, |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hpi := Real.pi_pos
  set φ : ℝ := Complex.arg u with hφ
  set t : ℝ := θ + φ with ht
  set k0 : ℤ := round (t * q / (2 * Real.pi)) with hk0
  set d : ℝ := t - 2 * Real.pi * k0 / q with hd
  -- |d| ≤ π/q
  have hround := abs_sub_round (t * q / (2 * Real.pi))
  have hd1 : |d| ≤ Real.pi / q := by
    have hfac : d = (t * q / (2 * Real.pi) - k0) * (2 * Real.pi / q) := by
      rw [hd]; field_simp
    rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / q)]
    calc |t * q / (2 * Real.pi) - k0| * (2 * Real.pi / q)
        ≤ (1 / 2) * (2 * Real.pi / q) := mul_le_mul_of_nonneg_right hround (by positivity)
      _ = Real.pi / q := by ring
  -- |d| ≤ π/q - β
  have hd2 : |d| ≤ Real.pi / q - β := by
    rw [abs_le] at hd1 ⊢
    constructor
    · by_contra hlt
      have hlt' : d < -(Real.pi / q - β) := not_le.1 hlt
      have h := hfar (k0 - 1)
      have heq : t - (2 * ((k0 - 1 : ℤ) : ℝ) + 1) * Real.pi / q = d + Real.pi / q := by
        rw [hd]; push_cast; field_simp; ring
      rw [heq, abs_of_nonneg (by linarith [hd1.1])] at h
      linarith
    · by_contra hgt
      have hgt' : Real.pi / q - β < d := not_le.1 hgt
      have h := hfar k0
      have heq : t - (2 * (k0 : ℝ) + 1) * Real.pi / q = d - Real.pi / q := by
        rw [hd]; field_simp; ring
      rw [heq, abs_of_nonpos (by linarith [hd1.2])] at h
      linarith
  -- the residue of k0 mod q as a natural number
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  set r : ℤ := k0 % q with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hqz
  set k : ℕ := r.toNat with hk
  have hkr : (k : ℤ) = r := Int.toNat_of_nonneg hr0
  set m : ℤ := k0 / q with hm
  have hk0eq : k0 = q * m + k := by
    rw [hkr, hr, hm]; exact (Int.mul_ediv_add_emod k0 q).symm
  refine ⟨k, ?_⟩
  -- compute the product
  have hu' := Complex.norm_mul_exp_arg_mul_I u
  have hzk : (zeta q)⁻¹ ^ k = Complex.exp (-(k : ℂ) * (2 * Real.pi * Complex.I / q)) := by
    unfold zeta
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; ring
  have hprod : eOf θ * u * (zeta q)⁻¹ ^ k
      = ((‖u‖ : ℝ) : ℂ) * Complex.exp ((d : ℂ) * Complex.I) := by
    have hk0c : (k0 : ℂ) = (q : ℂ) * (m : ℂ) + (k : ℂ) := by exact_mod_cast hk0eq
    have hexp : Complex.exp ((d : ℂ) * Complex.I)
        = Complex.exp ((θ : ℂ) * Complex.I + (φ : ℂ) * Complex.I
            + -(k : ℂ) * (2 * Real.pi * Complex.I / q)) := by
      have : (θ : ℂ) * Complex.I + (φ : ℂ) * Complex.I + -(k : ℂ) * (2 * Real.pi * Complex.I / q)
          = (d : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hd, ht]; push_cast; rw [hk0c]; field_simp; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, Complex.exp_add, Complex.exp_add, hzk]
    conv_lhs => rw [← hu']
    unfold eOf
    ring
  rw [hprod, Complex.arg_real_mul _ (norm_pos_iff.2 hu), Complex.arg_exp_mul_I]
  have hpiq : Real.pi / q ≤ Real.pi := div_le_self hpi.le (by exact_mod_cast hq)
  have hmem : d ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    have := abs_le.1 hd2
    constructor <;> linarith [this.1, this.2]
  rw [(toIocMod_eq_self Real.two_pi_pos).2 hmem]
  exact hd2

/-- The uniform law on `(-π, π]`. -/
def unifAngle : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • (volume.restrict (Set.Ioc (-Real.pi) Real.pi))

instance : IsProbabilityMeasure unifAngle := by
  constructor
  unfold unifAngle
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  have : 1 / (2 * Real.pi) * (Real.pi - -Real.pi) = 1 := by
    field_simp; ring
  rw [this, ENNReal.ofReal_one]

/-- **B1, the arc bound.** For `θ` uniform on `(-π, π]` and any fixed `u`:
`P(e u is not at least β inside a sector) ≤ (q + 1) β / π`. -/
theorem arc_bound {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (u : ℂ) :
    unifAngle.real {θ | ¬ ∃ k : ℕ,
      |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ≤ (q + 1) * β / Real.pi := by
  classical
  have hpi := Real.pi_pos
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hrhs : 0 ≤ (q + 1) * β / Real.pi := by positivity
  by_cases hu : u = 0
  · have hempty : {θ : ℝ | ¬ ∃ k : ℕ,
        |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} = ∅ := by
      ext θ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      refine ⟨0, ?_⟩
      rw [hu]; simp; linarith
    rw [hempty]; simpa using hrhs
  set φ : ℝ := Complex.arg u with hφ
  let c : ℤ → ℝ := fun j => (2 * (j : ℝ) + 1) * Real.pi / q - φ
  set a : ℝ := (q : ℝ) / (2 * Real.pi) * (-Real.pi - β + φ) - 1 / 2 with ha
  let J : Finset ℤ := Finset.Ioc ⌊a⌋ (⌊a⌋ + q + 1)
  have hJcard : J.card = q + 1 := by
    simp only [J, Int.card_Ioc]
    have : ⌊a⌋ + (q : ℤ) + 1 - ⌊a⌋ = ((q + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  -- the bad set inside (-π, π] is covered by the arcs with index in J
  have hsub : {θ : ℝ | ¬ ∃ k : ℕ,
      |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ∩ Set.Ioc (-Real.pi) Real.pi
      ⊆ ⋃ j ∈ J, Set.Ioo (c j - β) (c j + β) := by
    rintro θ ⟨hbad, hθ⟩
    have hex : ∃ j : ℤ, |θ + φ - (2 * (j : ℝ) + 1) * Real.pi / q| < β := by
      by_contra hno
      push_neg at hno
      exact hbad (good_angle hq hβ0 hβ hu θ hno)
    obtain ⟨j, hj⟩ := hex
    have hj' := abs_lt.1 hj
    have hθI : θ ∈ Set.Ioo (c j - β) (c j + β) := by
      simp only [c, Set.mem_Ioo]; constructor <;> linarith [hj'.1, hj'.2]
    refine Set.mem_iUnion₂.2 ⟨j, ?_, hθI⟩
    -- j ∈ J
    have hc1 : -Real.pi - β < c j := by linarith [hθI.2, hθ.1]
    have hc2 : c j < Real.pi + β := by linarith [hθI.1, hθ.2]
    have hja : a < j := by
      rw [ha]
      have h1 : -Real.pi - β + φ < (2 * (j : ℝ) + 1) * Real.pi / q := by
        simp only [c] at hc1; linarith
      have h2 : (q : ℝ) / (2 * Real.pi) * (-Real.pi - β + φ)
          < (q : ℝ) / (2 * Real.pi) * ((2 * (j : ℝ) + 1) * Real.pi / q) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
      have h3 : (q : ℝ) / (2 * Real.pi) * ((2 * (j : ℝ) + 1) * Real.pi / q) = j + 1 / 2 := by
        field_simp
      linarith
    have hjb : (j : ℝ) < a + q + 1 := by
      rw [ha]
      have h1 : (2 * (j : ℝ) + 1) * Real.pi / q < Real.pi + β + φ := by
        simp only [c] at hc2; linarith
      have h2 : (q : ℝ) / (2 * Real.pi) * ((2 * (j : ℝ) + 1) * Real.pi / q)
          < (q : ℝ) / (2 * Real.pi) * (Real.pi + β + φ) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
      have h3 : (q : ℝ) / (2 * Real.pi) * ((2 * (j : ℝ) + 1) * Real.pi / q) = j + 1 / 2 := by
        field_simp
      have h4 : (q : ℝ) / (2 * Real.pi) * (Real.pi + β + φ)
          = (q : ℝ) / (2 * Real.pi) * (-Real.pi - β + φ) + q + q * β / Real.pi := by
        field_simp; ring
      have h5 : (q : ℝ) * β / Real.pi ≤ 1 := by
        rw [div_le_one hpi]
        have := mul_le_mul_of_nonneg_left hβ hqpos.le
        rwa [mul_div_cancel₀ _ hqpos.ne'] at this
      linarith
    simp only [J, Finset.mem_Ioc]
    constructor
    · exact Int.floor_lt.2 hja
    · have hfl : a < ⌊a⌋ + 1 := Int.lt_floor_add_one a
      have : (j : ℝ) < ((⌊a⌋ + q + 1 + 1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 this
      omega
  -- measure
  have hmeas : unifAngle {θ | ¬ ∃ k : ℕ,
      |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β}
      ≤ ENNReal.ofReal ((q + 1) * β / Real.pi) := by
    unfold unifAngle
    rw [Measure.smul_apply, Measure.restrict_apply' measurableSet_Ioc, smul_eq_mul]
    have h1 : volume ({θ : ℝ | ¬ ∃ k : ℕ,
        |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β}
        ∩ Set.Ioc (-Real.pi) Real.pi) ≤ ∑ j ∈ J, volume (Set.Ioo (c j - β) (c j + β)) :=
      le_trans (measure_mono hsub) (measure_biUnion_finset_le _ _)
    have h2 : ∑ j ∈ J, volume (Set.Ioo (c j - β) (c j + β))
        = ENNReal.ofReal ((q + 1) * (2 * β)) := by
      have : ∀ j ∈ J, volume (Set.Ioo (c j - β) (c j + β)) = ENNReal.ofReal (2 * β) := by
        intro j _
        rw [Real.volume_Ioo]; congr 1; ring
      rw [Finset.sum_congr rfl this, Finset.sum_const, hJcard, nsmul_eq_mul,
        show ((q : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) by push_cast; ring,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    calc ENNReal.ofReal (1 / (2 * Real.pi)) * volume ({θ : ℝ | ¬ ∃ k : ℕ,
          |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β}
          ∩ Set.Ioc (-Real.pi) Real.pi)
        ≤ ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal ((q + 1) * (2 * β)) := by
          rw [← h2]; gcongr
      _ = ENNReal.ofReal ((q + 1) * β / Real.pi) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  exact ENNReal.toReal_le_of_le_ofReal hrhs hmeas

end SP360A

end

#print axioms SP360A.good_angle
#print axioms SP360A.arc_bound

-- End of pathfinding/sp360/lean/ProbArc.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_129565f2
