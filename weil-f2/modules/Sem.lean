import SP276.Model

/-!
# What the bit-level profile of a residue means

For a residue `r < 1024` with a certified inverse `g` (`mm r g 10 = 1`) and a numerator `n < 1024`:
bit 0 of `prof1 (mm (der r) g 10) (mm 273 g 10) n` is `lam Q (toPoly n) (toPoly r)` and bit `j + 1` is
`Bmap Q (toPoly n) (toPoly r) (X ^ j)` for `j < 10`. A residue with a nonzero annihilator is not coprime to `Q`.
-/

namespace SP276

open Polynomial

variable {F : Type*} [Field F] [CharP F 2]

/-- A bit as an element of `F`. -/
def b2F (F : Type*) [Field F] (b : Bool) : F := if b then 1 else 0

omit [CharP F 2] in
theorem EQ_toPoly {u : ℕ} (hu : u < 1024) : EQ (Qm F) (toPoly F u) = b2F F (u.testBit 9) := by
  unfold EQ b2F
  rw [toPoly_mod_self hu, Qm_natDegree, coeff_toPoly]

omit [CharP F 2] in
theorem toPoly_one : toPoly F 1 = 1 := by
  ext j
  rw [coeff_toPoly, coeff_one]
  cases j with
  | zero => simp
  | succ j => simp [Nat.testBit_succ]

/-- `X^j` times a residue. -/
def xtk : ℕ → ℕ → ℕ
  | w, 0 => w
  | w, j + 1 => xtk (xt w) j

theorem xtk_spec : ∀ (j w : ℕ), w < 1024 →
    xtk w j < 1024 ∧ Qm F ∣ toPoly F (xtk w j) - toPoly F w * X ^ j
  | 0, w, hw => ⟨hw, by simp [xtk]⟩
  | j + 1, w, hw => by
      obtain ⟨h1, h2⟩ := xtk_spec j (xt w) (xt_lt w hw)
      refine ⟨h1, ?_⟩
      rw [xtk]
      have h3 : Qm F ∣ toPoly F (xt w) - X * toPoly F w := by
        rw [toPoly_xt hw]
        exact Polynomial.dvd_modByMonic_sub _ _
      obtain ⟨u, hu⟩ := h2
      obtain ⟨v, hv⟩ := h3
      exact ⟨u + v * X ^ j, by rw [pow_succ]; linear_combination hu + X ^ j * hv⟩

/-- The bits `testBit (xtk w j) 9`, `j < k`, packed. -/
def bp : ℕ → ℕ → ℕ
  | _, 0 => 0
  | w, k + 1 => (if w.testBit 9 then 1 else 0) + 2 * bp (xt w) k

theorem bp_bit : ∀ (k w j : ℕ), j < k → (bp w k).testBit j = (xtk w j).testBit 9
  | 0, _, _, h => by omega
  | k + 1, w, 0, _ => by
      rw [bp, Nat.testBit_zero, xtk]
      by_cases h : w.testBit 9 <;> simp [h, Nat.add_mul_mod_self_left]
  | k + 1, w, j + 1, h => by
      rw [bp, Nat.testBit_succ, xtk]
      have : ((if w.testBit 9 = true then 1 else 0) + 2 * bp (xt w) k) / 2 = bp (xt w) k := by
        by_cases h9 : w.testBit 9 <;> simp [h9] <;> omega
      rw [this]
      exact bp_bit k (xt w) j (by omega)

/-- The profile of a unit for one numerator. -/
def prof1 (z y n : ℕ) : ℕ := (if (mm n z 10).testBit 9 then 1 else 0) + 2 * bp (mm n y 10) 10

theorem prof1_zero (z y n : ℕ) : (prof1 z y n).testBit 0 = (mm n z 10).testBit 9 := by
  rw [prof1, Nat.testBit_zero]
  by_cases h : (mm n z 10).testBit 9 <;> simp [h, Nat.add_mul_mod_self_left]

theorem prof1_succ (z y n j : ℕ) (hj : j < 10) :
    (prof1 z y n).testBit (j + 1) = (xtk (mm n y 10) j).testBit 9 := by
  rw [prof1, Nat.testBit_succ]
  have : ((if (mm n z 10).testBit 9 = true then 1 else 0) + 2 * bp (mm n y 10) 10) / 2 =
      bp (mm n y 10) 10 := by
    by_cases h9 : (mm n z 10).testBit 9 <;> simp [h9] <;> omega
  rw [this, bp_bit 10 _ j hj]

theorem der_Q : der 1650 = 273 := by decide

/-- **Units.** -/
theorem unit_sem [Fintype F] {r g : ℕ} (hr : r < 1024) (hg : g < 1024) (h1 : mm r g 10 = 1) :
    IsCoprime (toPoly F r) (Qm F) ∧ ∀ n < 1024,
      lam (Qm F) (toPoly F n) (toPoly F r) =
        b2F F ((prof1 (mm (der r) g 10) (mm 273 g 10) n).testBit 0) ∧
      ∀ j < 10, Bmap (Qm F) (toPoly F n) (toPoly F r) (X ^ j) =
        b2F F ((prof1 (mm (der r) g 10) (mm 273 g 10) n).testBit (j + 1)) := by
  have hQ : (Qm F).Monic := Qm_monic
  -- the inverse
  obtain ⟨-, hrg⟩ := mm_spec (F := F) hr 10 g (by simpa using hg)
  rw [h1, toPoly_one] at hrg
  have hinv : Qm F ∣ toPoly F g * toPoly F r - 1 := by
    have := Polynomial.dvd_modByMonic_sub (toPoly F r * toPoly F g) (Qm F)
    rw [← hrg] at this
    obtain ⟨u, hu⟩ := this
    exact ⟨-u, by linear_combination -hu⟩
  have hcop : IsCoprime (toPoly F r) (Qm F) := by
    obtain ⟨u, hu⟩ := hinv
    exact ⟨toPoly F g, -u, by linear_combination hu⟩
  refine ⟨hcop, fun n hn => ⟨?_, fun j hj => ?_⟩⟩
  · -- lam
    have hdr : der r < 1024 := by
      unfold der
      exact lt_of_le_of_lt Nat.and_le_left (by
        have : r >>> 1 ≤ r := Nat.shiftRight_le r 1
        omega)
    obtain ⟨hz, hzs⟩ := mm_spec (F := F) hdr 10 g (by simpa using hg)
    obtain ⟨hm, hms⟩ := mm_spec (F := F) hn 10 (mm (der r) g 10) (by simpa using hz)
    rw [prof1_zero, ← EQ_toPoly hm, lam_eq hQ hcop hinv]
    apply EQ_congr hQ
    rw [hms, hzs, toPoly_der (lt_of_lt_of_le hr (by norm_num))]
    obtain ⟨u, hu⟩ := Polynomial.dvd_modByMonic_sub
      (toPoly F n * ((derivative (toPoly F r) * toPoly F g) %ₘ Qm F)) (Qm F)
    obtain ⟨v, hv⟩ := Polynomial.dvd_modByMonic_sub (derivative (toPoly F r) * toPoly F g) (Qm F)
    exact ⟨-u - toPoly F n * v, by linear_combination -hu - toPoly F n * hv⟩
  · -- Bmap
    obtain ⟨hy, hys⟩ := mm_spec (F := F) (show (273 : ℕ) < 1024 by norm_num) 10 g (by simpa using hg)
    obtain ⟨hw, hws⟩ := mm_spec (F := F) hn 10 (mm 273 g 10) (by simpa using hy)
    obtain ⟨hx, hxs⟩ := xtk_spec (F := F) j _ hw
    rw [prof1_succ _ _ _ _ hj, ← EQ_toPoly hx, Bmap_apply]
    apply EQ_congr hQ
    have hQ' : toPoly F 273 = derivative (Qm F) := by
      rw [← der_Q]; exact toPoly_der (by norm_num)
    rw [hws, hys, hQ'] at hxs
    obtain ⟨u1, hu1⟩ := hxs
    obtain ⟨u2, hu2⟩ := Polynomial.dvd_modByMonic_sub
      (toPoly F n * ((derivative (Qm F) * toPoly F g) %ₘ Qm F)) (Qm F)
    obtain ⟨u3, hu3⟩ := Polynomial.dvd_modByMonic_sub (derivative (Qm F) * toPoly F g) (Qm F)
    obtain ⟨u4, hu4⟩ := invQ_spec hcop
    obtain ⟨u5, hu5⟩ := hinv
    refine ⟨toPoly F n * derivative (Qm F) * X ^ j * (toPoly F g * u4 - invQ (Qm F) (toPoly F r) * u5)
      - u1 - u2 * X ^ j - toPoly F n * u3 * X ^ j, ?_⟩
    linear_combination (toPoly F n * derivative (Qm F) * X ^ j * toPoly F g) * hu4
      - (toPoly F n * derivative (Qm F) * X ^ j * invQ (Qm F) (toPoly F r)) * hu5
      - hu1 - X ^ j * hu2 - (toPoly F n * X ^ j) * hu3

/-- **Non-units.** -/
theorem nonunit_sem {r g : ℕ} (hr : r < 1024) (hg : g < 1024) (hg0 : 0 < g) (h0 : mm r g 10 = 0) :
    ¬ IsCoprime (toPoly F r) (Qm F) := by
  rintro ⟨a, b, hab⟩
  obtain ⟨-, hrg⟩ := mm_spec (F := F) hr 10 g (by simpa using hg)
  rw [h0, toPoly_zero] at hrg
  have hdvd : Qm F ∣ toPoly F r * toPoly F g := (Polynomial.modByMonic_eq_zero_iff_dvd Qm_monic).mp hrg.symm
  obtain ⟨u, hu⟩ := hdvd
  have hdg : Qm F ∣ toPoly F g := ⟨a * u + b * toPoly F g, by linear_combination (-(toPoly F g)) * hab + a * hu⟩
  have hgne : toPoly F g ≠ 0 := by
    intro h
    have := toPoly_injective (F := F) (a := g) (b := 0) (by rw [h, toPoly_zero])
    omega
  have h1 := Polynomial.natDegree_le_of_dvd hdg hgne
  rw [Qm_natDegree] at h1
  have h2 : (toPoly F g).natDegree < 10 :=
    (Polynomial.natDegree_lt_iff_degree_lt hgne).mpr (degree_toPoly_lt (k := 10) (by simpa using hg))
  omega

end SP276

#print axioms SP276.unit_sem
#print axioms SP276.nonunit_sem
