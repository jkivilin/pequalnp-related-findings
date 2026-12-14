import Mathlib
/-
  nexp-cards/rungs/706594734b55/splice_706594734b55.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_03dd3f9a.
-/

open Finset

/-! Card 706594734b55. Formalisation (the card has no Lean statement of its own):
* `P`, `Q` are probability weights on finite types `X`, `Y` (the two disjoint supports), atoms at most `a`;
* a test `t : T` is the pair `f t : X → Bool`, `g t : Y → Bool` (its values on the two sides); `M = |T|`;
* `pat S h` is the vector of test values `h` on the subfamily `S` (false outside `S`); "joint total variation
  at most `e` on `S`" is stated as: for every set `E` of vectors, `P(pattern ∈ E) - Q(pattern ∈ E) ≤ e`;
* a test is defeated by selections `xs`, `ys` unless it is `true` on all of `xs` and `false` on all of `ys`. -/

namespace SP270C

variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T] [DecidableEq X] [DecidableEq Y] [DecidableEq T]

def pat (S : Finset T) (h : T → Bool) : T → Bool := fun t => if t ∈ S then h t else false

def TVle (P : X → ℝ) (Q : Y → ℝ) (f : T → X → Bool) (g : T → Y → Bool) (L : ℕ) (e : ℝ) : Prop :=
  ∀ S : Finset T, S.card ≤ L → ∀ E : Finset (T → Bool),
    (∑ x ∈ univ.filter (fun x => pat S (fun t => f t x) ∈ E), P x)
      - (∑ y ∈ univ.filter (fun y => pat S (fun t => g t y) ∈ E), Q y) ≤ e

/-- One test: `P(f = 1) - Q(g = 1) ≤ e`. -/
theorem single (P : X → ℝ) (Q : Y → ℝ) (f : T → X → Bool) (g : T → Y → Bool) (L : ℕ) (e : ℝ)
    (hL : 1 ≤ L) (hTV : TVle P Q f g L e) (t : T) :
    (∑ x, P x * (if f t x = true then (1:ℝ) else 0)) - (∑ y, Q y * (if g t y = true then (1:ℝ) else 0)) ≤ e := by
  have h := hTV {t} (by simpa using hL) (univ.filter (fun v => v t = true))
  have e1 : ∀ h' : T → Bool, pat {t} h' ∈ univ.filter (fun v : T → Bool => v t = true) ↔ h' t = true := by
    intro h'
    simp [pat]
  simp only [e1] at h
  rw [Finset.sum_filter, Finset.sum_filter] at h
  simpa [mul_ite] using h

/-- A pair of points on which no test of a small subfamily separates in the oriented sense. -/
theorem final_pair (P : X → ℝ) (Q : Y → ℝ) (f : T → X → Bool) (g : T → Y → Bool) (L : ℕ) (e : ℝ)
    (hP1 : ∑ x, P x = 1) (he : e < 1) (hTV : TVle P Q f g L e) (S : Finset T) (hS : S.card ≤ L) :
    ∃ x y, ∀ t ∈ S, ¬ (f t x = true ∧ g t y = false) := by
  by_contra hcon
  push_neg at hcon
  have h := hTV S hS (univ.image (fun x => pat S (fun t => f t x)))
  have hX : univ.filter (fun x => pat S (fun t => f t x) ∈ univ.image (fun x => pat S (fun t => f t x)))
      = univ := by
    ext x
    simp
  have hY : univ.filter (fun y => pat S (fun t => g t y) ∈ univ.image (fun x => pat S (fun t => f t x)))
      = (∅ : Finset Y) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image, notMem_empty, iff_false, not_exists]
    intro x hxy
    obtain ⟨t, htS, h1, h2⟩ := hcon x y
    have h3 := congrFun hxy t
    simp only [pat, if_pos htS, h1, h2] at h3
    exact Bool.noConfusion h3
  rw [hX, hY, hP1, Finset.sum_empty] at h
  linarith

theorem pow_sum (u : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z] (w : Z → ℝ) :
    ∑ z : Fin u → Z, ∏ i, w (z i) = (∑ z, w z) ^ u := by
  have h := Finset.prod_univ_sum (fun (_ : Fin u) => (Finset.univ : Finset Z)) (fun _ z => w z)
  rw [Fintype.piFinset_univ] at h
  rw [← h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Stronger form.** `M·p^(2u) < L + 1` and `e < 1` suffice, given at least `u + 1` points on each side. -/
theorem strong (P : X → ℝ) (Q : Y → ℝ) (f : T → X → Bool) (g : T → Y → Bool) (L u : ℕ) (e : ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (hQ0 : ∀ y, 0 ≤ Q y) (hQ1 : ∑ y, Q y = 1)
    (hL : 1 ≤ L) (he : e < 1) (hTV : TVle P Q f g L e)
    (hM : (Fintype.card T : ℝ) * ((1 + e) / 2) ^ (2 * u) < L + 1)
    (hX : u + 1 ≤ Fintype.card X) (hY : u + 1 ≤ Fintype.card Y) :
    ∃ (xs : Finset X) (ys : Finset Y), xs.card = u + 1 ∧ ys.card = u + 1 ∧
      ∀ t, ¬ ((∀ x ∈ xs, f t x = true) ∧ (∀ y ∈ ys, g t y = false)) := by
  -- survival probabilities of one test on u independent points per side
  have hα0 : ∀ t, 0 ≤ ∑ x, P x * (if f t x = true then (1:ℝ) else 0) := fun t =>
    Finset.sum_nonneg (fun x _ => mul_nonneg (hP0 x) (by split_ifs <;> norm_num))
  have hγ0 : ∀ t, 0 ≤ ∑ y, Q y * (if g t y = false then (1:ℝ) else 0) := fun t =>
    Finset.sum_nonneg (fun y _ => mul_nonneg (hQ0 y) (by split_ifs <;> norm_num))
  have hsum : ∀ t, (∑ x, P x * (if f t x = true then (1:ℝ) else 0))
      + (∑ y, Q y * (if g t y = false then (1:ℝ) else 0)) ≤ 1 + e := by
    intro t
    have h1 := single P Q f g L e hL hTV t
    have h2 : (∑ y, Q y * (if g t y = false then (1:ℝ) else 0))
        + (∑ y, Q y * (if g t y = true then (1:ℝ) else 0)) = ∑ y, Q y := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      cases g t y <;> simp
    linarith
  have hbound : ∀ t, (∑ x, P x * (if f t x = true then (1:ℝ) else 0)) ^ u
      * (∑ y, Q y * (if g t y = false then (1:ℝ) else 0)) ^ u ≤ ((1 + e) / 2) ^ (2 * u) := by
    intro t
    have h1 := hsum t
    have h2 := hα0 t
    have h3 := hγ0 t
    rw [← mul_pow, pow_mul]
    apply pow_le_pow_left₀ (mul_nonneg h2 h3)
    nlinarith [sq_nonneg ((∑ x, P x * (if f t x = true then (1:ℝ) else 0))
      - (∑ y, Q y * (if g t y = false then (1:ℝ) else 0)))]
  -- the expected number of survivors
  have hx : ∀ t, ∑ x : Fin u → X, (∏ i, P (x i)) * ∏ i, (if f t (x i) = true then (1:ℝ) else 0)
      = (∑ x, P x * (if f t x = true then (1:ℝ) else 0)) ^ u := by
    intro t
    rw [← pow_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.prod_mul_distrib]
  have hy : ∀ t, ∑ y : Fin u → Y, (∏ i, Q (y i)) * ∏ i, (if g t (y i) = false then (1:ℝ) else 0)
      = (∑ y, Q y * (if g t y = false then (1:ℝ) else 0)) ^ u := by
    intro t
    rw [← pow_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.prod_mul_distrib]
  have step : ∀ t, ∑ x : Fin u → X, ∑ y : Fin u → Y, (∏ i, P (x i)) * (∏ i, Q (y i)) *
      ((∏ i, (if f t (x i) = true then (1:ℝ) else 0)) * ∏ i, (if g t (y i) = false then (1:ℝ) else 0))
      = (∑ x, P x * (if f t x = true then (1:ℝ) else 0)) ^ u
        * (∑ y, Q y * (if g t y = false then (1:ℝ) else 0)) ^ u := by
    intro t
    rw [← hx t, ← hy t, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  have hE : ∑ x : Fin u → X, ∑ y : Fin u → Y, (∏ i, P (x i)) * (∏ i, Q (y i)) *
      (∑ t, (∏ i, (if f t (x i) = true then (1:ℝ) else 0)) * ∏ i, (if g t (y i) = false then (1:ℝ) else 0))
      ≤ (Fintype.card T : ℝ) * ((1 + e) / 2) ^ (2 * u) := by
    calc _ = ∑ x : Fin u → X, ∑ y : Fin u → Y, ∑ t, (∏ i, P (x i)) * (∏ i, Q (y i)) *
          ((∏ i, (if f t (x i) = true then (1:ℝ) else 0)) * ∏ i, (if g t (y i) = false then (1:ℝ) else 0)) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ x : Fin u → X, ∑ t, ∑ y : Fin u → Y, (∏ i, P (x i)) * (∏ i, Q (y i)) *
          ((∏ i, (if f t (x i) = true then (1:ℝ) else 0)) * ∏ i, (if g t (y i) = false then (1:ℝ) else 0)) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ t, ∑ x : Fin u → X, ∑ y : Fin u → Y, (∏ i, P (x i)) * (∏ i, Q (y i)) *
          ((∏ i, (if f t (x i) = true then (1:ℝ) else 0)) * ∏ i, (if g t (y i) = false then (1:ℝ) else 0)) :=
          Finset.sum_comm
      _ = ∑ t, (∑ x, P x * (if f t x = true then (1:ℝ) else 0)) ^ u
          * (∑ y, Q y * (if g t y = false then (1:ℝ) else 0)) ^ u := Finset.sum_congr rfl (fun t _ => step t)
      _ ≤ ∑ _t : T, ((1 + e) / 2) ^ (2 * u) := Finset.sum_le_sum (fun t _ => hbound t)
      _ = (Fintype.card T : ℝ) * ((1 + e) / 2) ^ (2 * u) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW : ∑ x : Fin u → X, ∑ y : Fin u → Y, (∏ i, P (x i)) * (∏ i, Q (y i)) = 1 := by
    rw [← Finset.sum_mul_sum, pow_sum, pow_sum, hP1, hQ1]
    simp
  -- some outcome has at most L survivors
  obtain ⟨x, y, hN⟩ : ∃ (x : Fin u → X) (y : Fin u → Y),
      (∑ t, (∏ i, (if f t (x i) = true then (1:ℝ) else 0)) * ∏ i, (if g t (y i) = false then (1:ℝ) else 0))
        < L + 1 := by
    by_contra hcon
    push_neg at hcon
    have hge : (L : ℝ) + 1 ≤ ∑ x : Fin u → X, ∑ y : Fin u → Y, (∏ i, P (x i)) * (∏ i, Q (y i)) *
        (∑ t, (∏ i, (if f t (x i) = true then (1:ℝ) else 0)) * ∏ i, (if g t (y i) = false then (1:ℝ) else 0)) := by
      calc (L : ℝ) + 1 = ∑ x : Fin u → X, ∑ y : Fin u → Y, (∏ i, P (x i)) * (∏ i, Q (y i)) * ((L : ℝ) + 1) := by
            simp_rw [← Finset.sum_mul]
            rw [hW, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ =>
            mul_le_mul_of_nonneg_left (hcon x y)
              (mul_nonneg (Finset.prod_nonneg (fun i _ => hP0 _)) (Finset.prod_nonneg (fun i _ => hQ0 _)))))
    linarith
  have hterm : ∀ t, (∏ i, (if f t (x i) = true then (1:ℝ) else 0)) * ∏ i, (if g t (y i) = false then (1:ℝ) else 0)
      = if ((∀ i, f t (x i) = true) ∧ ∀ i, g t (y i) = false) then (1:ℝ) else 0 := by
    intro t
    by_cases h1 : ∀ i, f t (x i) = true <;> by_cases h2 : ∀ i, g t (y i) = false <;>
      simp [Finset.prod_boole, h1, h2]
  simp_rw [hterm] at hN
  rw [Finset.sum_boole] at hN
  have hScard : (univ.filter (fun t => (∀ i, f t (x i) = true) ∧ ∀ i, g t (y i) = false)).card ≤ L := by
    have : ((univ.filter (fun t => (∀ i, f t (x i) = true) ∧ ∀ i, g t (y i) = false)).card : ℝ)
        < ((L + 1 : ℕ) : ℝ) := by push_cast; exact hN
    have := Nat.cast_lt.mp this
    omega
  obtain ⟨x', y', hpair⟩ := final_pair P Q f g L e hP1 he hTV _ hScard
  have hcx : (univ.image x ∪ {x'}).card ≤ u + 1 := by
    have h1 := Finset.card_union_le (univ.image x) {x'}
    have h2 : (univ.image x).card ≤ u := by
      have := Finset.card_image_le (s := (univ : Finset (Fin u))) (f := x)
      simpa using this
    rw [Finset.card_singleton] at h1
    omega
  have hcy : (univ.image y ∪ {y'}).card ≤ u + 1 := by
    have h1 := Finset.card_union_le (univ.image y) {y'}
    have h2 : (univ.image y).card ≤ u := by
      have := Finset.card_image_le (s := (univ : Finset (Fin u))) (f := y)
      simpa using this
    rw [Finset.card_singleton] at h1
    omega
  obtain ⟨xs, hxs, hxc⟩ := Finset.exists_superset_card_eq hcx hX
  obtain ⟨ys, hys, hyc⟩ := Finset.exists_superset_card_eq hcy hY
  refine ⟨xs, ys, hxc, hyc, ?_⟩
  rintro t ⟨h1, h2⟩
  have htS : t ∈ univ.filter (fun t => (∀ i, f t (x i) = true) ∧ ∀ i, g t (y i) = false) := by
    rw [mem_filter]
    refine ⟨mem_univ _, fun i => h1 _ (hxs (mem_union_left _ (mem_image_of_mem x (mem_univ i)))),
      fun i => h2 _ (hys (mem_union_left _ (mem_image_of_mem y (mem_univ i))))⟩
  exact hpair t htS ⟨h1 _ (hxs (mem_union_right _ (mem_singleton_self x'))),
    h2 _ (hys (mem_union_right _ (mem_singleton_self y')))⟩

end SP270C

open SP270C in
/-- **Card 706594734b55, as asked** (with `u = b - 1 ≥ 1`): atoms at most `a`, joint total variation at most `e`
on every subfamily of at most `L` tests, `u(u-1)a + M((1+e)/2)^(2u)/(L+1) < 1` and `e + 2ua < 1`. Then there are
`u + 1` distinct points on each side such that no test is true on all selected `X` points and false on all
selected `Y` points. -/
theorem X {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T] [DecidableEq X] [DecidableEq Y] [DecidableEq T]
    (P : X → ℝ) (Q : Y → ℝ) (f : T → X → Bool) (g : T → Y → Bool) (L u : ℕ) (a e : ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (hQ0 : ∀ y, 0 ≤ Q y) (hQ1 : ∑ y, Q y = 1)
    (hPa : ∀ x, P x ≤ a) (hQa : ∀ y, Q y ≤ a)
    (hL : 1 ≤ L) (hu : 1 ≤ u) (he0 : 0 ≤ e) (hTV : TVle P Q f g L e)
    (h1 : (u : ℝ) * (u - 1) * a + (Fintype.card T : ℝ) * ((1 + e) / 2) ^ (2 * u) / (L + 1) < 1)
    (h2 : e + 2 * u * a < 1) :
    ∃ (xs : Finset X) (ys : Finset Y), xs.card = u + 1 ∧ ys.card = u + 1 ∧
      ∀ t, ¬ ((∀ x ∈ xs, f t x = true) ∧ (∀ y ∈ ys, g t y = false)) := by
  have huR : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hXne : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hP1
  obtain ⟨x0⟩ := hXne
  have ha : 0 ≤ a := le_trans (hP0 x0) (hPa x0)
  have hcard : ∀ {Z : Type} [Fintype Z] (R : Z → ℝ), (∑ z, R z = 1) → (∀ z, R z ≤ a) → u + 1 ≤ Fintype.card Z := by
    intro Z _ R hR1 hRa
    by_contra hlt
    push_neg at hlt
    have hle : (Fintype.card Z : ℝ) ≤ u := by exact_mod_cast (by omega : Fintype.card Z ≤ u)
    have h3 : (1:ℝ) ≤ Fintype.card Z * a := by
      calc (1:ℝ) = ∑ z, R z := hR1.symm
        _ ≤ ∑ _z : Z, a := Finset.sum_le_sum (fun z _ => hRa z)
        _ = Fintype.card Z * a := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hle ha]
  have hLpos : (0:ℝ) < (L : ℝ) + 1 := by positivity
  have hM : (Fintype.card T : ℝ) * ((1 + e) / 2) ^ (2 * u) < L + 1 := by
    have h3 : (Fintype.card T : ℝ) * ((1 + e) / 2) ^ (2 * u) / (L + 1) < 1 := by
      have : 0 ≤ (u : ℝ) * (u - 1) * a := mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha
      linarith
    rwa [div_lt_one hLpos] at h3
  have he : e < 1 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * u) ha]
  exact strong P Q f g L u e hP0 hP1 hQ0 hQ1 hL he hTV hM (hcard P hP1 hPa) (hcard Q hQ1 hQa)

-- End of nexp-cards/rungs/706594734b55/splice_706594734b55.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_03dd3f9a
