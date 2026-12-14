import SP276.PolyList
import SP276.RealRoots

/-!
# Checkable certificates for the factors of an L-polynomial

A factor is given by integer coefficient lists. `Fac.U f g N M`: `f g = 1 - X^N` and the coefficients of
`X f' g` are at most `M` in absolute value. `Fac.R f G pts`: `f` is the homogenisation of the monic `G` at
`(1 + 2X², X)` and `G` changes sign between the rational points `pts`, all inside `(-√8, √8)`.
`checkFac` is the kernel-checkable test; `fac_sound` gives the logarithmic-derivative series with the
coefficient bound `weight * √(2^k)`.
-/

namespace SP276

open Polynomial

/-- The real polynomial of an integer coefficient list. -/
noncomputable def ofListR (l : List ℤ) : ℝ[X] := (ofList l).map (Int.castRingHom ℝ)

theorem ofListR_nil : ofListR [] = 0 := by simp [ofListR, ofList]

theorem ofListR_cons (a : ℤ) (l : List ℤ) : ofListR (a :: l) = C (a : ℝ) + X * ofListR l := by
  simp [ofListR, ofList]

theorem ofListR_lmul (l m : List ℤ) : ofListR (lmul l m) = ofListR l * ofListR m := by
  simp [ofListR, ofList_lmul]

theorem ofListR_lpow (l : List ℤ) (n : ℕ) : ofListR (lpow l n) = ofListR l ^ n := by
  simp [ofListR, ofList_lpow]

theorem ofListR_ladd (l m : List ℤ) : ofListR (ladd l m) = ofListR l + ofListR m := by
  simp [ofListR, ofList_ladd]

theorem ofListR_lsmul (c : ℤ) (l : List ℤ) : ofListR (lsmul c l) = C (c : ℝ) * ofListR l := by
  simp [ofListR, ofList_lsmul]

theorem ofListR_lder (l : List ℤ) : ofListR (lder l) = derivative (ofListR l) := by
  simp [ofListR, ofList_lder, derivative_map]

theorem coeff_ofListR (l : List ℤ) (k : ℕ) : (ofListR l).coeff k = ((l.getD k 0 : ℤ) : ℝ) := by
  simp [ofListR, coeff_map, coeff_ofList]

/-! ## Root-of-unity factors -/

/-- `1 - X^N` as a list, `N ≥ 1`. -/
def oneSubXpow (N : ℕ) : List ℤ := 1 :: (List.replicate (N - 1) 0 ++ [-1])

theorem ofListR_replicate (k : ℕ) (c : ℤ) : ofListR (List.replicate k 0 ++ [c]) = C (c : ℝ) * X ^ k := by
  induction k with
  | zero => simp [ofListR_cons, ofListR_nil]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, ofListR_cons, ih, pow_succ]
    simp
    ring

theorem ofListR_oneSubXpow (N : ℕ) (hN : 1 ≤ N) : ofListR (oneSubXpow N) = 1 - X ^ N := by
  rw [oneSubXpow, ofListR_cons, ofListR_replicate]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp [pow_succ]
  ring

def checkU (f g : List ℤ) (N M : ℕ) : Bool :=
  decide (1 ≤ N) && decide (lmul f g = oneSubXpow N) &&
    (lmul (0 :: lder f) g).all (fun r => decide (|r| ≤ (M : ℤ)))

theorem U_sound (f g : List ℤ) (N M : ℕ) (h : checkU f g N M = true) :
    ∃ H : PowerSeries ℝ, LD (ofListR f) H ∧ ∀ k, |PowerSeries.coeff k H| ≤ (M : ℝ) := by
  unfold checkU at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hN, hfg⟩, hall⟩ := h
  have hfg' : ofListR f * ofListR g = 1 - X ^ N := by
    rw [← ofListR_lmul, hfg, ofListR_oneSubXpow N hN]
  refine LD_unit (ofListR f) (ofListR g) N hN hfg' M ?_
  intro k
  have e : X * derivative (ofListR f) * ofListR g = ofListR (lmul (0 :: lder f) g) := by
    rw [ofListR_lmul, ofListR_cons, ofListR_lder]
    simp
  rw [e, coeff_ofListR]
  by_cases hk : k < (lmul (0 :: lder f) g).length
  · have hmem : (lmul (0 :: lder f) g).getD k 0 ∈ lmul (0 :: lder f) g := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have := hall _ hmem
    exact_mod_cast this
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

/-! ## Factors with roots on the circle of radius √2 -/

/-- `∑ g_i p^i q^(e-i)` for the coefficient list `g`. -/
def evh (p q : ℤ) : List ℤ → ℤ
  | [] => 0
  | [g] => g
  | g :: h :: t => g * q ^ (t.length + 1) + p * evh p q (h :: t)

theorem evh_sem (p q : ℤ) (hq : (q : ℝ) ≠ 0) : ∀ l : List ℤ, l ≠ [] →
    ((evh p q l : ℤ) : ℝ) = (q : ℝ) ^ (l.length - 1) * (ofListR l).eval ((p : ℝ) / (q : ℝ))
  | [], h => absurd rfl h
  | [g], _ => by simp [evh, ofListR_cons, ofListR_nil]
  | g :: h :: t, _ => by
      have ih := evh_sem p q hq (h :: t) (by simp)
      rw [evh, ofListR_cons]
      push_cast
      rw [ih]
      simp only [List.length_cons, Nat.add_sub_cancel, eval_add, eval_C, eval_mul, eval_X]
      field_simp
      ring

/-- The homogenisation at `(1 + 2X², X)`, on lists. -/
def lhom : List ℤ → List ℤ
  | [] => []
  | [g] => [g]
  | g :: h :: t => ladd (lsmul g (lpow [0, 1] (t.length + 1))) (lmul [1, 0, 2] (lhom (h :: t)))

theorem divX_ofListR (g : ℤ) (l : List ℤ) : (ofListR (g :: l)).divX = ofListR l := by
  rw [ofListR_cons, divX_add, divX_C, zero_add]
  ext n
  rw [coeff_divX, coeff_X_mul]

theorem lhom_sem : ∀ l : List ℤ, l ≠ [] →
    ofListR (lhom l) = homP (1 + C 2 * X ^ 2) X (ofListR l) (l.length - 1)
  | [], h => absurd rfl h
  | [g], _ => by simp [lhom, homP, ofListR_cons, ofListR_nil]
  | g :: h :: t, _ => by
      have ih := lhom_sem (h :: t) (by simp)
      have hA : ofListR [1, 0, 2] = 1 + C 2 * X ^ 2 := by
        simp [ofListR_cons, ofListR_nil]; ring
      have hB : ofListR [0, 1] = X := by simp [ofListR_cons, ofListR_nil]
      have h0 : (ofListR (g :: h :: t)).coeff 0 = (g : ℝ) := by rw [coeff_ofListR]; simp
      rw [lhom, ofListR_ladd, ofListR_lsmul, ofListR_lpow, ofListR_lmul, ih, hA, hB]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [homP, h0, divX_ofListR]

def altZ (G : List ℤ) : List (ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: l =>
    decide (a.1 * b.2 < b.1 * a.2 ∧ evh a.1 a.2 G * evh b.1 b.2 G < 0) && altZ G (b :: l)

def checkR (f G : List ℤ) (pts : List (ℤ × ℤ)) : Bool :=
  decide (1 ≤ G.length) && decide (G.getD (G.length - 1) 0 = 1) && decide (f = lhom G) &&
    decide (pts.length = G.length) && pts.all (fun a => decide (0 < a.2 ∧ a.1 * a.1 < 8 * a.2 * a.2)) &&
    altZ G pts

theorem monic_of_list (G : List ℤ) (h1 : 1 ≤ G.length) (hlast : G.getD (G.length - 1) 0 = 1) :
    (ofListR G).Monic ∧ (ofListR G).natDegree = G.length - 1 := by
  have hc : (ofListR G).coeff (G.length - 1) = 1 := by rw [coeff_ofListR, hlast]; simp
  have hle : (ofListR G).natDegree ≤ G.length - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_ofListR, List.getD_eq_default _ _ (by omega)]
    simp
  have hdeg : (ofListR G).natDegree = G.length - 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)
  refine ⟨?_, hdeg⟩
  unfold Monic leadingCoeff
  rw [hdeg, hc]

theorem alt_sem (G : List ℤ) (hG : G ≠ []) : ∀ pts : List (ℤ × ℤ), (∀ a ∈ pts, 0 < a.2) →
    altZ G pts = true → Alt (ofListR G) (pts.map (fun a => (a.1 : ℝ) / (a.2 : ℝ)))
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: l, hpos, h => by
      rw [altZ, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hlt, hsign⟩, hrest⟩ := h
      have ha : (0 : ℝ) < (a.2 : ℝ) := by exact_mod_cast hpos a List.mem_cons_self
      have hb : (0 : ℝ) < (b.2 : ℝ) := by
        exact_mod_cast hpos b (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨?_, ?_, alt_sem G hG (b :: l) (fun c hc => hpos c (List.mem_cons_of_mem _ hc)) hrest⟩
      · rw [div_lt_div_iff₀ ha hb]
        exact_mod_cast hlt
      · have e1 := evh_sem a.1 a.2 ha.ne' G hG
        have e2 := evh_sem b.1 b.2 hb.ne' G hG
        have hs : ((evh a.1 a.2 G : ℤ) : ℝ) * ((evh b.1 b.2 G : ℤ) : ℝ) < 0 := by exact_mod_cast hsign
        rw [e1, e2] at hs
        have hpa : (0 : ℝ) < (a.2 : ℝ) ^ (G.length - 1) := pow_pos ha _
        have hpb : (0 : ℝ) < (b.2 : ℝ) ^ (G.length - 1) := pow_pos hb _
        by_contra hge
        have hge' : 0 ≤ eval ((a.1 : ℝ) / a.2) (ofListR G) * eval ((b.1 : ℝ) / b.2) (ofListR G) :=
          not_lt.mp hge
        have : 0 ≤ (a.2 : ℝ) ^ (G.length - 1) * eval ((a.1 : ℝ) / a.2) (ofListR G) *
            ((b.2 : ℝ) ^ (G.length - 1) * eval ((b.1 : ℝ) / b.2) (ofListR G)) := by
          have h3 := mul_nonneg (mul_nonneg hpa.le hpb.le) hge'
          nlinarith [h3]
        linarith

/-- Products of the quadratic factors. -/
theorem LD_quads : ∀ us : List ℝ, (∀ u ∈ us, u ^ 2 < 8) →
    ∃ H : PowerSeries ℝ, LD (us.map (fun u => (1 + C 2 * X ^ 2) - C u * X)).prod H ∧
      ∀ k, |PowerSeries.coeff k H| ≤ (2 * us.length : ℝ) * Real.sqrt (2 ^ k)
  | [], _ => ⟨0, by simpa using LD.one, fun k => by simp⟩
  | u :: us, h => by
      obtain ⟨H1, hH1, hb1⟩ := LD_quad u (h u List.mem_cons_self)
      obtain ⟨H2, hH2, hb2⟩ := LD_quads us (fun v hv => h v (List.mem_cons_of_mem _ hv))
      refine ⟨H1 + H2, ?_, fun k => ?_⟩
      · rw [List.map_cons, List.prod_cons]
        have e : (1 + C 2 * X ^ 2 : ℝ[X]) - C u * X = 1 - C u * X + C 2 * X ^ 2 := by ring
        rw [e]
        exact hH1.mul hH2
      · rw [map_add]
        refine (abs_add_le _ _).trans ?_
        have := hb1 k
        have := hb2 k
        simp only [List.length_cons]
        push_cast
        nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ k)]

theorem R_sound (f G : List ℤ) (pts : List (ℤ × ℤ)) (h : checkR f G pts = true) :
    ∃ H : PowerSeries ℝ, LD (ofListR f) H ∧
      ∀ k, |PowerSeries.coeff k H| ≤ ((2 * (G.length - 1) : ℕ) : ℝ) * Real.sqrt (2 ^ k) := by
  unfold checkR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hlen, hlast⟩, hf⟩, hpl⟩, hpts⟩, halt⟩ := h
  have hG : G ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨hm, hdeg⟩ := monic_of_list G hlen hlast
  have hpos : ∀ a ∈ pts, 0 < a.2 := fun a ha => (hpts a ha).1
  have hAlt := alt_sem G hG pts hpos halt
  have hs8 : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hbnd : ∀ x ∈ pts.map (fun a => (a.1 : ℝ) / (a.2 : ℝ)), -Real.sqrt 8 < x ∧ x < Real.sqrt 8 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hq, hlt⟩ := hpts a ha
    have hq' : (0 : ℝ) < (a.2 : ℝ) := by exact_mod_cast hq
    have hlt' : (a.1 : ℝ) * a.1 < 8 * a.2 * a.2 := by exact_mod_cast hlt
    have : ((a.1 : ℝ) / a.2) ^ 2 < Real.sqrt 8 ^ 2 := by
      rw [hsq8, div_pow, div_lt_iff₀ (by positivity)]
      nlinarith
    exact abs_lt.mp (abs_lt_of_sq_lt_sq this hs8)
  obtain ⟨us, hul, hprod, hub⟩ := roots_of_alt (ofListR G) hm (-Real.sqrt 8) (Real.sqrt 8) _
    (by rw [List.length_map, hpl, hdeg]; omega) hAlt hbnd
  have hu8 : ∀ u ∈ us, u ^ 2 < 8 := by
    intro u hu
    obtain ⟨h1, h2⟩ := hub u hu
    rw [← hsq8]
    exact sq_lt_sq' h1 h2
  obtain ⟨H, hH, hb⟩ := LD_quads us hu8
  have hfeq : ofListR f = (us.map (fun u => (1 + C 2 * X ^ 2) - C u * X)).prod := by
    rw [hf, lhom_sem G hG, ← hdeg, ← hul]
    conv_lhs => rw [hprod]
    rw [hul]
    have := hom_prod (1 + C 2 * X ^ 2) X us
    rw [hul] at this
    rw [← hul]
    exact hom_prod (1 + C 2 * X ^ 2) X us
  refine ⟨H, by rw [hfeq]; exact hH, fun k => ?_⟩
  have := hb k
  rw [hul, hdeg] at this
  push_cast
  exact_mod_cast this

end SP276

#print axioms SP276.U_sound
#print axioms SP276.R_sound
