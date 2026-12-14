import SP276.LogSeries

/-!
# Real roots from sign changes, and the factorisation of a homogenised polynomial

* `roots_of_alt`: a monic real polynomial of degree `e` that changes sign between `e + 1` increasing points
  is the product of `X - u` over `e` roots, each between the first and the last point.
* `hom_prod`: for `P = ∏ (X - u)`, the homogenised sum `∑ P_i A^i B^(e-i)` is `∏ (A - u B)`.
-/

namespace SP276

open Polynomial

/-- Consecutive points increase and the polynomial changes sign between them. -/
def Alt (G : ℝ[X]) : List ℝ → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a < b ∧ G.eval a * G.eval b < 0 ∧ Alt G (b :: l)

theorem exists_root_between (G : ℝ[X]) {a b : ℝ} (hab : a < b) (h : G.eval a * G.eval b < 0) :
    ∃ u, a < u ∧ u < b ∧ G.eval u = 0 := by
  have hcont : ContinuousOn (fun x => G.eval x) (Set.Icc a b) := G.continuous.continuousOn
  rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := intermediate_value_Ioo' hab.le hcont (show (0 : ℝ) ∈ Set.Ioo (G.eval b) (G.eval a) from ⟨h2, h1⟩)
    obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := this
    exact ⟨u, hu1, hu2, hu⟩
  · have := intermediate_value_Ioo hab.le hcont (show (0 : ℝ) ∈ Set.Ioo (G.eval a) (G.eval b) from ⟨h1, h2⟩)
    obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := this
    exact ⟨u, hu1, hu2, hu⟩

/-- Roots between consecutive points: increasing, above the first point, within the given bounds. -/
theorem roots_chain (G : ℝ[X]) (lo hi : ℝ) : ∀ (l : List ℝ) (a : ℝ), Alt G (a :: l) →
    (∀ x ∈ a :: l, lo < x ∧ x < hi) →
    ∃ us : List ℝ, us.length = l.length ∧ us.Pairwise (· < ·) ∧
      ∀ u ∈ us, G.eval u = 0 ∧ a < u ∧ lo < u ∧ u < hi
  | [], a, _, _ => ⟨[], rfl, List.Pairwise.nil, by simp⟩
  | b :: l, a, halt, hb => by
      obtain ⟨hab, hsign, hrest⟩ := halt
      obtain ⟨us, hlen, hpw, hus⟩ := roots_chain G lo hi l b hrest
        (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      obtain ⟨u, hu1, hu2, hu0⟩ := exists_root_between G hab hsign
      have ha := hb a List.mem_cons_self
      have hbb := hb b (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨u :: us, by simp [hlen], List.Pairwise.cons ?_ hpw, ?_⟩
      · intro v hv
        exact hu2.trans (hus v hv).2.1
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨hu0, hu1, ha.1.trans hu1, hu2.trans hbb.2⟩
        · obtain ⟨h0, h1, h2, h3⟩ := hus v hv'
          exact ⟨h0, hab.trans h1, h2, h3⟩

/-- **Real roots from sign changes.** -/
theorem roots_of_alt (G : ℝ[X]) (hm : G.Monic) (lo hi : ℝ) (t : List ℝ)
    (hlen : t.length = G.natDegree + 1) (halt : Alt G t) (hb : ∀ x ∈ t, lo < x ∧ x < hi) :
    ∃ us : List ℝ, us.length = G.natDegree ∧ G = (us.map (fun u => X - C u)).prod ∧
      ∀ u ∈ us, lo < u ∧ u < hi := by
  match t, hlen, halt, hb with
  | [], hlen, _, _ => simp at hlen
  | a :: l, hlen, halt, hb =>
    obtain ⟨us, hlen', hpw, hus⟩ := roots_chain G lo hi l a halt hb
    have hl : us.length = G.natDegree := by simp at hlen; omega
    refine ⟨us, hl, ?_, fun u hu => ⟨(hus u hu).2.2.1, (hus u hu).2.2.2⟩⟩
    have hnd : us.Nodup := hpw.imp (fun h => ne_of_lt h)
    have hG0 : G ≠ 0 := hm.ne_zero
    have hle : (us : Multiset ℝ) ≤ G.roots := by
      rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnd)]
      intro u hu
      rw [mem_roots hG0]
      exact (hus u (by simpa using hu)).1
    have hcard : G.roots.card ≤ (us : Multiset ℝ).card := by
      rw [Multiset.coe_card, hl]
      exact Polynomial.card_roots' G
    have heq : (us : Multiset ℝ) = G.roots := Multiset.eq_of_le_of_card_le hle hcard
    have hrc : G.roots.card = G.natDegree := by rw [← heq, Multiset.coe_card, hl]
    have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hrc
    rw [← heq, Multiset.map_coe, Multiset.prod_coe] at this
    exact this.symm

/-! ## Homogenisation -/

/-- `∑_{i ≤ e} P_i A^i B^(e-i)`, by recursion on `e`. -/
noncomputable def homP (A B : ℝ[X]) : ℝ[X] → ℕ → ℝ[X]
  | P, 0 => C (P.coeff 0)
  | P, e + 1 => C (P.coeff 0) * B ^ (e + 1) + A * homP A B P.divX e

theorem homP_add (A B : ℝ[X]) : ∀ (e : ℕ) (P P' : ℝ[X]),
    homP A B (P + P') e = homP A B P e + homP A B P' e
  | 0, P, P' => by simp [homP]
  | e + 1, P, P' => by
      simp only [homP, coeff_add, map_add, divX_add, homP_add A B e]
      ring

theorem homP_C_mul (A B : ℝ[X]) (c : ℝ) : ∀ (e : ℕ) (P : ℝ[X]),
    homP A B (C c * P) e = C c * homP A B P e
  | 0, P => by simp [homP]
  | e + 1, P => by
      simp only [homP, coeff_C_mul, map_mul, divX_C_mul, homP_C_mul A B c e]
      ring

theorem homP_succ (A B : ℝ[X]) : ∀ (e : ℕ) (P : ℝ[X]), P.natDegree ≤ e →
    homP A B P (e + 1) = B * homP A B P e
  | 0, P, h => by
      have hP : P.divX = 0 := by
        rw [divX_eq_zero_iff]
        exact eq_C_of_natDegree_le_zero h
      simp [homP, hP]
      ring
  | e + 1, P, h => by
      have hd : P.divX.natDegree ≤ e := by
        rw [natDegree_divX_eq_natDegree_tsub_one]; omega
      rw [homP, homP_succ A B e P.divX hd, homP]
      ring

theorem homP_mul (A B : ℝ[X]) (u : ℝ) (e : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ e) :
    homP A B ((X - C u) * P) (e + 1) = (A - C u * B) * homP A B P e := by
  have h0 : ((X - C u) * P).coeff 0 = -(u * P.coeff 0) := by
    rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]
  have hdiv : ((X - C u) * P).divX = P + C (-u) * P.divX := by
    have : (X - C u) * P = X * P + C (-u) * P := by rw [map_neg]; ring
    rw [this, divX_add, divX_C_mul]
    congr 1
    ext n
    rw [coeff_divX, coeff_X_mul]
  have hs := homP_succ A B e P hP
  rw [homP] at hs
  rw [homP, h0, hdiv, homP_add, homP_C_mul]
  simp only [map_neg, map_mul]
  linear_combination (-(C u)) * hs

/-- **Homogenisation of a product of linear factors.** -/
theorem hom_prod (A B : ℝ[X]) : ∀ us : List ℝ,
    homP A B (us.map (fun u => X - C u)).prod us.length = (us.map (fun u => A - C u * B)).prod
  | [] => by simp [homP]
  | u :: us => by
      have hdeg : (us.map (fun u => X - C u)).prod.natDegree ≤ us.length := by
        refine (natDegree_list_prod_le _).trans ?_
        have : ∀ l : List ℝ, ((l.map (fun u => X - C u)).map natDegree).sum ≤ l.length := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, natDegree_X_sub_C]; omega
        exact this us
      rw [List.map_cons, List.prod_cons, List.length_cons, homP_mul A B u _ _ hdeg, hom_prod A B us,
        List.map_cons, List.prod_cons]

end SP276

#print axioms SP276.roots_of_alt
#print axioms SP276.hom_prod
