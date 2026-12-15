import Mathlib

/-
  nexp-cards/rungs/c671380d7585/sp322/lean/SP322MinWeightCheck.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_f57158db.
-/

/-!
Side project 322 (card c671380d7585): the minimum-weight bound for binary polynomials and the
degree range it forces in the card's setting (Lemma R(a) of PROOFS.md).

* `wt p`: number of points of `F_2^m` where the polynomial `p` evaluates to a nonzero value.
* `min_weight`: a binary polynomial of total degree `D` with `D + k ≤ m` that is not the zero
  function has weight at least `2^k`.
* `card_degree_lower`: on `3n` variables, a function of weight in `(0, 4^n]` is not computed by any
  polynomial of total degree `< n`.
* `card_ratio`: on `3n` variables, if the function of `p` is computed by a polynomial of total
  degree `≤ n + j` (so `j ≤ 2n`), then `2^(2n - j) ≤ wt p`; with `wt p ≤ 4^n` this is the ratio bound
  `wt p / 2^(2n - j) ≤ 2^j`.
* `unbalanced_hyperplane` (Lemma U): a nonempty proper subset of `F_2^m` has fewer than half of its
  points on some affine hyperplane `{l·x = c}`, `l ≠ 0`.
* `split_cover`, `split_weight` (Lemma S, function level): with `l·e = 1`, every support point lies on
  `{l·x = c}`, is a translate by `e` of such a point, or lies off it where `g x + g (x + e) ≠ 0`; the last
  set is no larger than the support.
-/

open MvPolynomial

namespace SP322

lemma ZMod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- Hamming weight of the function `F_2^m → F_2` computed by `p`. -/
noncomputable def wt {m : ℕ} (p : MvPolynomial (Fin m) (ZMod 2)) : ℕ :=
  (Finset.univ.filter (fun x : Fin m → ZMod 2 => eval x p ≠ 0)).card

lemma wt_congr {m : ℕ} {p q : MvPolynomial (Fin m) (ZMod 2)} (h : ∀ x, eval x p = eval x q) :
    wt p = wt q := by
  unfold wt
  congr 1
  ext x
  simp [h x]

lemma wt_zero {m : ℕ} : wt (0 : MvPolynomial (Fin m) (ZMod 2)) = 0 := by
  simp [wt]

/-- Splitting the cube along the first coordinate. -/
lemma card_split {m : ℕ} (F : (Fin (m + 1) → ZMod 2) → Prop) [DecidablePred F] :
    (Finset.univ.filter F).card =
      (Finset.univ.filter (fun s : Fin m → ZMod 2 => F (Fin.cons 0 s))).card +
      (Finset.univ.filter (fun s : Fin m → ZMod 2 => F (Fin.cons 1 s))).card := by
  simp only [Finset.card_filter]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod 2))
      (fun ys : ZMod 2 × (Fin m → ZMod 2) => if F (Fin.cons ys.1 ys.2) then 1 else 0)
      (fun x => if F x then 1 else 0) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  exact Fin.sum_univ_two (fun y : Fin 2 =>
    ∑ s : Fin m → ZMod 2, if F (Fin.cons (y : ZMod 2) s) then 1 else 0)

/-- Weight of `a + b` where `a` vanishes everywhere equals the weight of `b`. -/
lemma wt_add_of_eval_zero {m : ℕ} {a b : MvPolynomial (Fin m) (ZMod 2)}
    (ha : ∀ s, eval s a = 0) : wt (a + b) = wt b :=
  wt_congr (fun s => by simp [ha s])

/-- In characteristic 2, if `a + b` vanishes everywhere then `a` and `b` have the same weight. -/
lemma wt_eq_of_add_eval_zero {m : ℕ} {a b : MvPolynomial (Fin m) (ZMod 2)}
    (h : ∀ s, eval s (a + b) = 0) : wt a = wt b := by
  apply wt_congr
  intro s
  have h1 := h s
  rw [eval_add] at h1
  have : eval s a = -eval s b := eq_neg_of_add_eq_zero_left h1
  rw [this, ZMod.neg_eq_self_mod_two]

theorem min_weight : ∀ (m k : ℕ) (p : MvPolynomial (Fin m) (ZMod 2)),
    p.totalDegree + k ≤ m → wt p ≠ 0 → 2 ^ k ≤ wt p := by
  intro m
  induction m with
  | zero =>
    intro k p hdeg hw
    have hk : k = 0 := by omega
    subst hk
    simpa using Nat.one_le_iff_ne_zero.mpr hw
  | succ m ih =>
    intro k p hdeg hw
    classical
    set P := finSuccEquiv (ZMod 2) m p with hP
    set a : MvPolynomial (Fin m) (ZMod 2) := P.coeff 0 with ha
    set s0 : Finset ℕ := P.support.erase 0 with hs0
    set b : MvPolynomial (Fin m) (ZMod 2) := ∑ i ∈ s0, P.coeff i with hb
    -- evaluation at the two halves of the cube
    have h0 : ∀ s, eval (Fin.cons 0 s : Fin (m + 1) → ZMod 2) p = eval s a := by
      intro s
      rw [eval_eq_eval_mv_eval', ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    have hsum : Polynomial.eval 1 P = a + b := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      simp only [one_pow, mul_one]
      by_cases h0P : (0 : ℕ) ∈ P.support
      · rw [hb, hs0, Finset.add_sum_erase _ _ h0P]
      · have hc0 : P.coeff 0 = 0 := Polynomial.notMem_support_iff.mp h0P
        rw [hb, hs0, Finset.erase_eq_of_notMem h0P, ha, hc0, zero_add]
    have h1 : ∀ s, eval (Fin.cons 1 s : Fin (m + 1) → ZMod 2) p = eval s (a + b) := by
      intro s
      rw [eval_eq_eval_mv_eval', Polynomial.eval_map, Polynomial.eval₂_at_one, hsum]
    -- degree bounds
    have hdega : a.totalDegree ≤ p.totalDegree := by
      by_cases ha0 : a = 0
      · rw [ha0, totalDegree_zero]; exact Nat.zero_le _
      · have := totalDegree_coeff_finSuccEquiv_add_le p 0 ha0
        omega
    have hterm : ∀ i ∈ s0, (P.coeff i).totalDegree + 1 ≤ p.totalDegree := by
      intro i hi
      have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
      have hsupp : i ∈ P.support := Finset.mem_of_mem_erase hi
      have hne : P.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hsupp
      have := totalDegree_coeff_finSuccEquiv_add_le p i hne
      rw [← hP] at this
      omega
    have hdegb : b = 0 ∨ b.totalDegree + 1 ≤ p.totalDegree := by
      by_cases hs : s0 = ∅
      · left; rw [hb, hs, Finset.sum_empty]
      · right
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        have hpos : 1 ≤ p.totalDegree := le_trans (Nat.le_add_left 1 _) (hterm i hi)
        have hle : b.totalDegree ≤ p.totalDegree - 1 := by
          rw [hb]
          apply totalDegree_finsetSum_le
          intro j hj
          have := hterm j hj
          omega
        omega
    have hdegab : (a + b).totalDegree ≤ p.totalDegree := by
      refine le_trans (totalDegree_add a b) (max_le hdega ?_)
      rcases hdegb with hb0 | hb1
      · rw [hb0, totalDegree_zero]; exact Nat.zero_le _
      · omega
    -- weight split
    have hsplit : wt p = wt a + wt (a + b) := by
      unfold wt
      rw [card_split (fun x => eval x p ≠ 0)]
      simp only [h0, h1]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simpa using Nat.one_le_iff_ne_zero.mpr hw
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases hA : wt a = 0
    · -- `a` vanishes everywhere: the weight sits on `a + b`, which agrees with `b`
      have hazero : ∀ s, eval s a = 0 := by
        intro s
        by_contra hs
        have : s ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 => eval x a ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        have hpos := Finset.card_pos.mpr ⟨s, this⟩
        unfold wt at hA
        omega
      have hwb : wt (a + b) = wt b := wt_add_of_eval_zero hazero
      have hbne : b ≠ 0 := by
        intro hb0
        rw [hsplit, hA, hwb, hb0, wt_zero] at hw
        exact hw rfl
      rcases hdegb with hb0 | hb1
      · exact absurd hb0 hbne
      have hwb' : wt b ≠ 0 := by rw [← hwb]; omega
      have := ih (k' + 1) b (by omega) hwb'
      omega
    · by_cases hC : wt (a + b) = 0
      · -- `a + b` vanishes everywhere: `a` agrees with `b`
        have hczero : ∀ s, eval s (a + b) = 0 := by
          intro s
          by_contra hs
          have : s ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 => eval x (a + b) ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
          have hpos := Finset.card_pos.mpr ⟨s, this⟩
          unfold wt at hC
          omega
        have hab : wt a = wt b := wt_eq_of_add_eval_zero hczero
        have hbne : b ≠ 0 := by
          intro hb0
          rw [hb0, wt_zero] at hab
          exact hA hab
        rcases hdegb with hb0 | hb1
        · exact absurd hb0 hbne
        have := ih (k' + 1) b (by omega) (by rw [← hab]; exact hA)
        omega
      · have hA' := ih k' a (by omega) hA
        have hC' := ih k' (a + b) (by omega) hC
        rw [hsplit, pow_succ]
        omega

/-- Lemma R(a), lower part: on `3n` variables a function of weight in `(0, 4^n]` has degree `≥ n`. -/
theorem card_degree_lower (n : ℕ) (p : MvPolynomial (Fin (3 * n)) (ZMod 2))
    (hw0 : wt p ≠ 0) (hw : wt p ≤ 4 ^ n)
    (q : MvPolynomial (Fin (3 * n)) (ZMod 2)) (hq : ∀ x, eval x q = eval x p) :
    n ≤ q.totalDegree := by
  by_contra hlt
  push Not at hlt
  have hwq : wt q = wt p := wt_congr hq
  have hmin := min_weight (3 * n) (2 * n + 1) q (by omega) (by rw [hwq]; exact hw0)
  rw [hwq] at hmin
  have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have : 2 ^ (2 * n + 1) ≤ 2 ^ (2 * n) := le_trans hmin (h4 ▸ hw)
  have := Nat.pow_le_pow_iff_right (by norm_num : 1 < 2) |>.mp this
  omega

/-- Lemma R(a), ratio part: if the function of `p` has a representative of total degree `≤ n + j`,
then `2^(2n - j) ≤ wt p`; together with `wt p ≤ 4^n` the weight is at most `2^j` times the
minimum weight `2^(2n - j)` of that degree. -/
theorem card_ratio (n j : ℕ) (hj : j ≤ 2 * n) (p : MvPolynomial (Fin (3 * n)) (ZMod 2))
    (hw0 : wt p ≠ 0) (hw : wt p ≤ 4 ^ n)
    (q : MvPolynomial (Fin (3 * n)) (ZMod 2)) (hq : ∀ x, eval x q = eval x p)
    (hdeg : q.totalDegree ≤ n + j) :
    2 ^ (2 * n - j) ≤ wt p ∧ wt p ≤ 2 ^ j * 2 ^ (2 * n - j) := by
  have hwq : wt q = wt p := wt_congr hq
  refine ⟨?_, ?_⟩
  · have := min_weight (3 * n) (2 * n - j) q (by omega) (by rw [hwq]; exact hw0)
    rwa [hwq] at this
  · rw [← pow_add, show j + (2 * n - j) = 2 * n by omega, pow_mul]
    simpa using hw

/-! ## Unbalanced hyperplane (Lemma U) and the split inclusion (Lemma S, set level) -/

section Hyperplane

/-- The character `F_2 → {±1}`. -/
def chi (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> decide

lemma chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chi_add, ih]

lemma sum_chi_mul (z : ZMod 2) : ∑ a : ZMod 2, chi (a * z) = if z = 0 then 2 else 0 := by
  fin_cases z <;> decide

/-- Orthogonality of the characters of `F_2^m`. -/
lemma sum_chi_dot {m : ℕ} (z : Fin m → ZMod 2) :
    ∑ l : Fin m → ZMod 2, chi (dotProduct l z) = if z = 0 then 2 ^ m else 0 := by
  have h : ∀ l : Fin m → ZMod 2, chi (dotProduct l z) = ∏ i, chi (l i * z i) := fun l => by
    unfold dotProduct; exact chi_sum _ _
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i (a : ZMod 2) => chi (a * z i))]
  simp_rw [sum_chi_mul]
  split_ifs with hz
  · subst hz; simp
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hz (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/c671380d7585/sp322/lean/SP322MinWeightCheck.lean · wm__gh_jkivilin_f57158db_1
lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a; decide

/-- Lemma U: a nonempty proper subset of `F_2^m` is split unevenly by some affine hyperplane
`{x | l·x = c}` with `l ≠ 0`: that hyperplane holds fewer than half of its points. -/
theorem unbalanced_hyperplane {m : ℕ} (S : Finset (Fin m → ZMod 2)) (hne : S.Nonempty)
    (hfull : S ≠ Finset.univ) :
    ∃ l : Fin m → ZMod 2, l ≠ 0 ∧ ∃ c : ZMod 2,
      2 * (S.filter (fun x => dotProduct l x = c)).card < S.card := by
  by_contra hcon
  push Not at hcon
  have hbal : ∀ l : Fin m → ZMod 2, l ≠ 0 → ∑ x ∈ S, chi (dotProduct l x) = 0 := by
    intro l hl
    have h0 := hcon l hl 0
    have h1 := hcon l hl 1
    have hf1 : S.filter (fun x => dotProduct l x = 1) = S.filter (fun x => ¬ dotProduct l x = 0) :=
      Finset.filter_congr (fun x _ => (zmod2_ne_zero_iff _).symm)
    have hpart := Finset.card_filter_add_card_filter_not
      (s := S) (fun x => dotProduct l x = 0)
    rw [hf1] at h1
    have hs : ∑ x ∈ S, chi (dotProduct l x) =
        ((S.filter (fun x => dotProduct l x = 0)).card : ℤ) -
          ((S.filter (fun x => ¬ dotProduct l x = 0)).card : ℤ) := by
      unfold chi
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [hs]
    omega
  obtain ⟨y, hy⟩ := hne
  -- double sum `∑_l χ(l·y) ∑_{x∈S} χ(l·x)` computed two ways
  have hA : ∑ l : Fin m → ZMod 2, chi (dotProduct l y) * ∑ x ∈ S, chi (dotProduct l x) =
      (S.card : ℤ) := by
    rw [Finset.sum_eq_single (0 : Fin m → ZMod 2)]
    · simp [chi]
    · intro l _ hl
      rw [hbal l hl, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB : ∑ l : Fin m → ZMod 2, chi (dotProduct l y) * ∑ x ∈ S, chi (dotProduct l x) =
      (2 : ℤ) ^ m := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hxy : ∀ x : Fin m → ZMod 2, ∑ l : Fin m → ZMod 2, chi (dotProduct l y) * chi (dotProduct l x)
        = if x = y then 2 ^ m else 0 := by
      intro x
      have : ∀ l : Fin m → ZMod 2, chi (dotProduct l y) * chi (dotProduct l x) =
          chi (dotProduct l (x + y)) := fun l => by
        rw [← chi_add, dotProduct_add, add_comm]
      simp_rw [this, sum_chi_dot]
      congr 1
      apply propext
      constructor
      · intro h
        funext i
        have := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply] at this
        have h2 : x i = -y i := eq_neg_of_add_eq_zero_left this
        rw [h2, ZMod.neg_eq_self_mod_two]
      · intro h
        subst h
        funext i
        simp only [Pi.add_apply, Pi.zero_apply]
        exact ZMod2_add_self (x i)
    simp_rw [hxy]
    rw [Finset.sum_ite_eq']
    simp [hy]
  have hcard : S.card = Fintype.card (Fin m → ZMod 2) := by
    have : (S.card : ℤ) = 2 ^ m := hA.symm.trans hB
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact_mod_cast this
  exact hfull (Finset.eq_univ_of_card S hcard)

/-- Lemma S (set level): with `H0 = {l·x = c}`, `e` a direction with `l·e = 1`, every point of the
support of `g` lies in `S ∩ H0`, in `(S ∩ H0) + e`, or in `H1 = {l·x ≠ c}` where `D_e g ≠ 0`. -/
theorem split_cover {m : ℕ} (g : (Fin m → ZMod 2) → ZMod 2) (l e : Fin m → ZMod 2) (c : ZMod 2)
    (he : dotProduct l e = 1) (x : Fin m → ZMod 2) (hx : g x ≠ 0) :
    (dotProduct l x = c ∧ g x ≠ 0) ∨
      (dotProduct l (x + e) = c ∧ g (x + e) ≠ 0) ∨
      (dotProduct l x ≠ c ∧ g x + g (x + e) ≠ 0) := by
  by_cases h1 : dotProduct l x = c
  · exact Or.inl ⟨h1, hx⟩
  · by_cases h2 : g (x + e) = 0
    · right; right
      exact ⟨h1, by rw [h2, add_zero]; exact hx⟩
    · right; left
      refine ⟨?_, h2⟩
      rw [dotProduct_add, he]
      have : dotProduct l x = c + 1 := by
        have := (zmod2_ne_zero_iff (dotProduct l x - c)).mp (sub_ne_zero.mpr h1)
        rw [sub_eq_iff_eq_add] at this
        rw [this, add_comm]
      rw [this, add_assoc, ZMod2_add_self, add_zero]

/-- Lemma S, weight part: the derivative part on `H1` has at most as many points as the support. -/
theorem split_weight {m : ℕ} (g : (Fin m → ZMod 2) → ZMod 2) (l e : Fin m → ZMod 2) (c : ZMod 2)
    (he : dotProduct l e = 1) :
    (Finset.univ.filter (fun x : Fin m → ZMod 2 => dotProduct l x ≠ c ∧ g x + g (x + e) ≠ 0)).card
      ≤ (Finset.univ.filter (fun x : Fin m → ZMod 2 => g x ≠ 0)).card := by
  classical
  let φ : (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun x => if g x ≠ 0 then x else x + e
  apply Finset.card_le_card_of_injOn φ
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    by_cases hg : g x ≠ 0
    · simp only [φ, hg, ne_eq, not_false_eq_true, ite_true]
    · simp only [φ, hg, ite_false]
      push Not at hg
      rw [hg, zero_add] at hx
      exact hx.2
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    have hlxe : ∀ z : Fin m → ZMod 2, dotProduct l z ≠ c → dotProduct l (z + e) = c := by
      intro z hz
      rw [dotProduct_add, he]
      have := (zmod2_ne_zero_iff (dotProduct l z - c)).mp (sub_ne_zero.mpr hz)
      rw [sub_eq_iff_eq_add] at this
      rw [this, add_comm, ← add_assoc, ZMod2_add_self, zero_add]
    by_cases hgx : g x ≠ 0 <;> by_cases hgy : g y ≠ 0 <;>
      simp only [φ, hgx, hgy, ite_true, ite_false, not_false_eq_true, ne_eq] at hxy
    · exact hxy
    · exfalso
      have : dotProduct l x = c := by rw [hxy]; exact hlxe y hy.1
      exact hx.1 this
    · exfalso
      have : dotProduct l y = c := by rw [← hxy]; exact hlxe x hx.1
      exact hy.1 this
    · exact add_right_cancel hxy

end Hyperplane

end SP322

#print axioms SP322.min_weight
#print axioms SP322.card_degree_lower
#print axioms SP322.card_ratio
#print axioms SP322.unbalanced_hyperplane
#print axioms SP322.split_cover
#print axioms SP322.split_weight

-- End of nexp-cards/rungs/c671380d7585/sp322/lean/SP322MinWeightCheck.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_f57158db
