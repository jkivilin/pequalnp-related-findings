import Mathlib

/-
  ma-advice-route/lean/Quarter.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_51875fbc.
-/

/-!
# The quarter lemma for light points

Points of the cube `{0,1}^R` are written as their supports, `Finset (Fin R)`.
`W` is a set of points all of whose "monomial parities" of degree `< h` vanish:
for every `S` with fewer than `h` elements, the number of points of `W` containing `S` is even.
(For the support of a polynomial over `ZMod 2` this is the statement `deg f ≤ R - h`.)
-/

open Finset

namespace QuarterLemma

variable {R : ℕ}

/-- Number, modulo 2, of the points of `V` that contain `S`. -/
def par (V : Finset (Finset (Fin R))) (S : Finset (Fin R)) : ZMod 2 :=
  ∑ x ∈ V, if S ⊆ x then (1 : ZMod 2) else 0

/-- All monomial parities of degree `< d` vanish on `V`. -/
def Orth (V : Finset (Finset (Fin R))) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin R), S.card < d → par V S = 0

lemma card_inter_cast (U x : Finset (Fin R)) :
    ((U ∩ x).card : ZMod 2) = ∑ u ∈ U, if u ∈ x then (1 : ZMod 2) else 0 := by
  rw [← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  rfl

lemma par_filter (V : Finset (Finset (Fin R))) (U S : Finset (Fin R)) :
    par (V.filter fun x => Even (U ∩ x).card) S
      = par V S + ∑ u ∈ U, par V (insert u S) := by
  have key : ∀ x : Finset (Fin R),
      (if Even (U ∩ x).card then (if S ⊆ x then (1 : ZMod 2) else 0) else 0)
        = (if S ⊆ x then (1 : ZMod 2) else 0)
          + ∑ u ∈ U, if insert u S ⊆ x then (1 : ZMod 2) else 0 := by
    intro x
    by_cases hS : S ⊆ x
    · have h2 : ∀ u ∈ U, (if insert u S ⊆ x then (1 : ZMod 2) else 0)
          = if u ∈ x then (1 : ZMod 2) else 0 := by
        intro u _
        simp [Finset.insert_subset_iff, hS]
      rw [Finset.sum_congr rfl h2, ← card_inter_cast]
      by_cases he : Even (U ∩ x).card
      · have h0 : ((U ∩ x).card : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.2 he
        simp [he, hS, h0]
      · have h1 : ((U ∩ x).card : ZMod 2) = 1 :=
          ZMod.natCast_eq_one_iff_odd.2 (Nat.not_even_iff_odd.1 he)
        simp only [he, hS, h1, ite_true, ite_false]
        decide
    · have h2 : ∀ u ∈ U, (if insert u S ⊆ x then (1 : ZMod 2) else 0) = 0 := by
        intro u _
        simp [Finset.insert_subset_iff, hS]
      rw [Finset.sum_congr rfl h2]
      simp [hS]
  unfold par
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun x _ => key x), Finset.sum_add_distrib,
    Finset.sum_comm]

lemma orth_filter {V : Finset (Finset (Fin R))} {d : ℕ} (hV : Orth V (d + 1))
    (U : Finset (Fin R)) : Orth (V.filter fun x => Even (U ∩ x).card) d := by
  intro S hS
  rw [par_filter, hV S (by omega), zero_add]
  refine Finset.sum_eq_zero fun u _ => hV _ ?_
  have := Finset.card_insert_le u S
  omega

/-- Averaging: some linear test supported off `I` kills at least half of a set of points
none of which lies inside `I`. -/
lemma exists_test (O : Finset (Finset (Fin R))) (I : Finset (Fin R))
    (hO : ∀ x ∈ O, ¬ x ⊆ I) :
    ∃ U : Finset (Fin R), Disjoint U I ∧
      2 * (O.filter fun x => Even (U ∩ x).card).card ≤ O.card := by
  classical
  let P : Finset (Finset (Fin R)) := (univ \ I).powerset
  let s : Finset (Fin R) → Finset (Fin R) → ℤ :=
    fun U x => if Even (U ∩ x).card then 1 else -1
  have hx : ∀ x ∈ O, ∑ U ∈ P, s U x = 0 := by
    intro x hxO
    obtain ⟨y, hyx, hyI⟩ : ∃ y, y ∈ x ∧ y ∉ I := by
      by_contra hne
      exact hO x hxO (fun y hy => by
        by_contra hyI
        exact hne ⟨y, hy, hyI⟩)
    refine Finset.sum_involution (fun U _ => if y ∈ U then U.erase y else insert y U) ?_ ?_ ?_ ?_
    · intro U _
      by_cases hyU : y ∈ U
      · have hmem : y ∈ U ∩ x := Finset.mem_inter.2 ⟨hyU, hyx⟩
        have hc : (U.erase y ∩ x).card + 1 = (U ∩ x).card := by
          rw [Finset.erase_inter, Finset.card_erase_add_one hmem]
        simp only [s, hyU, ite_true]
        by_cases he : Even (U ∩ x).card
        · have hn : ¬ Even (U.erase y ∩ x).card := by
            intro h'
            rw [← hc] at he
            exact (Nat.even_add_one.1 he) h'
          simp only [he, hn, ↓reduceIte]
          norm_num
        · have hn : Even (U.erase y ∩ x).card := by
            by_contra h'
            rw [← hc] at he
            exact he (Nat.even_add_one.2 h')
          simp only [he, hn, ↓reduceIte]
          norm_num
      · have hnm : y ∉ U ∩ x := fun h => hyU (Finset.mem_inter.1 h).1
        have hc : (insert y U ∩ x).card = (U ∩ x).card + 1 := by
          rw [Finset.insert_inter_of_mem hyx, Finset.card_insert_of_notMem hnm]
        simp only [s, hyU, ite_false]
        by_cases he : Even (U ∩ x).card
        · have hn : ¬ Even (insert y U ∩ x).card := by
            rw [hc]
            exact fun h' => (Nat.even_add_one.1 h') he
          simp only [he, hn, ↓reduceIte]
          norm_num
        · have hn : Even (insert y U ∩ x).card := by
            rw [hc]
            exact Nat.even_add_one.2 he
          simp only [he, hn, ↓reduceIte]
          norm_num
    · intro U _ _
      by_cases hyU : y ∈ U
      · simp only [hyU, ite_true]
        intro h
        have h2 := Finset.notMem_erase y U
        rw [h] at h2
        exact h2 hyU
      · simp only [hyU, ite_false]
        intro h
        exact hyU (h ▸ Finset.mem_insert_self y U)
    · intro U hU
      have hUP : U ⊆ univ \ I := Finset.mem_powerset.1 hU
      by_cases hyU : y ∈ U
      · simp only [hyU, ite_true]
        exact Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hUP)
      · simp only [hyU, ite_false]
        refine Finset.mem_powerset.2 (Finset.insert_subset ?_ hUP)
        simp [hyI]
    · intro U _
      by_cases hyU : y ∈ U
      · simp [hyU, Finset.insert_erase hyU]
      · simp [hyU, Finset.erase_insert hyU]
  have htot : ∑ U ∈ P, ∑ x ∈ O, s U x = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero hx
  have hPne : P.Nonempty := ⟨∅, Finset.mem_powerset.2 (Finset.empty_subset _)⟩
  obtain ⟨U, hUP, hUle⟩ : ∃ U ∈ P, ∑ x ∈ O, s U x ≤ 0 := by
    by_contra hcon
    have hpos := Finset.sum_pos (fun U hU => lt_of_not_ge fun hle => hcon ⟨U, hU, hle⟩) hPne
    omega
  refine ⟨U, ?_, ?_⟩
  · have hUs : U ⊆ univ \ I := Finset.mem_powerset.1 hUP
    exact Finset.disjoint_left.2 fun a haU haI => (Finset.mem_sdiff.1 (hUs haU)).2 haI
  · have hsplit : ∑ x ∈ O, s U x
        = ((O.filter fun x => Even (U ∩ x).card).card : ℤ)
          - ((O.filter fun x => ¬ Even (U ∩ x).card).card : ℤ) := by
      simp only [s]
      rw [Finset.sum_ite]
      simp
      ring
    have hcard := Finset.card_filter_add_card_filter_not (s := O) (fun x => Even (U ∩ x).card)
    omega

/-- Iterating the test: `c` tests lower the orthogonality order by `c` and divide the points
outside `I` by `2 ^ c`, keeping every point inside `I`. -/
lemma exists_tests (I : Finset (Fin R)) :
    ∀ (c d : ℕ) (W : Finset (Finset (Fin R))), Orth W (d + c) →
      ∃ V : Finset (Finset (Fin R)), V ⊆ W ∧ (W.filter fun x => x ⊆ I) ⊆ V ∧ Orth V d ∧
        2 ^ c * (V.filter fun x => ¬ x ⊆ I).card ≤ (W.filter fun x => ¬ x ⊆ I).card := by
  intro c
  induction c with
  | zero =>
    intro d W hW
    exact ⟨W, Finset.Subset.refl _, Finset.filter_subset _ _, by simpa using hW, by simp⟩
  | succ c ih =>
    intro d W hW
    have hW' : Orth W ((d + 1) + c) := by
      have he : d + (c + 1) = (d + 1) + c := by omega
      rw [he] at hW
      exact hW
    obtain ⟨V1, hV1W, hTV1, hO1, hcard1⟩ := ih (d + 1) W hW'
    obtain ⟨U, hUI, hU⟩ := exists_test (V1.filter fun x => ¬ x ⊆ I) I
      (fun x hx => (Finset.mem_filter.1 hx).2)
    refine ⟨V1.filter fun x => Even (U ∩ x).card, (Finset.filter_subset _ _).trans hV1W, ?_,
      orth_filter hO1 U, ?_⟩
    · intro x hx
      have hxI : x ⊆ I := (Finset.mem_filter.1 hx).2
      refine Finset.mem_filter.2 ⟨hTV1 hx, ?_⟩
      have hem : U ∩ x = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_right hxI hUI)
      rw [hem]
      simp
    · have hcomm : (V1.filter fun x => Even (U ∩ x).card).filter (fun x => ¬ x ⊆ I)
          = (V1.filter fun x => ¬ x ⊆ I).filter (fun x => Even (U ∩ x).card) :=
        Finset.filter_comm _ _ _
      rw [hcomm]
      calc 2 ^ (c + 1) * ((V1.filter fun x => ¬ x ⊆ I).filter fun x => Even (U ∩ x).card).card
          = 2 ^ c * (2 * ((V1.filter fun x => ¬ x ⊆ I).filter
              fun x => Even (U ∩ x).card).card) := by ring
        _ ≤ 2 ^ c * (V1.filter fun x => ¬ x ⊆ I).card := Nat.mul_le_mul_left _ hU
        _ ≤ (W.filter fun x => ¬ x ⊆ I).card := hcard1

/-- Linear algebra: points of weight `≤ j` inside a set whose monomial parities of degree `≤ 2j`
vanish number at most half of the set. -/
lemma two_mul_light_le (V Lt : Finset (Finset (Fin R))) (j : ℕ) (hLV : Lt ⊆ V)
    (hj : ∀ A ∈ Lt, A.card ≤ j) (hV : Orth V (2 * j + 1)) : 2 * Lt.card ≤ V.card := by
  classical
  let M : Matrix Lt V (ZMod 2) := fun A x => if A.1 ⊆ x.1 then 1 else 0
  have hMM : M * M.transpose = 0 := by
    ext A B
    simp only [Matrix.zero_apply, M]
    have hpar := hV (A.1 ∪ B.1) (by
      have h1 := Finset.card_union_le A.1 B.1
      have h2 := hj A.1 A.2
      have h3 := hj B.1 B.2
      omega)
    unfold par at hpar
    calc ∑ x : V, (if A.1 ⊆ x.1 then (1 : ZMod 2) else 0) * (if B.1 ⊆ x.1 then 1 else 0)
        = ∑ x ∈ V, (if A.1 ⊆ x then (1 : ZMod 2) else 0) * (if B.1 ⊆ x then 1 else 0) :=
          Finset.sum_coe_sort V
            (fun x => (if A.1 ⊆ x then (1 : ZMod 2) else 0) * (if B.1 ⊆ x then 1 else 0))
      _ = ∑ x ∈ V, if A.1 ∪ B.1 ⊆ x then (1 : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hA : A.1 ⊆ x <;> by_cases hB : B.1 ⊆ x <;>
            simp [hA, hB, Finset.union_subset_iff]
      _ = 0 := hpar
  have hind : LinearIndependent (ZMod 2) M.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hpt : ∀ A : Lt, ∑ B : Lt, g B * (if B.1 ⊆ A.1 then (1 : ZMod 2) else 0) = 0 := by
      intro A
      have h := congrFun hg ⟨A.1, hLV A.2⟩
      simpa [Matrix.row, M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    intro A
    induction' hn : A.1.card using Nat.strong_induction_on with n ih generalizing A
    have h := hpt A
    rw [Finset.sum_eq_single A] at h
    · simpa using h
    · intro B _ hBA
      by_cases hsub : B.1 ⊆ A.1
      · have hne : B.1 ≠ A.1 := fun h' => hBA (Subtype.ext h')
        have hlt : B.1.card < A.1.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
        rw [ih B.1.card (hn ▸ hlt) B rfl]
        simp
      · simp [hsub]
    · intro h'
      exact absurd (Finset.mem_univ A) h'
  have hrank : M.rank = Lt.card := by
-- github.com/jkivilin/pequalnp-related-findings · ma-advice-route/lean/Quarter.lean · wm__gh_jkivilin_51875fbc_1
    rw [hind.rank_matrix]
    simp
  have h1 := Matrix.rank_add_rank_le_card_of_mul_eq_zero hMM
  rw [Matrix.rank_transpose, hrank] at h1
  simp at h1
  omega

/-- **The quarter lemma for light points.**
`W` is a set of points of `{0,1}^R` (as supports) with at most `2 ^ k` elements, all of whose
monomial parities of degree `< h` vanish.  `T` is the section of `W` by the coordinate set `I`.
If `2 ^ (k - h + 1 + 2 j) ≤ |T| / 2`, written without subtraction or division as
`2 ^ (k + 2 + 2 j) ≤ 2 ^ h * |T|`, then at most three quarters of `T` have weight `≤ j`. -/
theorem light_points_quarter (W : Finset (Finset (Fin R))) (I : Finset (Fin R)) (h k j : ℕ)
    (hdeg : ∀ S : Finset (Fin R), S.card < h → Even (W.filter fun x => S ⊆ x).card)
    (hW : W.card ≤ 2 ^ k)
    (hT : 2 ^ (k + 2 + 2 * j) ≤ 2 ^ h * (W.filter fun x => x ⊆ I).card) :
    4 * ((W.filter fun x => x ⊆ I).filter fun x => x.card ≤ j).card
      ≤ 3 * (W.filter fun x => x ⊆ I).card := by
  classical
  set T := W.filter fun x => x ⊆ I with hTdef
  have hTW : T.card ≤ 2 ^ k := (Finset.card_le_card (Finset.filter_subset _ _)).trans hW
  -- `2 j + 2 ≤ h`
  have hpow : 2 ^ (k + 2 + 2 * j) ≤ 2 ^ (h + k) := by
    calc 2 ^ (k + 2 + 2 * j) ≤ 2 ^ h * T.card := hT
      _ ≤ 2 ^ h * 2 ^ k := Nat.mul_le_mul_left _ hTW
      _ = 2 ^ (h + k) := (pow_add 2 h k).symm
  have hexp : k + 2 + 2 * j ≤ h + k := (Nat.pow_le_pow_iff_right (by norm_num)).1 hpow
  obtain ⟨c, hc⟩ : ∃ c, h = (2 * j + 1) + c := ⟨h - (2 * j + 1), by omega⟩
  have hOrthW : Orth W ((2 * j + 1) + c) := by
    intro S hS
    unfold par
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ZMod.natCast_eq_zero_iff_even.2 (hdeg S (by omega))
  obtain ⟨V, hVW, hTV, hOV, hcardV⟩ := exists_tests I c (2 * j + 1) W hOrthW
  have hlight : 2 * (T.filter fun x => x.card ≤ j).card ≤ V.card :=
    two_mul_light_le V (T.filter fun x => x.card ≤ j) j
      ((Finset.filter_subset _ _).trans hTV) (fun A hA => (Finset.mem_filter.1 hA).2) hOV
  -- `|V| ≤ |T| + (others)`
  have hsplit := Finset.card_filter_add_card_filter_not (s := V) (fun x => x ⊆ I)
  have hin : (V.filter fun x => x ⊆ I).card ≤ T.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hVW)
  -- others: `2 * o ≤ |T|`
  set o := (V.filter fun x => ¬ x ⊆ I).card with ho
  have hoW : 2 ^ c * o ≤ 2 ^ k :=
    hcardV.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans hW)
  have hmain : 2 ^ (2 * j + 1) * 2 ^ c * (2 * o) ≤ 2 ^ (2 * j + 1) * 2 ^ c * T.card := by
    calc 2 ^ (2 * j + 1) * 2 ^ c * (2 * o) = 2 ^ (2 * j + 2) * (2 ^ c * o) := by ring
      _ ≤ 2 ^ (2 * j + 2) * 2 ^ k := Nat.mul_le_mul_left _ hoW
      _ = 2 ^ (k + 2 + 2 * j) := by ring
      _ ≤ 2 ^ h * T.card := hT
      _ = 2 ^ (2 * j + 1) * 2 ^ c * T.card := by rw [hc, pow_add]
  have h2o : 2 * o ≤ T.card :=
    Nat.le_of_mul_le_mul_left hmain (by positivity)
  omega

/-! ### From a degree bound to the parity hypothesis -/

/-- The 0/1 point with support `x`. -/
def pt (x : Finset (Fin R)) : Fin R → ZMod 2 := fun i => if i ∈ x then 1 else 0

private theorem wm__gh_jkivilin_51875fbc_1 : True := trivial

lemma prod_pt_pow (x : Finset (Fin R)) (m : Fin R →₀ ℕ) :
    ∏ i, pt x i ^ m i = if m.support ⊆ x then (1 : ZMod 2) else 0 := by
  by_cases hsub : m.support ⊆ x
  · simp only [hsub, ite_true]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : m i = 0
    · rw [hi, pow_zero]
    · have hix : i ∈ x := hsub (Finsupp.mem_support_iff.2 hi)
      simp [pt, hix]
  · simp only [hsub, ite_false]
    obtain ⟨i, him, hix⟩ := Finset.not_subset.1 hsub
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hmi : m i ≠ 0 := Finsupp.mem_support_iff.1 him
    simp [pt, hix, hmi]

lemma sum_superset_eq_zero (s : Finset (Fin R)) (hs : s.card < R) :
    ∑ x : Finset (Fin R), (if s ⊆ x then (1 : ZMod 2) else 0) = 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hIcc : (Finset.univ.filter fun x : Finset (Fin R) => s ⊆ x) = Finset.Icc s Finset.univ := by
    ext x
    simp [Finset.mem_Icc]
  rw [hIcc, Finset.card_Icc_finset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
  obtain ⟨e, he⟩ : ∃ e, R - s.card = e + 1 := ⟨R - s.card - 1, by omega⟩
  rw [he, pow_succ]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, mul_zero]

/-- Over `ZMod 2`, a polynomial in `R` variables of total degree `< R` sums to zero over the cube. -/
lemma cube_sum_eq_zero (g : MvPolynomial (Fin R) (ZMod 2)) (hg : g.totalDegree < R) :
    ∑ x : Finset (Fin R), MvPolynomial.eval (pt x) g = 0 := by
  simp_rw [MvPolynomial.eval_eq']
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [← Finset.mul_sum]
  have hcard : m.support.card < R := by
    have h1 : (m.sum fun _ e => e) ≤ g.totalDegree := MvPolynomial.le_totalDegree hm
    have h2 : m.support.card ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    omega
  simp_rw [prod_pt_pow]
  rw [sum_superset_eq_zero m.support hcard, mul_zero]

/-- The support of a polynomial of total degree `≤ R - h` has even monomial parities of degree
`< h`. -/
lemma even_card_of_totalDegree (f : MvPolynomial (Fin R) (ZMod 2)) (h : ℕ) (hh : h ≤ R)
    (hf : f.totalDegree ≤ R - h) (S : Finset (Fin R)) (hS : S.card < h) :
    Even ((Finset.univ.filter fun x : Finset (Fin R) => MvPolynomial.eval (pt x) f = 1).filter
      fun x => S ⊆ x).card := by
  classical
  have hdeg : (f * ∏ i ∈ S, MvPolynomial.X i).totalDegree < R := by
    have h1 := MvPolynomial.totalDegree_mul f (∏ i ∈ S, MvPolynomial.X i)
    have h2 : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin R) (ZMod 2))).totalDegree
        ≤ S.card := by
      refine (MvPolynomial.totalDegree_finsetProd S _).trans ?_
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_X i).le
    omega
  have hsum := cube_sum_eq_zero _ hdeg
  have hterm : ∀ x : Finset (Fin R),
      MvPolynomial.eval (pt x) (f * ∏ i ∈ S, MvPolynomial.X i)
        = if (MvPolynomial.eval (pt x) f = 1 ∧ S ⊆ x) then (1 : ZMod 2) else 0 := by
    intro x
    have hprod : ∏ i ∈ S, pt x i = if S ⊆ x then (1 : ZMod 2) else 0 := by
      by_cases hsub : S ⊆ x
      · simp only [hsub, ite_true]
        exact Finset.prod_eq_one fun i hi => by simp [pt, hsub hi]
      · simp only [hsub, ite_false]
        obtain ⟨i, hiS, hix⟩ := Finset.not_subset.1 hsub
        exact Finset.prod_eq_zero hiS (by simp [pt, hix])
    rw [map_mul, map_prod]
    simp only [MvPolynomial.eval_X, hprod]
    generalize MvPolynomial.eval (pt x) f = v
    have hv : v = 0 ∨ v = 1 := by
      revert v
      decide
    by_cases hsub : S ⊆ x
    · rcases hv with rfl | rfl <;> simp [hsub]
    · simp [hsub]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hsum
  rw [Finset.filter_filter]
  exact ZMod.natCast_eq_zero_iff_even.1 hsum

/-- **The quarter lemma for light points, polynomial form.**
`f` is a polynomial over `ZMod 2` in `R` variables of total degree `≤ R - h`; `W` is its support
(the points where it is `1`), with `|W| ≤ 2 ^ k`; `T` is the set of points of `W` that vanish off
`I`.  If `2 ^ (k + 2 + 2 j) ≤ 2 ^ h * |T|` then at most `3 |T| / 4` points of `T` have weight
`≤ j`. -/
theorem light_points_quarter_poly (f : MvPolynomial (Fin R) (ZMod 2)) (I : Finset (Fin R))
    (h k j : ℕ) (hh : h ≤ R) (hf : f.totalDegree ≤ R - h)
    (hW : (Finset.univ.filter fun x : Finset (Fin R) => MvPolynomial.eval (pt x) f = 1).card
      ≤ 2 ^ k)
    (hT : 2 ^ (k + 2 + 2 * j) ≤ 2 ^ h *
      ((Finset.univ.filter fun x : Finset (Fin R) => MvPolynomial.eval (pt x) f = 1).filter
        fun x => x ⊆ I).card) :
    4 * (((Finset.univ.filter fun x : Finset (Fin R) => MvPolynomial.eval (pt x) f = 1).filter
        fun x => x ⊆ I).filter fun x => x.card ≤ j).card
      ≤ 3 * ((Finset.univ.filter fun x : Finset (Fin R) => MvPolynomial.eval (pt x) f = 1).filter
        fun x => x ⊆ I).card :=
  light_points_quarter _ I h k j (even_card_of_totalDegree f h hh hf) hW hT

end QuarterLemma

#print axioms QuarterLemma.light_points_quarter
#print axioms QuarterLemma.light_points_quarter_poly

-- End of ma-advice-route/lean/Quarter.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_51875fbc
