import Mathlib

/-
  caxm-chlltv/CaxmSharp.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_bdaa2d30.
-/

/-! Unit 3, step 1a: every function on the Hamming ball of radius `m` is a polynomial of degree ≤ `m` there
(over F₂).  With `l = 2m + 1` the ball is the set where Majority is 0. -/
namespace SP264T

/-- Value at `x` of the multilinear polynomial with coefficient `c A` on the monomial `∏_{i ∈ A} x_i`. -/
def evalP {l : ℕ} (c : Finset (Fin l) → ZMod 2) (x : Fin l → Bool) : ZMod 2 :=
  ∑ A ∈ (Finset.univ.filter fun i => x i = true).powerset, c A

/-- The input whose set of ones is `B`. -/
def ind {l : ℕ} (B : Finset (Fin l)) : Fin l → Bool := fun i => decide (i ∈ B)

theorem supp_ind {l : ℕ} (B : Finset (Fin l)) : (Finset.univ.filter fun i => ind B i = true) = B := by
  ext i; simp [ind]

theorem ind_supp {l : ℕ} (x : Fin l → Bool) : ind (Finset.univ.filter fun i => x i = true) = x := by
  funext i; simp [ind]

theorem two_zero : (2 : ZMod 2) = 0 := by decide

/-- Möbius inversion over F₂ on the subsets of `T`. -/
theorem mobius {l : ℕ} (g : Finset (Fin l) → ZMod 2) (T : Finset (Fin l)) :
    ∑ A ∈ T.powerset, ∑ B ∈ A.powerset, g B = g T := by
  have hswap : ∑ A ∈ T.powerset, ∑ B ∈ A.powerset, g B = ∑ B ∈ T.powerset, ∑ _A ∈ Finset.Icc B T, g B := by
    apply Finset.sum_comm'
    intro A B
    simp only [Finset.mem_powerset, Finset.mem_Icc]
    constructor
    · rintro ⟨hA, hB⟩; exact ⟨⟨hB, hA⟩, hB.trans hA⟩
    · rintro ⟨⟨hB, hA⟩, _⟩; exact ⟨hA, hB⟩
  rw [hswap, Finset.sum_eq_single T]
  · simp
  · intro B hB hne
    have hsub : B ⊆ T := Finset.mem_powerset.mp hB
    have hlt : B.card < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    rw [Finset.sum_const, Finset.card_Icc_finset hsub, nsmul_eq_mul]
    obtain ⟨k, hk⟩ : ∃ k, T.card - B.card = k + 1 := ⟨T.card - B.card - 1, by omega⟩
    rw [hk, Nat.cast_pow, pow_succ]
    simp [two_zero]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl T)) h

theorem interp_low {l : ℕ} (m : ℕ) (f : (Fin l → Bool) → ZMod 2) :
    ∃ c : Finset (Fin l) → ZMod 2, (∀ A, m < A.card → c A = 0) ∧
      ∀ x, (Finset.univ.filter fun i => x i = true).card ≤ m → evalP c x = f x := by
  refine ⟨fun A => if A.card ≤ m then ∑ B ∈ A.powerset, f (ind B) else 0, ?_, ?_⟩
  · intro A hA
    simp [Nat.not_le.mpr hA]
  · intro x hx
    unfold evalP
    have h1 : ∑ A ∈ (Finset.univ.filter fun i => x i = true).powerset,
          (if A.card ≤ m then ∑ B ∈ A.powerset, f (ind B) else 0)
        = ∑ A ∈ (Finset.univ.filter fun i => x i = true).powerset, ∑ B ∈ A.powerset, f (ind B) := by
      apply Finset.sum_congr rfl
      intro A hA
      have : A.card ≤ m := (Finset.card_le_card (Finset.mem_powerset.mp hA)).trans hx
      simp [this]
    rw [h1, mobius (fun B => f (ind B)), ind_supp]

/-- Substituting `1 + x_i` for every `x_i` keeps the degree: the coefficients of the new polynomial. -/
def shiftC {l : ℕ} (c : Finset (Fin l) → ZMod 2) (B : Finset (Fin l)) : ZMod 2 :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin l) => B ⊆ A), c A

theorem shiftC_deg {l : ℕ} (m : ℕ) (c : Finset (Fin l) → ZMod 2) (hc : ∀ A, m < A.card → c A = 0)
    (B : Finset (Fin l)) (hB : m < B.card) : shiftC c B = 0 := by
  unfold shiftC
  apply Finset.sum_eq_zero
  intro A hA
  exact hc A (lt_of_lt_of_le hB (Finset.card_le_card (Finset.mem_filter.mp hA).2))

theorem evalP_shiftC {l : ℕ} (c : Finset (Fin l) → ZMod 2) (x : Fin l → Bool) :
    evalP (shiftC c) x = evalP c (fun i => !x i) := by
  have hZ : (Finset.univ.filter fun i : Fin l => (!x i) = true)
      = Finset.univ.filter fun i : Fin l => x i = false := by
    apply Finset.filter_congr; intro i _; simp
  unfold evalP shiftC
  rw [hZ]
  have hswap : ∑ B ∈ (Finset.univ.filter fun i => x i = true).powerset,
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin l) => B ⊆ A), c A
      = ∑ A ∈ (Finset.univ : Finset (Finset (Fin l))),
          ∑ _B ∈ (A ∩ Finset.univ.filter fun i => x i = true).powerset, c A := by
    apply Finset.sum_comm'
    intro B A
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_inter_iff]
    tauto
  rw [hswap]
  have hterm : ∀ A : Finset (Fin l),
      ∑ _B ∈ (A ∩ Finset.univ.filter fun i => x i = true).powerset, c A
        = if A ⊆ (Finset.univ.filter fun i => x i = false) then c A else 0 := by
    intro A
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    by_cases hA : A ⊆ (Finset.univ.filter fun i => x i = false)
    · have hempty : A ∩ (Finset.univ.filter fun i => x i = true) = ∅ := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hi hxi
        have := (Finset.mem_filter.mp (hA hi)).2
        rw [hxi] at this
        exact Bool.noConfusion this
      rw [hempty]; simp only [hA, ite_true]; simp
    · have hne : (A ∩ Finset.univ.filter fun i => x i = true).Nonempty := by
        by_contra hcon
        apply hA
        intro i hi
        rw [Finset.not_nonempty_iff_eq_empty] at hcon
        have hni : i ∉ A ∩ Finset.univ.filter fun i => x i = true := by rw [hcon]; simp
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hni
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := hni hi
        cases hx : x i with
        | false => rfl
        | true => exact absurd hx h1
      have hpos := hne.card_pos
      obtain ⟨k, hk⟩ : ∃ k, (A ∩ Finset.univ.filter fun i => x i = true).card = k + 1 :=
        ⟨(A ∩ Finset.univ.filter fun i => x i = true).card - 1, by omega⟩
      rw [hk, Nat.cast_pow, pow_succ]; simp only [hA, ite_false]
      simp [two_zero]
  rw [Finset.sum_congr rfl (fun A _ => hterm A), Finset.sum_ite, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext A
  simp [Finset.mem_powerset]

theorem interp_high {l : ℕ} (m : ℕ) (f : (Fin l → Bool) → ZMod 2) :
    ∃ c : Finset (Fin l) → ZMod 2, (∀ A, m < A.card → c A = 0) ∧
      ∀ x, l ≤ (Finset.univ.filter fun i => x i = true).card + m → evalP c x = f x := by
  obtain ⟨c, hc, hval⟩ := interp_low m (fun y => f (fun i => !y i))
  refine ⟨shiftC c, shiftC_deg m c hc, ?_⟩
  intro x hx
  rw [evalP_shiftC, hval]
  · simp
  · have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin l)))
      (fun i => x i = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
    have h2 : (Finset.univ.filter fun i : Fin l => (!x i) = true)
        = Finset.univ.filter fun i : Fin l => x i = false := by
      apply Finset.filter_congr; intro i _; simp
    rw [h2]; omega

/-- Majority of `l` bits: more than half are `true`. -/
def maj {l : ℕ} (b : Fin l → Bool) : Bool :=
  decide (l < 2 * (Finset.univ.filter fun j => b j = true).card)

/-- Majority on `2m + 1` bits is versatile over F₂: every function is `q` where Majority is 0 and `q'` where it
is 1, for two polynomials of degree ≤ `m` (so `f = q + Maj·(q' - q)`). -/
theorem maj_versatile (m : ℕ) (f : (Fin (2 * m + 1) → Bool) → ZMod 2) :
    ∃ c0 c1 : Finset (Fin (2 * m + 1)) → ZMod 2,
      (∀ A, m < A.card → c0 A = 0) ∧ (∀ A, m < A.card → c1 A = 0) ∧
      ∀ x, f x = if maj x = true then evalP c1 x else evalP c0 x := by
  obtain ⟨c0, h0, v0⟩ := interp_low m f
  obtain ⟨c1, h1, v1⟩ := interp_high m f
  refine ⟨c0, c1, h0, h1, ?_⟩
  intro x
  by_cases hx : 2 * m + 1 < 2 * (Finset.univ.filter fun j => x j = true).card
  · have : maj x = true := by simp [maj, hx]
    simp only [this, ite_true]
    exact (v1 x (by omega)).symm
  · have : maj x = false := by simp [maj, hx]
    simp only [this, Bool.false_eq_true, ite_false]
    exact (v0 x (by omega)).symm


/-! Counting lemmas (also in Count.lean and Binom.lean). -/

/-- If the functions on `E` are all restrictions of F₂-combinations of a family indexed by `J`, then
`|E| ≤ |J|`. -/
theorem card_le_of_span {α J : Type} [Fintype J] [DecidableEq J] [DecidableEq α] (E : Finset α) (b : J → α → ZMod 2)
    (h : ∀ a : α → ZMod 2, ∃ t : J → ZMod 2, ∀ x ∈ E, a x = ∑ j, t j * b j x) :
    E.card ≤ Fintype.card J := by
  have hsurj : Function.Surjective
      (fun (t : J → ZMod 2) (x : ↥E) => ∑ j, t j * b j x.val) := by
    intro a'
    obtain ⟨t, ht⟩ := h (fun x => if hx : x ∈ E then a' ⟨x, hx⟩ else 0)
    refine ⟨t, ?_⟩
    funext x
    have := ht x.val x.property
    simp only [x.property, dite_true] at this
    exact this.symm
  have hcard := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hcard

/-- The sign of a bit: `-1` for `true`, `1` for `false`. -/
def sg (b : Bool) : ℤ := if b then -1 else 1

/-- From agreement bounds for `g` and for its negation to a bound on the signed sum. -/
theorem corr_of_agree {α : Type} [Fintype α] (g H : α → Bool) (M D : ℤ)
    (hcard : (Fintype.card α : ℤ) = 2 * M)
    (h1 : ((Finset.univ.filter fun x => g x = H x).card : ℤ) ≤ M + D)
    (h2 : ((Finset.univ.filter fun x => ¬ g x = H x).card : ℤ) ≤ M + D) :
    |∑ x, sg (g x) * sg (H x)| ≤ 2 * D := by
  have hsum : ∑ x, sg (g x) * sg (H x)
      = ((Finset.univ.filter fun x => g x = H x).card : ℤ)
        - ((Finset.univ.filter fun x => ¬ g x = H x).card : ℤ) := by
    have hpt : ∀ x, sg (g x) * sg (H x) = (if g x = H x then (1 : ℤ) else 0) - (if ¬ g x = H x then 1 else 0) := by
      intro x; cases g x <;> cases H x <;> simp [sg]
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (fun x => g x = H x)
  rw [Finset.card_univ] at htot
  have htot' : ((Finset.univ.filter fun x => g x = H x).card : ℤ)
      + ((Finset.univ.filter fun x => ¬ g x = H x).card : ℤ) = 2 * M := by
    rw [← hcard]; exact_mod_cast htot
  rw [hsum, abs_le]
  constructor <;> linarith

theorem choose_ratio (m : ℕ) :
    (2 * m + 2 + 1).choose (m + 1) * (m + 2) = 2 * (2 * m + 3) * (2 * m + 1).choose m := by
  have h1 : (2 * m + 2 + 1) * (2 * m + 2).choose m = (2 * m + 2 + 1).choose (m + 1) * (m + 1) :=
    Nat.add_one_mul_choose_eq (2 * m + 2) m
  have h2 : (2 * m + 1).choose m * (2 * m + 1 + 1) = (2 * m + 1 + 1).choose m * (2 * m + 1 + 1 - m) :=
    Nat.choose_mul_succ_eq (2 * m + 1) m
  have e : 2 * m + 1 + 1 - m = m + 2 := by omega
  rw [e] at h2
  have h2' : (2 * m + 1).choose m * (2 * m + 2) = (2 * m + 2).choose m * (m + 2) := h2
  apply Nat.eq_of_mul_eq_mul_right (show 0 < m + 1 by omega)
  calc (2 * m + 2 + 1).choose (m + 1) * (m + 2) * (m + 1)
      = ((2 * m + 2 + 1).choose (m + 1) * (m + 1)) * (m + 2) := by ring
    _ = ((2 * m + 2 + 1) * (2 * m + 2).choose m) * (m + 2) := by rw [← h1]
    _ = (2 * m + 3) * ((2 * m + 2).choose m * (m + 2)) := by ring
    _ = (2 * m + 3) * ((2 * m + 1).choose m * (2 * m + 2)) := by rw [← h2']
    _ = 2 * (2 * m + 3) * (2 * m + 1).choose m * (m + 1) := by ring

theorem central_strong (m : ℕ) : (2 * m + 1).choose m ^ 2 * (2 * m + 3) ≤ 4 ^ (2 * m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hC : (2 * (m + 1) + 1).choose (m + 1) = (2 * m + 2 + 1).choose (m + 1) := rfl
    rw [hC]
    have key : (2 * m + 2 + 1).choose (m + 1) ^ 2 * (2 * m + 5) * (m + 2) ^ 2
        ≤ 4 ^ (2 * m + 3) * (m + 2) ^ 2 := by
      calc (2 * m + 2 + 1).choose (m + 1) ^ 2 * (2 * m + 5) * (m + 2) ^ 2
          = ((2 * m + 2 + 1).choose (m + 1) * (m + 2)) ^ 2 * (2 * m + 5) := by ring
        _ = (2 * (2 * m + 3) * (2 * m + 1).choose m) ^ 2 * (2 * m + 5) := by rw [choose_ratio m]
        _ = ((2 * m + 1).choose m ^ 2 * (2 * m + 3)) * (4 * (2 * m + 3) * (2 * m + 5)) := by ring
        _ ≤ 4 ^ (2 * m + 1) * (4 * (2 * m + 3) * (2 * m + 5)) := Nat.mul_le_mul_right _ ih
        _ ≤ 4 ^ (2 * m + 1) * (16 * (m + 2) ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = 4 ^ (2 * m + 3) * (m + 2) ^ 2 := by ring
    have h5 : (2 * (m + 1) + 3) = 2 * m + 5 := by ring
    have h3 : (2 * (m + 1) + 1) = 2 * m + 3 := by ring
    rw [h5, h3]
    exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- `C(2m+1, m)² · (2m+1) ≤ 4^(2m+1)`. -/
theorem central (m : ℕ) : (2 * m + 1).choose m ^ 2 * (2 * m + 1) ≤ 4 ^ (2 * m + 1) :=
  le_trans (Nat.mul_le_mul_left _ (by omega)) (central_strong m)

/-! Unit 3, core part 1: basis functions on `k` blocks and multiplication by one variable. -/

/-- The set of ones of a block. -/
def ones {l : ℕ} (y : Fin l → Bool) : Finset (Fin l) := Finset.univ.filter fun a => y a = true
-- github.com/jkivilin/pequalnp-related-findings · caxm-chlltv/CaxmSharp.lean · wm__gh_jkivilin_bdaa2d30_1

/-- The monomial `∏_{a ∈ B} y_a` on one block. -/
def bm {l : ℕ} (B : Finset (Fin l)) (y : Fin l → Bool) : ZMod 2 := if B ⊆ ones y then 1 else 0

/-- The product of the block monomials of all blocks except `i`. -/
def rest {k l : ℕ} (i : Fin k) (A : Fin k → Finset (Fin l)) (x : Fin k → Fin l → Bool) : ZMod 2 :=
  ∏ i' ∈ (Finset.univ : Finset (Fin k)).erase i, bm (A i') (x i')

/-- The product of the majorities of the blocks in `S`, as an element of F₂. -/
def hS {k l : ℕ} (S : Finset (Fin k)) (x : Fin k → Fin l → Bool) : ZMod 2 :=
  if ∀ i ∈ S, maj (x i) = true then 1 else 0

/-- The basis function `x^A h_S`. -/
def T {k l : ℕ} (A : Fin k → Finset (Fin l)) (S : Finset (Fin k)) (x : Fin k → Fin l → Bool) : ZMod 2 :=
  (∏ i, bm (A i) (x i)) * hS S x

private theorem wm__gh_jkivilin_bdaa2d30_1 : True := trivial

theorem T_split {k l : ℕ} (i : Fin k) (A : Fin k → Finset (Fin l)) (S : Finset (Fin k))
    (x : Fin k → Fin l → Bool) : T A S x = bm (A i) (x i) * rest i A x * hS S x := by
  unfold T rest
  rw [Finset.mul_prod_erase Finset.univ (fun i' => bm (A i') (x i')) (Finset.mem_univ i)]

theorem rest_update {k l : ℕ} (i : Fin k) (A : Fin k → Finset (Fin l)) (B : Finset (Fin l))
    (x : Fin k → Fin l → Bool) : rest i (Function.update A i B) x = rest i A x := by
  unfold rest
  apply Finset.prod_congr rfl
  intro i' hi'
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]

theorem T_update {k l : ℕ} (i : Fin k) (A : Fin k → Finset (Fin l)) (B : Finset (Fin l))
    (S : Finset (Fin k)) (x : Fin k → Fin l → Bool) :
    T (Function.update A i B) S x = bm B (x i) * rest i A x * hS S x := by
  rw [T_split i, rest_update, Function.update_self]

theorem hS_insert {k l : ℕ} (i : Fin k) (S : Finset (Fin k)) (x : Fin k → Fin l → Bool) :
    hS (insert i S) x = (if maj (x i) = true then (1 : ZMod 2) else 0) * hS S x := by
  unfold hS
  by_cases h1 : maj (x i) = true <;> by_cases h2 : ∀ i' ∈ S, maj (x i') = true <;>
    simp [h1, h2]

theorem mem_ones {l : ℕ} (e : Fin l) (y : Fin l → Bool) : e ∈ ones y ↔ y e = true := by
  simp [ones]

theorem bm_insert {l : ℕ} (e : Fin l) (B : Finset (Fin l)) (y : Fin l → Bool) :
    (if y e = true then (1 : ZMod 2) else 0) * bm B y = bm (insert e B) y := by
  unfold bm
  by_cases h1 : y e = true <;> by_cases h2 : B ⊆ ones y <;>
    simp [Finset.insert_subset_iff, mem_ones, h1, h2]

theorem evalP_eq_sum {l : ℕ} (c : Finset (Fin l) → ZMod 2) (y : Fin l → Bool) :
    evalP c y = ∑ A' : Finset (Fin l), c A' * bm A' y := by
  unfold evalP bm
  have h : ∀ A' : Finset (Fin l), c A' * (if A' ⊆ ones y then (1 : ZMod 2) else 0)
      = if A' ⊆ ones y then c A' else 0 := by
    intro A'; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun A' _ => h A'), ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext A'
  rw [Finset.mem_powerset, Finset.mem_filter]
  simp [ones]

/-- Basis reduction in block `i`: for any `B`, the function `T (A with block i := B) S` is a combination of
basis functions whose block `i` has degree ≤ `m`, with `h_i` possibly added. -/
theorem reduce {k m : ℕ} (i : Fin k) (A : Fin k → Finset (Fin (2 * m + 1))) (B : Finset (Fin (2 * m + 1)))
    (S : Finset (Fin k)) :
    T (Function.update A i B) S ∈ Submodule.span (ZMod 2)
      {f | ∃ (A' : Finset (Fin (2 * m + 1))) (S' : Finset (Fin k)), A'.card ≤ m ∧ (S' = S ∨ S' = insert i S) ∧
        f = T (Function.update A i A') S'} := by
  obtain ⟨c0, c1, h0, h1, hval⟩ := maj_versatile m (fun y => bm B y)
  have hfun : T (Function.update A i B) S
      = ∑ A' : Finset (Fin (2 * m + 1)), (c0 A' • T (Function.update A i A') S
          + (c0 A' + c1 A') • T (Function.update A i A') (insert i S)) := by
    funext x
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ A' : Finset (Fin (2 * m + 1)),
        c0 A' * T (Function.update A i A') S x + (c0 A' + c1 A') * T (Function.update A i A') (insert i S) x
          = ((if maj (x i) = true then c1 A' else c0 A') * bm A' (x i)) * (rest i A x * hS S x) := by
      intro A'
      rw [T_update, T_update, hS_insert]
      have h2 := CharTwo.add_self_eq_zero (c0 A')
      by_cases hm : maj (x i) = true
      · simp only [hm, ite_true]
        linear_combination (bm A' (x i) * rest i A x * hS S x) * h2
      · simp only [hm, Bool.false_eq_true, ite_false]
        ring
    rw [Finset.sum_congr rfl (fun A' _ => hterm A'), ← Finset.sum_mul, T_update, hval (x i)]
    have hsum : (∑ A' : Finset (Fin (2 * m + 1)), (if maj (x i) = true then c1 A' else c0 A') * bm A' (x i))
        = if maj (x i) = true then evalP c1 (x i) else evalP c0 (x i) := by
      by_cases hm : maj (x i) = true
      · simp only [hm, ite_true]; exact (evalP_eq_sum c1 (x i)).symm
      · simp only [hm, Bool.false_eq_true, ite_false]; exact (evalP_eq_sum c0 (x i)).symm
    rw [hsum]; ring
  rw [hfun]
  apply Submodule.sum_mem
  intro A' _
  by_cases hA' : A'.card ≤ m
  · apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A', S, hA', Or.inl rfl, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A', insert i S, hA', Or.inr rfl, rfl⟩)
  · have e0 := h0 A' (by omega)
    have e1 := h1 A' (by omega)
    rw [e0, e1]; simp

/-- Multiplying a basis function by the variable `e` of block `i` adds `e` to block `i`. -/
theorem var_mul_T {k l : ℕ} (i : Fin k) (e : Fin l) (A : Fin k → Finset (Fin l)) (S : Finset (Fin k)) :
    (fun x : Fin k → Fin l → Bool => (if x i e = true then (1 : ZMod 2) else 0) * T A S x)
      = T (Function.update A i (insert e (A i))) S := by
  funext x
  rw [T_update, T_split i, ← bm_insert]; ring

/-! Unit 3, core part 2: weights, the one-variable step with bookkeeping, multiplication by a monomial. -/

/-- The weight of one block of x-degree `a`: twice the degree, minus `2d + 1` when the block is high. -/
def wb (m d : ℕ) (a : ℕ) : ℤ := 2 * (a : ℤ) - (if m < a + 2 * d then (2 * (d : ℤ) + 1) else 0)

/-- The weight of a monomial index. -/
def wt (m d : ℕ) {k l : ℕ} (A : Fin k → Finset (Fin l)) : ℤ := ∑ i, wb m d (A i).card

def Valid (m : ℕ) {k l : ℕ} (A : Fin k → Finset (Fin l)) : Prop := ∀ i, (A i).card ≤ m

/-- `A'` has the same high blocks as `A`. -/
def SameSt (m d : ℕ) {k l : ℕ} (A A' : Fin k → Finset (Fin l)) : Prop :=
  ∀ i, (m < (A' i).card + 2 * d ↔ m < (A i).card + 2 * d)

/-- One multiplication by a variable of block `i`, followed by basis reduction if needed. -/
def Step (m : ℕ) {k l : ℕ} (i : Fin k) (A : Fin k → Finset (Fin l)) (S : Finset (Fin k))
    (A' : Fin k → Finset (Fin l)) (S' : Finset (Fin k)) : Prop :=
  Valid m A' ∧ (∀ i', i' ≠ i → A' i' = A i') ∧
    ((S' = S ∧ (A i).card ≤ (A' i).card ∧ (A' i).card ≤ (A i).card + 1) ∨
      ((A i).card = m ∧ (S' = S ∨ S' = insert i S)))

theorem wt_diff (m d : ℕ) {k l : ℕ} (i : Fin k) (A A' : Fin k → Finset (Fin l))
    (h : ∀ i', i' ≠ i → A' i' = A i') :
    wt m d A' = wt m d A + (wb m d (A' i).card - wb m d (A i).card) := by
  unfold wt
  rw [← Finset.add_sum_erase Finset.univ (fun i => wb m d (A' i).card) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun i => wb m d (A i).card) (Finset.mem_univ i)]
  have e : ∑ i' ∈ (Finset.univ : Finset (Fin k)).erase i, wb m d (A' i').card
      = ∑ i' ∈ (Finset.univ : Finset (Fin k)).erase i, wb m d (A i').card :=
    Finset.sum_congr rfl (fun i' hi' => by rw [h i' (Finset.ne_of_mem_erase hi')])
  rw [e]; ring

theorem stepW (m d : ℕ) {k l : ℕ} (i : Fin k) (A A' : Fin k → Finset (Fin l)) (S S' : Finset (Fin k))
    (hA : Valid m A) (hs : Step m i A S A' S') :
    wt m d A' ≤ wt m d A + 2 ∧ (SameSt m d A A' ∨ wt m d A' + (2 * (d : ℤ) + 1) ≤ wt m d A + 2) := by
  obtain ⟨hV, hoff, hcase⟩ := hs
  have ha := hA i
  have ha' := hV i
  rw [wt_diff m d i A A' hoff]
  have key : wb m d (A' i).card - wb m d (A i).card ≤ 2 ∧
      ((m < (A' i).card + 2 * d ↔ m < (A i).card + 2 * d) ∨
        wb m d (A' i).card - wb m d (A i).card + (2 * (d : ℤ) + 1) ≤ 2) := by
    unfold wb
    rcases hcase with ⟨_, h1, h2⟩ | ⟨h1, _⟩
    · split_ifs with p q <;> refine ⟨by push_cast; omega, ?_⟩ <;>
        first | (left; omega) | (right; push_cast; omega)
    · split_ifs with p q <;> refine ⟨by push_cast; omega, ?_⟩ <;>
        first | (left; omega) | (right; push_cast; omega)
  refine ⟨by linarith [key.1], ?_⟩
  rcases key.2 with hst | hw
  · left
    intro i'
    by_cases hi : i' = i
    · subst hi; exact hst
    · rw [hoff i' hi]
  · right; linarith

/-- The paper's Lemma 3.7 in span form. -/
theorem onevar {k m : ℕ} (i : Fin k) (e : Fin (2 * m + 1)) (A : Fin k → Finset (Fin (2 * m + 1)))
    (S : Finset (Fin k)) (hA : Valid m A) :
    (fun x : Fin k → Fin (2 * m + 1) → Bool => (if x i e = true then (1 : ZMod 2) else 0) * T A S x)
      ∈ Submodule.span (ZMod 2) {f | ∃ A' S', Step m i A S A' S' ∧ f = T A' S'} := by
  rw [var_mul_T]
  have hc : (insert e (A i)).card ≤ (A i).card + 1 := Finset.card_insert_le _ _
  have hc2 : (A i).card ≤ (insert e (A i)).card := Finset.card_le_card (Finset.subset_insert _ _)
  by_cases hB : (insert e (A i)).card ≤ m
  · apply Submodule.subset_span
    refine ⟨Function.update A i (insert e (A i)), S, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro i'
      by_cases hi : i' = i
      · subst hi; rw [Function.update_self]; exact hB
      · rw [Function.update_of_ne hi]; exact hA i'
    · intro i' hi; rw [Function.update_of_ne hi]
    · left; rw [Function.update_self]; exact ⟨rfl, hc2, hc⟩
  · refine Submodule.span_mono ?_ (reduce i A (insert e (A i)) S)
    rintro f ⟨A', S', hA', hS', rfl⟩
    refine ⟨Function.update A i A', S', ⟨?_, ?_, ?_⟩, rfl⟩
    · intro i'
      by_cases hi : i' = i
      · subst hi; rw [Function.update_self]; exact hA'
      · rw [Function.update_of_ne hi]; exact hA i'
    · intro i' hi; rw [Function.update_of_ne hi]
    · right; exact ⟨by have := hA i; omega, hS'⟩

/-- Multiplication by a fixed function maps a span into a span if it does so on the generators. -/
theorem mul_span {X : Type} (z : X → ZMod 2) (G G' : Set (X → ZMod 2))
    (h : ∀ g ∈ G, (fun x => z x * g x) ∈ Submodule.span (ZMod 2) G')
    (f : X → ZMod 2) (hf : f ∈ Submodule.span (ZMod 2) G) :
    (fun x => z x * f x) ∈ Submodule.span (ZMod 2) G' := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero =>
    have e : (fun x => z x * (0 : X → ZMod 2) x) = 0 := by funext x; simp
    rw [e]; exact Submodule.zero_mem _
  | add f1 f2 _ _ h1 h2 =>
    have e : (fun x => z x * (f1 + f2) x) = (fun x => z x * f1 x) + (fun x => z x * f2 x) := by
      funext x; simp [mul_add]
    rw [e]; exact Submodule.add_mem _ h1 h2
  | smul a f1 _ h1 =>
    have e : (fun x => z x * (a • f1) x) = a • (fun x => z x * f1 x) := by
      funext x; simp [mul_left_comm]
    rw [e]; exact Submodule.smul_mem _ a h1

/-- State after multiplying `T A S` by `s` variables, for a low block `j ∉ S`. -/
def Inv (m d : ℕ) {k l : ℕ} (j : Fin k) (A : Fin k → Finset (Fin l)) (s : ℕ)
    (A' : Fin k → Finset (Fin l)) (S' : Finset (Fin k)) : Prop :=
  Valid m A' ∧ j ∉ S' ∧ (A' j).card ≤ (A j).card + s ∧
    ((SameSt m d A A' ∧ wt m d A' ≤ wt m d A + 2 * (s : ℤ)) ∨
      wt m d A' + (2 * (d : ℤ) + 1) ≤ wt m d A + 2 * (s : ℤ))

theorem inv_step (m d : ℕ) {k l : ℕ} (j i : Fin k) (A A' A'' : Fin k → Finset (Fin l)) (s : ℕ)
    (S' S'' : Finset (Fin k)) (hlow : (A j).card + 2 * d ≤ m) (hs : s < d)
    (hinv : Inv m d j A s A' S') (hstep : Step m i A' S' A'' S'') : Inv m d j A (s + 1) A'' S'' := by
  obtain ⟨hV, hj, hcard, hw⟩ := hinv
  have hW := stepW m d i A' A'' S' S'' hV hstep
  obtain ⟨hV'', hoff, hcase⟩ := hstep
  have hnot : i = j → (A' i).card ≠ m := by
    intro hij; subst hij; omega
  refine ⟨hV'', ?_, ?_, ?_⟩
  · rcases hcase with ⟨h1, _, _⟩ | ⟨h1, h2⟩
    · rw [h1]; exact hj
    · have hij : i ≠ j := fun hij => hnot hij h1
      rcases h2 with h2 | h2
      · rw [h2]; exact hj
      · rw [h2, Finset.mem_insert, not_or]; exact ⟨fun h => hij h.symm, hj⟩
  · by_cases hij : i = j
    · subst hij
      rcases hcase with ⟨_, _, h3⟩ | ⟨h1, _⟩
      · omega
      · exact absurd h1 (hnot rfl)
    · rw [hoff j (fun h => hij h.symm)]; omega
  · obtain ⟨hW1, hW2⟩ := hW
    rcases hw with ⟨hst, hw1⟩ | hw2
    · rcases hW2 with hst2 | hdrop
      · left
        refine ⟨fun i' => (hst2 i').trans (hst i'), ?_⟩
        push_cast; linarith
      · right; push_cast; linarith
    · right; push_cast; linarith

/-- The value of the variable `v = (block, position)`. -/
-- github.com/jkivilin/pequalnp-related-findings · caxm-chlltv/CaxmSharp.lean · wm__gh_jkivilin_bdaa2d30_2
def zf {k l : ℕ} (v : Fin k × Fin l) (x : Fin k → Fin l → Bool) : ZMod 2 :=
  if x v.1 v.2 = true then 1 else 0

/-- The monomial on the set of variables `M`. -/
def mon {k l : ℕ} (M : Finset (Fin k × Fin l)) (x : Fin k → Fin l → Bool) : ZMod 2 := ∏ v ∈ M, zf v x

/-- Multiplying `T A S` by a monomial of degree `≤ d`, for a low block `j ∉ S`. -/
theorem monomial_mul {k m : ℕ} (d : ℕ) (j : Fin k) (A : Fin k → Finset (Fin (2 * m + 1)))
    (S : Finset (Fin k)) (hA : Valid m A) (hj : j ∉ S) (hlow : (A j).card + 2 * d ≤ m)
    (M : Finset (Fin k × Fin (2 * m + 1))) :
    M.card ≤ d → (fun x => mon M x * T A S x)
      ∈ Submodule.span (ZMod 2) {f | ∃ A' S', Inv m d j A M.card A' S' ∧ f = T A' S'} := by
  induction M using Finset.induction_on with
  | empty =>
    intro _
    have e : (fun x => mon (∅ : Finset (Fin k × Fin (2 * m + 1))) x * T A S x) = T A S := by
      funext x; simp [mon]
    rw [e]
    apply Submodule.subset_span
    refine ⟨A, S, ⟨hA, hj, by simp, Or.inl ⟨fun i => Iff.rfl, by simp⟩⟩, rfl⟩
  | insert v M hv ih =>
    intro hcard
    rw [Finset.card_insert_of_notMem hv] at hcard ⊢
    have ih' := ih (by omega)
    have e : (fun x => mon (insert v M) x * T A S x)
        = fun x => zf v x * (mon M x * T A S x) := by
      funext x; unfold mon; rw [Finset.prod_insert hv]; ring
    rw [e]
    apply mul_span (zf v) _ _ _ _ ih'
    rintro g ⟨A', S', hinv, rfl⟩
    refine Submodule.span_mono ?_ (onevar v.1 v.2 A' S' hinv.1)
    rintro f ⟨A'', S'', hstep, rfl⟩
    exact ⟨A'', S'', inv_step m d j v.1 A A' A'' M.card S' S'' hlow (by omega) hinv hstep, rfl⟩

/-! Unit 3, core part 3: the agreement-set interpolation lemma (the paper's Lemma 3.6). -/

/-- The majority of block `i` as an element of F₂. -/
def mj {k l : ℕ} (i : Fin k) (x : Fin k → Fin l → Bool) : ZMod 2 := if maj (x i) = true then 1 else 0

private theorem wm__gh_jkivilin_bdaa2d30_2 : True := trivial

theorem T_insert {k l : ℕ} (i : Fin k) (A : Fin k → Finset (Fin l)) (S : Finset (Fin k))
    (x : Fin k → Fin l → Bool) : T A (insert i S) x = mj i x * T A S x := by
  unfold T mj; rw [hS_insert]; ring

/-- The low blocks of `A`. -/
def Low (m d : ℕ) {k l : ℕ} (A : Fin k → Finset (Fin l)) : Finset (Fin k) :=
  Finset.univ.filter fun i => (A i).card + 2 * d ≤ m

/-- `x^A h_S` is allowed: `S` avoids the first low block of `A` (no condition if there is none). -/
def Allowed (m d : ℕ) {k l : ℕ} (A : Fin k → Finset (Fin l)) (S : Finset (Fin k)) : Prop :=
  ∀ j : Fin k, (Low m d A).min = (j : WithTop (Fin k)) → j ∉ S

theorem low_same (m d : ℕ) {k l : ℕ} (A A' : Fin k → Finset (Fin l)) (h : SameSt m d A A') :
    Low m d A' = Low m d A := by
  ext i
  simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and]
  have := h i
  omega

def FinP (m d : ℕ) {k l : ℕ} (j : Fin k) (A A' : Fin k → Finset (Fin l)) (S' : Finset (Fin k)) : Prop :=
  Valid m A' ∧ j ∉ S' ∧ (SameSt m d A A' ∨ wt m d A' < wt m d A)

/-- The paper's Corollary 3.8 with the claim that `h_j` does not reappear, in span form. -/
theorem poly_mul {k m : ℕ} (d : ℕ) (j : Fin k) (A : Fin k → Finset (Fin (2 * m + 1)))
    (S : Finset (Fin k)) (hA : Valid m A) (hj : j ∉ S) (hlow : (A j).card + 2 * d ≤ m)
    (c : Finset (Fin k × Fin (2 * m + 1)) → ZMod 2) (hc : ∀ M, d < M.card → c M = 0) :
    (fun x => (∑ M, c M * mon M x) * T A S x)
      ∈ Submodule.span (ZMod 2) {f | ∃ A' S', FinP m d j A A' S' ∧ f = T A' S'} := by
  have e : (fun x => (∑ M, c M * mon M x) * T A S x) = ∑ M, c M • (fun x => mon M x * T A S x) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun M _ => by ring)
  rw [e]
  apply Submodule.sum_mem
  intro M _
  by_cases hM : M.card ≤ d
  · apply Submodule.smul_mem
    refine Submodule.span_mono ?_ (monomial_mul d j A S hA hj hlow M hM)
    rintro f ⟨A', S', ⟨hV, hj', _, hw⟩, rfl⟩
    refine ⟨A', S', ⟨hV, hj', ?_⟩, rfl⟩
    rcases hw with ⟨hst, _⟩ | hw
    · exact Or.inl hst
    · right
      have : (M.card : ℤ) ≤ d := by exact_mod_cast hM
      linarith
  · rw [hc M (by omega)]; simp

/-- The span of the allowed basis functions. -/
def RSpan (m d k : ℕ) : Submodule (ZMod 2) ((Fin k → Fin (2 * m + 1) → Bool) → ZMod 2) :=
  Submodule.span (ZMod 2) {f | ∃ A S, Valid m A ∧ Allowed m d A S ∧ f = T A S}

/-- `f` agrees with a combination of allowed basis functions wherever `P` equals the XOR of the majorities. -/
def AgreeR (m d : ℕ) {k : ℕ} (P f : (Fin k → Fin (2 * m + 1) → Bool) → ZMod 2) : Prop :=
  ∃ r ∈ RSpan m d k, ∀ x, P x = ∑ i, mj i x → f x = r x

theorem agree_span (m d : ℕ) {k : ℕ} (P : (Fin k → Fin (2 * m + 1) → Bool) → ZMod 2)
    (G : Set ((Fin k → Fin (2 * m + 1) → Bool) → ZMod 2)) (hG : ∀ g ∈ G, AgreeR m d P g)
    (f : (Fin k → Fin (2 * m + 1) → Bool) → ZMod 2) (hf : f ∈ Submodule.span (ZMod 2) G) :
    AgreeR m d P f := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hG g hg
  | zero => exact ⟨0, Submodule.zero_mem _, fun x _ => rfl⟩
  | add f1 f2 _ _ h1 h2 =>
    obtain ⟨r1, hr1, e1⟩ := h1
    obtain ⟨r2, hr2, e2⟩ := h2
    exact ⟨r1 + r2, Submodule.add_mem _ hr1 hr2, fun x hx => by
      simp only [Pi.add_apply]; rw [e1 x hx, e2 x hx]⟩
  | smul a f1 _ h1 =>
    obtain ⟨r1, hr1, e1⟩ := h1
    exact ⟨a • r1, Submodule.smul_mem _ a hr1, fun x hx => by
      simp only [Pi.smul_apply]; rw [e1 x hx]⟩

theorem wt_lower (m d : ℕ) {k l : ℕ} (A : Fin k → Finset (Fin l)) :
    -((2 * (d : ℤ) + 1) * k) ≤ wt m d A := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin k)), -(2 * (d : ℤ) + 1) ≤ wb m d (A i).card := by
    intro i _
    have h0 : (0 : ℤ) ≤ ((A i).card : ℤ) := Int.natCast_nonneg _
    unfold wb
    split_ifs <;> linarith
  have h2 := Finset.card_nsmul_le_sum Finset.univ _ _ h
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  unfold wt
  nlinarith

/-- Lemma 3.6 for basis functions, by strong induction on the weight. -/
theorem lemma36_T {k m : ℕ} (d : ℕ) (P : (Fin k → Fin (2 * m + 1) → Bool) → ZMod 2)
    (c : Finset (Fin k × Fin (2 * m + 1)) → ZMod 2) (hc : ∀ M, d < M.card → c M = 0)
    (hP : ∀ x, P x = ∑ M, c M * mon M x) :
    ∀ n : ℕ, ∀ (A : Fin k → Finset (Fin (2 * m + 1))) (S : Finset (Fin k)), Valid m A →
      wt m d A + (2 * (d : ℤ) + 1) * k < n → AgreeR m d P (T A S) := by
  intro n
  induction n with
  | zero =>
    intro A S _ h
    exfalso
    have := wt_lower m d A
    push_cast at h
    linarith
  | succ n ih =>
    intro A S hA hn
    by_cases hal : Allowed m d A S
    · exact ⟨T A S, Submodule.subset_span ⟨A, S, hA, hal, rfl⟩, fun x _ => rfl⟩
    · unfold Allowed at hal
      push_neg at hal
      obtain ⟨j, hmin, hjS⟩ := hal
      have hjlow : (A j).card + 2 * d ≤ m := by
        have := Finset.mem_of_min hmin
        simpa [Low] using this
      have hS : insert j (S.erase j) = S := Finset.insert_erase hjS
      have hj0 : j ∉ S.erase j := Finset.notMem_erase j S
      have h1 : AgreeR m d P (fun x => P x * T A (S.erase j) x) := by
        have hmem := poly_mul d j A (S.erase j) hA hj0 hjlow c hc
        have e : (fun x => P x * T A (S.erase j) x)
            = fun x => (∑ M, c M * mon M x) * T A (S.erase j) x := by funext x; rw [hP x]
        rw [e]
        apply agree_span m d P _ _ _ hmem
        rintro g ⟨A', S', ⟨hV, hj', hcase⟩, rfl⟩
        rcases hcase with hst | hlt
        · refine ⟨T A' S', Submodule.subset_span ⟨A', S', hV, ?_, rfl⟩, fun x _ => rfl⟩
          intro j' hj'min
          rw [low_same m d A A' hst, hmin] at hj'min
          have hjj : j = j' := WithTop.coe_injective hj'min
          rw [← hjj]; exact hj'
        · exact ih A' S' hV (by push_cast at hn; linarith)
      obtain ⟨r1, hr1, e1⟩ := h1
      refine ⟨r1 + ∑ i ∈ (Finset.univ : Finset (Fin k)).erase j, T A (insert i (S.erase j)), ?_, ?_⟩
      · apply Submodule.add_mem _ hr1
        apply Submodule.sum_mem
        intro i hi
        apply Submodule.subset_span
        refine ⟨A, _, hA, ?_, rfl⟩
        intro j' hj'min
        rw [hmin] at hj'min
        have hjj : j = j' := WithTop.coe_injective hj'min
        rw [← hjj, Finset.mem_insert, not_or]
        exact ⟨fun h => (Finset.ne_of_mem_erase hi) h.symm, hj0⟩
      · intro x hx
        have hmj : mj j x = P x + ∑ i ∈ (Finset.univ : Finset (Fin k)).erase j, mj i x := by
          rw [hx, ← Finset.add_sum_erase Finset.univ (fun i => mj i x) (Finset.mem_univ j)]
          have h2 := CharTwo.add_self_eq_zero (∑ i ∈ (Finset.univ : Finset (Fin k)).erase j, mj i x)
          linear_combination (-1 : ZMod 2) * h2
        have hT : T A S x = mj j x * T A (S.erase j) x := by rw [← T_insert, hS]
        have e1' : P x * T A (S.erase j) x = r1 x := e1 x hx
        rw [hT, hmj, add_mul, Finset.sum_mul]
        simp only [Pi.add_apply, Finset.sum_apply]
        rw [e1']
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [T_insert]

/-! Unit 3, core part 4: every function is a combination of valid basis functions; Lemma 3.6 in general. -/

/-- The set of variables that are `true` in `x`. -/
def suppV {k l : ℕ} (x : Fin k → Fin l → Bool) : Finset (Fin k × Fin l) :=
  Finset.univ.filter fun v => x v.1 v.2 = true

theorem mem_suppV {k l : ℕ} (x : Fin k → Fin l → Bool) (v : Fin k × Fin l) :
    v ∈ suppV x ↔ x v.1 v.2 = true := by simp [suppV]

theorem mon_eq {k l : ℕ} (M : Finset (Fin k × Fin l)) (x : Fin k → Fin l → Bool) :
    mon M x = if M ⊆ suppV x then 1 else 0 := by
  induction M using Finset.induction_on with
  | empty => simp [mon]
  | insert v M hv ih =>
    unfold mon at ih ⊢
    rw [Finset.prod_insert hv, ih]
    by_cases h1 : x v.1 v.2 = true <;> by_cases h2 : M ⊆ suppV x <;>
      simp [zf, Finset.insert_subset_iff, mem_suppV, h1, h2]

/-- The input whose set of `true` variables is `B`. -/
def indV {k l : ℕ} (B : Finset (Fin k × Fin l)) : Fin k → Fin l → Bool := fun i a => decide ((i, a) ∈ B)

theorem indV_suppV {k l : ℕ} (x : Fin k → Fin l → Bool) : indV (suppV x) = x := by
  funext i a; simp [indV, mem_suppV]

theorem mobiusV {V : Type} [DecidableEq V] (g : Finset V → ZMod 2) (T : Finset V) :
    ∑ A ∈ T.powerset, ∑ B ∈ A.powerset, g B = g T := by
  have hswap : ∑ A ∈ T.powerset, ∑ B ∈ A.powerset, g B = ∑ B ∈ T.powerset, ∑ _A ∈ Finset.Icc B T, g B := by
    apply Finset.sum_comm'
    intro A B
    simp only [Finset.mem_powerset, Finset.mem_Icc]
    constructor
    · rintro ⟨hA, hB⟩; exact ⟨⟨hB, hA⟩, hB.trans hA⟩
    · rintro ⟨⟨hB, hA⟩, _⟩; exact ⟨hA, hB⟩
  rw [hswap, Finset.sum_eq_single T]
  · simp
  · intro B hB hne
    have hsub : B ⊆ T := Finset.mem_powerset.mp hB
    have hlt : B.card < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    rw [Finset.sum_const, Finset.card_Icc_finset hsub, nsmul_eq_mul]
    obtain ⟨r, hr⟩ : ∃ r, T.card - B.card = r + 1 := ⟨T.card - B.card - 1, by omega⟩
    rw [hr, Nat.cast_pow, pow_succ]
    simp [two_zero]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl T)) h

/-- The algebraic normal form of `f`: coefficient on the set of variables `M`. -/
def anf {k l : ℕ} (f : (Fin k → Fin l → Bool) → ZMod 2) (M : Finset (Fin k × Fin l)) : ZMod 2 :=
  ∑ B ∈ M.powerset, f (indV B)

theorem all_poly {k l : ℕ} (f : (Fin k → Fin l → Bool) → ZMod 2) (x : Fin k → Fin l → Bool) :
    f x = ∑ M, anf f M * mon M x := by
  have h : ∀ M : Finset (Fin k × Fin l), anf f M * mon M x = if M ⊆ suppV x then anf f M else 0 := by
    intro M; rw [mon_eq]; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun M _ => h M), ← Finset.sum_filter]
  have hset : (Finset.univ.filter fun M : Finset (Fin k × Fin l) => M ⊆ suppV x) = (suppV x).powerset := by
    ext M; rw [Finset.mem_filter, Finset.mem_powerset]; simp
  rw [hset]
  unfold anf
  rw [mobiusV (fun B => f (indV B)), indV_suppV]
-- github.com/jkivilin/pequalnp-related-findings · caxm-chlltv/CaxmSharp.lean · wm__gh_jkivilin_bdaa2d30_3

private theorem wm__gh_jkivilin_bdaa2d30_3 : True := trivial

theorem mon_mul_valid {k m : ℕ} (A : Fin k → Finset (Fin (2 * m + 1))) (S : Finset (Fin k))
    (hA : Valid m A) (M : Finset (Fin k × Fin (2 * m + 1))) :
    (fun x => mon M x * T A S x) ∈ Submodule.span (ZMod 2) {f | ∃ A' S', Valid m A' ∧ f = T A' S'} := by
  induction M using Finset.induction_on with
  | empty =>
    have e : (fun x => mon (∅ : Finset (Fin k × Fin (2 * m + 1))) x * T A S x) = T A S := by
      funext x; simp [mon]
    rw [e]
    exact Submodule.subset_span ⟨A, S, hA, rfl⟩
  | insert v M hv ih =>
    have e : (fun x => mon (insert v M) x * T A S x)
        = fun x => zf v x * (mon M x * T A S x) := by
      funext x; unfold mon; rw [Finset.prod_insert hv]; ring
    rw [e]
    apply mul_span (zf v) _ _ _ _ ih
    rintro g ⟨A', S', hV, rfl⟩
    refine Submodule.span_mono ?_ (onevar v.1 v.2 A' S' hV)
    rintro f ⟨A'', S'', hstep, rfl⟩
    exact ⟨A'', S'', hstep.1, rfl⟩

theorem T_empty {k l : ℕ} (x : Fin k → Fin l → Bool) :
    T (fun _ => (∅ : Finset (Fin l))) (∅ : Finset (Fin k)) x = 1 := by
  simp [T, bm, hS]

/-- The paper's Lemma 3.6: every function agrees on the agreement set with a combination of allowed basis
functions. -/
theorem lemma36 {k m : ℕ} (d : ℕ) (P : (Fin k → Fin (2 * m + 1) → Bool) → ZMod 2)
    (c : Finset (Fin k × Fin (2 * m + 1)) → ZMod 2) (hc : ∀ M, d < M.card → c M = 0)
    (hP : ∀ x, P x = ∑ M, c M * mon M x) (a : (Fin k → Fin (2 * m + 1) → Bool) → ZMod 2) :
    AgreeR m d P a := by
  have hspan : a ∈ Submodule.span (ZMod 2)
      {f | ∃ (A' : Fin k → Finset (Fin (2 * m + 1))) (S' : Finset (Fin k)), Valid m A' ∧ f = T A' S'} := by
    have e : a = ∑ M, anf a M • (fun x => mon M x * T (fun _ => (∅ : Finset (Fin (2 * m + 1)))) ∅ x) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, T_empty, mul_one]
      exact all_poly a x
    rw [e]
    apply Submodule.sum_mem
    intro M _
    apply Submodule.smul_mem
    exact mon_mul_valid _ _ (fun i => by simp) M
  apply agree_span m d P _ _ _ hspan
  rintro g ⟨A', S', hV, rfl⟩
  apply lemma36_T d P c hc hP ((wt m d A' + (2 * (d : ℤ) + 1) * k).toNat + 1) A' S' hV
  have := Int.self_le_toNat (wt m d A' + (2 * (d : ℤ) + 1) * k)
  push_cast
  linarith

/-- The agreement set has at most as many points as there are allowed basis functions. -/
theorem agree_card_le {k m : ℕ} (d : ℕ) (P : (Fin k → Fin (2 * m + 1) → Bool) → ZMod 2)
    (c : Finset (Fin k × Fin (2 * m + 1)) → ZMod 2) (hc : ∀ M, d < M.card → c M = 0)
    (hP : ∀ x, P x = ∑ M, c M * mon M x)
    (J : Finset ((Fin k → Finset (Fin (2 * m + 1))) × Finset (Fin k)))
    (hJ : ∀ A S, Valid m A → Allowed m d A S → (A, S) ∈ J) :
    (Finset.univ.filter fun x : Fin k → Fin (2 * m + 1) → Bool => P x = ∑ i, mj i x).card ≤ J.card := by
  classical
  have h := card_le_of_span (Finset.univ.filter fun x : Fin k → Fin (2 * m + 1) → Bool => P x = ∑ i, mj i x)
    (fun p : ↥J => T p.val.1 p.val.2) ?_
  · simpa using h
  · intro a
    obtain ⟨r, hr, hagree⟩ := lemma36 d P c hc hP a
    have hr' : r ∈ Submodule.span (ZMod 2) (Set.range fun p : ↥J => T p.val.1 p.val.2) := by
      refine Submodule.span_mono ?_ hr
      rintro f ⟨A, S, hV, hal, rfl⟩
      exact ⟨⟨(A, S), hJ A S hV hal⟩, rfl⟩
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hr'
    refine ⟨t, ?_⟩
    intro x hx
    rw [hagree x (Finset.mem_filter.mp hx).2, ← ht]
    simp

/-! Unit 3, core part 5: counting the allowed basis functions. -/

/-- Block index sets of degree ≤ `m`. -/
def smallB (m : ℕ) : Finset (Finset (Fin (2 * m + 1))) := Finset.univ.filter fun B => B.card ≤ m

/-- High block index sets: degree in `(m - 2d, m]`. -/
def highB (m d : ℕ) : Finset (Finset (Fin (2 * m + 1))) :=
  Finset.univ.filter fun B => B.card ≤ m ∧ m < B.card + 2 * d

theorem smallB_card (m : ℕ) : (smallB m).card * 2 = 2 ^ (2 * m + 1) := by
  have hbij : (smallB m).card
      = (Finset.univ.filter fun B : Finset (Fin (2 * m + 1)) => ¬ B.card ≤ m).card := by
    refine Finset.card_bij' (fun B _ => Bᶜ) (fun B _ => Bᶜ) (hi := ?_) (hj := ?_) (left_inv := ?_)
      (right_inv := ?_)
    · intro B hB
      have h1 := (Finset.mem_filter.mp hB).2
      have h2 := Finset.card_compl B
      rw [Fintype.card_fin] at h2
      have h3 := Finset.card_le_univ B
      rw [Fintype.card_fin] at h3
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩
    · intro B hB
      have h1 := (Finset.mem_filter.mp hB).2
      have h2 := Finset.card_compl B
      rw [Fintype.card_fin] at h2
      unfold smallB
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩
    · intro B _; exact compl_compl B
    · intro B _; exact compl_compl B
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin (2 * m + 1)))))
    (fun B => B.card ≤ m)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at htot
  unfold smallB at hbij ⊢
  omega

theorem highB_card (m d : ℕ) : (highB m d).card ≤ 2 * d * (2 * m + 1).choose m := by
  have hsub : highB m d ⊆ ((Finset.range (m + 1)).filter fun r => m < r + 2 * d).biUnion
      (fun r => Finset.powersetCard r (Finset.univ : Finset (Fin (2 * m + 1)))) := by
    intro B hB
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hB).2
    rw [Finset.mem_biUnion]
    exact ⟨B.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  have hR : ((Finset.range (m + 1)).filter fun r => m < r + 2 * d).card ≤ 2 * d := by
    have hs : ((Finset.range (m + 1)).filter fun r => m < r + 2 * d) ⊆ Finset.Ico (m + 1 - 2 * d) (m + 1) := by
      intro r hr
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
      rw [Finset.mem_range] at h1
      rw [Finset.mem_Ico]; omega
    have := Finset.card_le_card hs
    rw [Nat.card_Ico] at this
    omega
  calc (highB m d).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ (Finset.range (m + 1)).filter fun r => m < r + 2 * d,
          (Finset.powersetCard r (Finset.univ : Finset (Fin (2 * m + 1)))).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ (Finset.range (m + 1)).filter fun r => m < r + 2 * d, (2 * m + 1).choose m := by
        apply Finset.sum_le_sum
        intro r _
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        have := Nat.choose_le_middle r (2 * m + 1)
        have e : (2 * m + 1) / 2 = m := by omega
        rw [e] at this; exact this
    _ = ((Finset.range (m + 1)).filter fun r => m < r + 2 * d).card * (2 * m + 1).choose m := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * d * (2 * m + 1).choose m := Nat.mul_le_mul_right _ hR

/-- The number of `S` allowed for a given `A`, doubled. -/
theorem allowed_count (m d : ℕ) {k : ℕ}
    (A : Fin k → Finset (Fin (2 * m + 1))) [DecidablePred fun S : Finset (Fin k) => Allowed m d A S] :
    2 * (Finset.univ.filter fun S : Finset (Fin k) => Allowed m d A S).card
      = 2 ^ k + (if Low m d A = ∅ then 2 ^ k else 0) := by
  by_cases hL : Low m d A = ∅
  · have hall : (Finset.univ.filter fun S : Finset (Fin k) => Allowed m d A S) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro S _ j hj
      rw [hL] at hj
      exact absurd hj (by simp)
    rw [hall, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    simp only [hL, ite_true]; ring
  · obtain ⟨j, hj⟩ := Finset.min_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hL)
    have hset : (Finset.univ.filter fun S : Finset (Fin k) => Allowed m d A S)
        = ((Finset.univ : Finset (Fin k)).erase j).powerset := by
      ext S
      rw [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨_, hal⟩
        intro i hi
        rw [Finset.mem_erase]
        exact ⟨fun h => hal j hj (h ▸ hi), Finset.mem_univ _⟩
      · intro hS
        refine ⟨Finset.mem_univ _, ?_⟩
        intro j' hj'
        rw [hj] at hj'
        have hjj : j = j' := WithTop.coe_injective hj'
        rw [← hjj]
        intro hmem
        exact (Finset.mem_erase.mp (hS hmem)).1 rfl
    have hk : 0 < k := j.pos
    rw [hset, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
    simp only [hL, ite_false, add_zero]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ, mul_comm]

/-! Unit 3, core part 6: the agreement bound and the correlation bound on `k` blocks. -/

theorem agree_bound {k m : ℕ} (d : ℕ) (P : (Fin k → Fin (2 * m + 1) → Bool) → ZMod 2)
    (c : Finset (Fin k × Fin (2 * m + 1)) → ZMod 2) (hc : ∀ M, d < M.card → c M = 0)
    (hP : ∀ x, P x = ∑ M, c M * mon M x) :
    2 * (Finset.univ.filter fun x : Fin k → Fin (2 * m + 1) → Bool => P x = ∑ i, mj i x).card
      ≤ 2 ^ (k * (2 * m + 1)) + 2 ^ k * (highB m d).card ^ k := by
  classical
  have hle := agree_card_le d P c hc hP
    (((Fintype.piFinset fun _ : Fin k => smallB m) ×ˢ (Finset.univ : Finset (Finset (Fin k)))).filter
      fun p => Allowed m d p.1 p.2)
    (by
      intro A S hV hal
      rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨⟨fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV i⟩, Finset.mem_univ _⟩, hal⟩)
  have hJ : 2 * (((Fintype.piFinset fun _ : Fin k => smallB m) ×ˢ
        (Finset.univ : Finset (Finset (Fin k)))).filter fun p => Allowed m d p.1 p.2).card
      = 2 ^ (k * (2 * m + 1)) + 2 ^ k * (highB m d).card ^ k := by
    have h1 : (((Fintype.piFinset fun _ : Fin k => smallB m) ×ˢ
          (Finset.univ : Finset (Finset (Fin k)))).filter fun p => Allowed m d p.1 p.2).card
        = ∑ A ∈ Fintype.piFinset fun _ : Fin k => smallB m,
            (Finset.univ.filter fun S : Finset (Fin k) => Allowed m d A S).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl (fun A _ => (Finset.card_filter _ _).symm)
    rw [h1, Finset.mul_sum, Finset.sum_congr rfl (fun A _ => allowed_count m d A), Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hpi : (Fintype.piFinset fun _ : Fin k => smallB m).card = (smallB m).card ^ k := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hhigh : ((Fintype.piFinset fun _ : Fin k => smallB m).filter fun A => Low m d A = ∅)
        = Fintype.piFinset fun _ : Fin k => highB m d := by
      ext A
      rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
      unfold Low smallB highB
      rw [Finset.filter_eq_empty_iff]
      constructor
      · rintro ⟨h1, h2⟩ i
        have a1 := (Finset.mem_filter.mp (h1 i)).2
        have a2 := h2 (Finset.mem_univ i)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a1, by omega⟩
      · intro h
        refine ⟨fun i => ?_, fun i _ => ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp (h i)).2).1⟩
        · have := ((Finset.mem_filter.mp (h i)).2).2; omega
    have hpi2 : (Fintype.piFinset fun _ : Fin k => highB m d).card = (highB m d).card ^ k := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hhigh, hpi, hpi2]
    have hs := smallB_card m
    have e : (smallB m).card ^ k * 2 ^ k = 2 ^ (k * (2 * m + 1)) := by
      rw [← mul_pow, hs, ← pow_mul, mul_comm]
    rw [e]; ring
  omega

/-- From doubled agreement bounds for `g` and its negation to a bound on the signed sum. -/
theorem corr2 {α : Type} [Fintype α] (g H : α → Bool) (D : ℕ)
    (h1 : 2 * (Finset.univ.filter fun x => g x = H x).card ≤ Fintype.card α + D)
    (h2 : 2 * (Finset.univ.filter fun x => ¬ g x = H x).card ≤ Fintype.card α + D) :
    |∑ x, sg (g x) * sg (H x)| ≤ (D : ℤ) := by
  have hsum : ∑ x, sg (g x) * sg (H x)
      = ((Finset.univ.filter fun x => g x = H x).card : ℤ)
        - ((Finset.univ.filter fun x => ¬ g x = H x).card : ℤ) := by
    have hpt : ∀ x, sg (g x) * sg (H x) = (if g x = H x then (1 : ℤ) else 0) - (if ¬ g x = H x then 1 else 0) := by
      intro x; cases g x <;> cases H x <;> simp [sg]
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (fun x => g x = H x)
  rw [Finset.card_univ] at htot
  rw [hsum, abs_le]
  constructor <;> omega

/-- The XOR of the block majorities. -/
def xorMaj {k l : ℕ} (x : Fin k → Fin l → Bool) : Bool := decide ((∑ i, mj i x) = 1)

/-- The correlation bound on `k` blocks of `2m + 1` bits: for `g` whose algebraic normal form has degree ≤ `d`,
`|Σ_x (-1)^(g(x) + XOR of majorities)| ≤ (2N)^k`, with `N` the number of high block index sets. -/
theorem corr_blocks {k m : ℕ} (d : ℕ) (g : (Fin k → Fin (2 * m + 1) → Bool) → Bool)
-- github.com/jkivilin/pequalnp-related-findings · caxm-chlltv/CaxmSharp.lean · wm__gh_jkivilin_bdaa2d30_4
    (hdeg : ∀ M : Finset (Fin k × Fin (2 * m + 1)), d < M.card →
      anf (fun x => if g x = true then (1 : ZMod 2) else 0) M = 0) :
    |∑ x, sg (g x) * sg (xorMaj x)| ≤ ((2 ^ k * (highB m d).card ^ k : ℕ) : ℤ) := by
  have hcardX : Fintype.card (Fin k → Fin (2 * m + 1) → Bool) = 2 ^ (k * (2 * m + 1)) := by
    simp [← pow_mul, mul_comm]
  have b1 := agree_bound d (fun x => if g x = true then (1 : ZMod 2) else 0)
    (anf (fun x => if g x = true then (1 : ZMod 2) else 0)) hdeg
    (fun x => all_poly (fun x => if g x = true then (1 : ZMod 2) else 0) x)
  have b2 := agree_bound d (fun x => (if g x = true then (1 : ZMod 2) else 0) + 1)
    (fun M => anf (fun x => if g x = true then (1 : ZMod 2) else 0) M + if M = ∅ then 1 else 0)
    (by
      intro M hM
      have hne : M ≠ ∅ := by
        intro h; rw [h] at hM; simp at hM
      rw [hdeg M hM]; simp [hne])
    (by
      intro x
      have h0 : ∀ M : Finset (Fin k × Fin (2 * m + 1)),
          (anf (fun x => if g x = true then (1 : ZMod 2) else 0) M + if M = ∅ then 1 else 0) * mon M x
            = anf (fun x => if g x = true then (1 : ZMod 2) else 0) M * mon M x
              + (if M = ∅ then mon M x else 0) := by
        intro M; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun M _ => h0 M), Finset.sum_add_distrib, ← all_poly]
      simp [mon])
  have e1 : (Finset.univ.filter fun x : Fin k → Fin (2 * m + 1) → Bool => g x = xorMaj x)
      = Finset.univ.filter fun x => (if g x = true then (1 : ZMod 2) else 0) = ∑ i, mj i x := by
    apply Finset.filter_congr
    intro x _
    unfold xorMaj
    generalize (∑ i, mj i x) = v
    cases g x <;> revert v <;> decide
  have e2 : (Finset.univ.filter fun x : Fin k → Fin (2 * m + 1) → Bool => ¬ g x = xorMaj x)
      = Finset.univ.filter fun x => (if g x = true then (1 : ZMod 2) else 0) + 1 = ∑ i, mj i x := by
    apply Finset.filter_congr
    intro x _
    unfold xorMaj
    generalize (∑ i, mj i x) = v
    cases g x <;> revert v <;> decide
  apply corr2
  · rw [e1, hcardX]; exact b1
  · rw [e2, hcardX]; exact b2

/-! Unit 3, core part 7: the numeric form `(4d/√l)^k`, squared. -/

theorem nat_bound (k l d C : ℕ) (h : C ^ 2 * l ≤ 4 ^ l) :
    ((4 * d * C) ^ k) ^ 2 * l ^ k ≤ (4 * d) ^ (2 * k) * 4 ^ (k * l) := by
  calc ((4 * d * C) ^ k) ^ 2 * l ^ k = (4 * d) ^ (2 * k) * (C ^ 2 * l) ^ k := by
        rw [mul_pow, mul_pow (C ^ 2), mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
    _ ≤ (4 * d) ^ (2 * k) * (4 ^ l) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)
    _ = (4 * d) ^ (2 * k) * 4 ^ (k * l) := by rw [← pow_mul, mul_comm l k]

/-- Theorem 1 of arXiv 2609.28839v2 over F₂ on exactly `k` blocks of `2m + 1` bits, in squared form:
`corr ≤ (4d/√l)^k`. -/
theorem corr_blocks_sq {k m : ℕ} (d : ℕ) (g : (Fin k → Fin (2 * m + 1) → Bool) → Bool)
    (hdeg : ∀ M : Finset (Fin k × Fin (2 * m + 1)), d < M.card →
      anf (fun x => if g x = true then (1 : ZMod 2) else 0) M = 0) :
    (∑ x, sg (g x) * sg (xorMaj x)) ^ 2 * ((2 * m + 1 : ℕ) : ℤ) ^ k
      ≤ (4 * (d : ℤ)) ^ (2 * k) * 4 ^ (k * (2 * m + 1)) := by
  have h1 := corr_blocks d g hdeg
  have hN := highB_card m d
  have h2 : 2 ^ k * (highB m d).card ^ k ≤ (4 * d * (2 * m + 1).choose m) ^ k := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    nlinarith
  have h3 : |∑ x, sg (g x) * sg (xorMaj x)| ≤ (((4 * d * (2 * m + 1).choose m) ^ k : ℕ) : ℤ) :=
    le_trans h1 (by exact_mod_cast h2)
  have h4 : (∑ x, sg (g x) * sg (xorMaj x)) ^ 2 ≤ ((((4 * d * (2 * m + 1).choose m) ^ k : ℕ) : ℤ)) ^ 2 :=
    sq_le_sq' (by linarith [(abs_le.mp h3).1]) (abs_le.mp h3).2
  have h5 := nat_bound k (2 * m + 1) d ((2 * m + 1).choose m) (central m)
  have h6 : ((((4 * d * (2 * m + 1).choose m) ^ k : ℕ) : ℤ)) ^ 2 * ((2 * m + 1 : ℕ) : ℤ) ^ k
      ≤ (4 * (d : ℤ)) ^ (2 * k) * 4 ^ (k * (2 * m + 1)) := by exact_mod_cast h5
  calc (∑ x, sg (g x) * sg (xorMaj x)) ^ 2 * ((2 * m + 1 : ℕ) : ℤ) ^ k
      ≤ ((((4 * d * (2 * m + 1).choose m) ^ k : ℕ) : ℤ)) ^ 2 * ((2 * m + 1 : ℕ) : ℤ) ^ k :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ ≤ _ := h6

/-! Unit 3, core part 8: the bound from any coefficient representation, and polynomials on a general
variable set. -/

theorem corr_blocks_c {k m : ℕ} (d : ℕ) (g : (Fin k → Fin (2 * m + 1) → Bool) → Bool)
    (c : Finset (Fin k × Fin (2 * m + 1)) → ZMod 2) (hc : ∀ M, d < M.card → c M = 0)
    (hP : ∀ x, (if g x = true then (1 : ZMod 2) else 0) = ∑ M, c M * mon M x) :
    |∑ x, sg (g x) * sg (xorMaj x)| ≤ ((2 ^ k * (highB m d).card ^ k : ℕ) : ℤ) := by
  have hcardX : Fintype.card (Fin k → Fin (2 * m + 1) → Bool) = 2 ^ (k * (2 * m + 1)) := by
    simp [← pow_mul, mul_comm]
  have b1 := agree_bound d (fun x => if g x = true then (1 : ZMod 2) else 0) c hc hP
  have b2 := agree_bound d (fun x => (if g x = true then (1 : ZMod 2) else 0) + 1)
    (fun M => c M + if M = ∅ then 1 else 0)
    (by
      intro M hM
      have hne : M ≠ ∅ := by
        intro h; rw [h] at hM; simp at hM
      rw [hc M hM]; simp [hne])
    (by
      intro x
      have h0 : ∀ M : Finset (Fin k × Fin (2 * m + 1)),
          (c M + if M = ∅ then 1 else 0) * mon M x = c M * mon M x + (if M = ∅ then mon M x else 0) := by
        intro M; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun M _ => h0 M), Finset.sum_add_distrib, ← hP x]
      simp [mon])
  have e1 : (Finset.univ.filter fun x : Fin k → Fin (2 * m + 1) → Bool => g x = xorMaj x)
      = Finset.univ.filter fun x => (if g x = true then (1 : ZMod 2) else 0) = ∑ i, mj i x := by
    apply Finset.filter_congr
    intro x _
    unfold xorMaj
    generalize (∑ i, mj i x) = v
    cases g x <;> revert v <;> decide
  have e2 : (Finset.univ.filter fun x : Fin k → Fin (2 * m + 1) → Bool => ¬ g x = xorMaj x)
      = Finset.univ.filter fun x => (if g x = true then (1 : ZMod 2) else 0) + 1 = ∑ i, mj i x := by
    apply Finset.filter_congr
    intro x _
    unfold xorMaj
    generalize (∑ i, mj i x) = v
    cases g x <;> revert v <;> decide
  apply corr2
  · rw [e1, hcardX]; exact b1
  · rw [e2, hcardX]; exact b2

/-- The set of `true` variables of an input on a general variable set. -/
def suppG {V : Type} [Fintype V] (x : V → Bool) : Finset V := Finset.univ.filter fun v => x v = true

private theorem wm__gh_jkivilin_bdaa2d30_4 : True := trivial

theorem mem_suppG {V : Type} [Fintype V] (x : V → Bool) (v : V) : v ∈ suppG x ↔ x v = true := by
  simp [suppG]

/-- The monomial on the set of variables `C`. -/
def monG {V : Type} [Fintype V] [DecidableEq V] (C : Finset V) (x : V → Bool) : ZMod 2 :=
  if C ⊆ suppG x then 1 else 0

def indG {V : Type} [DecidableEq V] (B : Finset V) : V → Bool := fun v => decide (v ∈ B)

theorem indG_suppG {V : Type} [Fintype V] [DecidableEq V] (x : V → Bool) : indG (suppG x) = x := by
  funext v; simp [indG, mem_suppG]

theorem suppG_indG {V : Type} [Fintype V] [DecidableEq V] (B : Finset V) : suppG (indG B) = B := by
  ext v; simp [indG, mem_suppG]

/-- Coefficients of the algebraic normal form on a general variable set. -/
def anfG {V : Type} [DecidableEq V] (f : (V → Bool) → ZMod 2) (C : Finset V) : ZMod 2 :=
  ∑ B ∈ C.powerset, f (indG B)

theorem all_polyG {V : Type} [Fintype V] [DecidableEq V] (f : (V → Bool) → ZMod 2) (x : V → Bool) :
    f x = ∑ C, anfG f C * monG C x := by
  have h : ∀ C : Finset V, anfG f C * monG C x = if C ⊆ suppG x then anfG f C else 0 := by
    intro C; unfold monG; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun C _ => h C), ← Finset.sum_filter]
  have hset : (Finset.univ.filter fun C : Finset V => C ⊆ suppG x) = (suppG x).powerset := by
    ext C; rw [Finset.mem_filter, Finset.mem_powerset]; simp
  rw [hset]
  unfold anfG
  rw [mobiusV (fun B => f (indG B)), indG_suppG]

/-- The degree condition `DegLE` (even number of accepted inputs inside every set of more than `d` variables)
kills the coefficients above degree `d`. -/
theorem anfG_zero {V : Type} [Fintype V] [DecidableEq V] (d : ℕ) (g : (V → Bool) → Bool)
    (hdeg : ∀ S : Finset V, d < S.card →
      Even (Finset.univ.filter fun x : V → Bool => (∀ v, x v = true → v ∈ S) ∧ g x = true).card)
    (C : Finset V) (hC : d < C.card) :
    anfG (fun x => if g x = true then (1 : ZMod 2) else 0) C = 0 := by
  unfold anfG
  rw [Finset.sum_boole]
  have hcard : (C.powerset.filter fun B => g (indG B) = true).card
      = (Finset.univ.filter fun x : V → Bool => (∀ v, x v = true → v ∈ C) ∧ g x = true).card := by
    refine Finset.card_bij' (fun B _ => indG B) (fun x _ => suppG x) (hi := ?_) (hj := ?_) (left_inv := ?_)
      (right_inv := ?_)
    · intro B hB
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hB
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, h2⟩
      intro v hv
      have : v ∈ B := by simpa [indG] using hv
      exact (Finset.mem_powerset.mp h1) this
    · intro x hx
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_filter, Finset.mem_powerset, indG_suppG]
      exact ⟨fun v hv => h1 v ((mem_suppG x v).mp hv), h2⟩
    · intro B _; exact suppG_indG B
    · intro x _; exact indG_suppG x
  rw [hcard]
  obtain ⟨r, hr⟩ := hdeg C hC
  rw [hr]; push_cast
  exact CharTwo.add_self_eq_zero _

/-! Unit 3, core part 9: blocks placed among other variables (conditioning on the other variables). -/

open Classical in
/-- Glue an assignment `y` of the block variables (placed by `ε`) and an assignment `u` of the others. -/
noncomputable def comb {V : Type} {k l : ℕ} (ε : Fin k × Fin l → V) (y : Fin k → Fin l → Bool)
    (u : {v : V // ¬ ∃ p, ε p = v} → Bool) : V → Bool :=
  fun v => if h : ∃ p, ε p = v then y (Classical.choose h).1 (Classical.choose h).2 else u ⟨v, h⟩

theorem comb_eps {V : Type} {k l : ℕ} (ε : Fin k × Fin l → V) (hε : Function.Injective ε)
    (y : Fin k → Fin l → Bool) (u : {v : V // ¬ ∃ p, ε p = v} → Bool) (p : Fin k × Fin l) :
    comb ε y u (ε p) = y p.1 p.2 := by
  unfold comb
  have h : ∃ q, ε q = ε p := ⟨p, rfl⟩
  rw [dif_pos h]
  have := hε (Classical.choose_spec h)
  rw [this]

theorem comb_out {V : Type} {k l : ℕ} (ε : Fin k × Fin l → V) (y : Fin k → Fin l → Bool)
    (u : {v : V // ¬ ∃ p, ε p = v} → Bool) (v : V) (h : ¬ ∃ p, ε p = v) : comb ε y u v = u ⟨v, h⟩ := by
  unfold comb
  rw [dif_neg h]

noncomputable def combEquiv {V : Type} {k l : ℕ} (ε : Fin k × Fin l → V) (hε : Function.Injective ε) :
    ((Fin k → Fin l → Bool) × ({v : V // ¬ ∃ p, ε p = v} → Bool)) ≃ (V → Bool) where
  toFun p := comb ε p.1 p.2
  invFun x := (fun i a => x (ε (i, a)), fun w => x w.val)
  left_inv := by
    rintro ⟨y, u⟩
    refine Prod.ext ?_ ?_
    · funext i a; exact comb_eps ε hε y u (i, a)
    · funext w; exact comb_out ε y u w.val w.property
  right_inv := by
    intro x
    funext v
    by_cases h : ∃ p, ε p = v
    · obtain ⟨p, rfl⟩ := h
      exact comb_eps ε hε _ _ p
    · exact comb_out ε _ _ v h

/-- A function of degree ≤ `d` on all variables, restricted to the block variables, has a coefficient
representation of degree ≤ `d`. -/
theorem restrict_poly {V : Type} [Fintype V] [DecidableEq V] {k l : ℕ} (d : ℕ) (ε : Fin k × Fin l → V)
    (hε : Function.Injective ε) (g : (V → Bool) → Bool)
    (hdeg : ∀ S : Finset V, d < S.card →
      Even (Finset.univ.filter fun x : V → Bool => (∀ v, x v = true → v ∈ S) ∧ g x = true).card)
    (u : {v : V // ¬ ∃ p, ε p = v} → Bool) :
    ∃ c : Finset (Fin k × Fin l) → ZMod 2, (∀ M, d < M.card → c M = 0) ∧
      ∀ y, (if g (comb ε y u) = true then (1 : ZMod 2) else 0) = ∑ M, c M * mon M y := by
  classical
  let pull : Finset V → Finset (Fin k × Fin l) := fun C => Finset.univ.filter fun p => ε p ∈ C
  let kap : Finset V → ZMod 2 := fun C =>
    if ∀ v ∈ C, (∃ p, ε p = v) ∨ ∃ h : ¬ ∃ p, ε p = v, u ⟨v, h⟩ = true then 1 else 0
  let cV : Finset V → ZMod 2 := anfG (fun x => if g x = true then (1 : ZMod 2) else 0)
  have hpull : ∀ C : Finset V, (pull C).card ≤ C.card := by
    intro C
    apply Finset.card_le_card_of_injOn ε
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p _ q _ hpq
      exact hε hpq
  have hmon : ∀ (C : Finset V) (y : Fin k → Fin l → Bool),
      monG C (comb ε y u) = kap C * mon (pull C) y := by
    intro C y
    rw [mon_eq]
    by_cases h1 : ∀ v ∈ C, (∃ p, ε p = v) ∨ ∃ h : ¬ ∃ p, ε p = v, u ⟨v, h⟩ = true
    · by_cases h2 : pull C ⊆ suppV y
      · have h3 : C ⊆ suppG (comb ε y u) := by
          intro v hv
-- github.com/jkivilin/pequalnp-related-findings · caxm-chlltv/CaxmSharp.lean · wm__gh_jkivilin_bdaa2d30_5
          rw [mem_suppG]
          rcases h1 v hv with ⟨p, rfl⟩ | ⟨h, hu⟩
          · rw [comb_eps ε hε]
            exact (mem_suppV y p).mp (h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
          · rw [comb_out ε y u v h]; exact hu
        have hk : kap C = 1 := if_pos h1
        rw [hk]; simp [monG, h2, h3]
      · have h3 : ¬ C ⊆ suppG (comb ε y u) := by
          intro hC
          apply h2
          intro p hp
          have hv := hC (Finset.mem_filter.mp hp).2
          rw [mem_suppG, comb_eps ε hε] at hv
          exact (mem_suppV y p).mpr hv
        have hk : kap C = 1 := if_pos h1
        rw [hk]; simp [monG, h2, h3]
    · have h3 : ¬ C ⊆ suppG (comb ε y u) := by
        intro hC
        apply h1
        intro v hv
        have hv' := hC hv
        rw [mem_suppG] at hv'
        by_cases h : ∃ p, ε p = v
        · exact Or.inl h
        · right; refine ⟨h, ?_⟩; rw [comb_out ε y u v h] at hv'; exact hv'
      have hk : kap C = 0 := if_neg h1
      rw [hk]; simp [monG, h3]
  refine ⟨fun M => ∑ C ∈ Finset.univ.filter (fun C : Finset V => pull C = M), cV C * kap C, ?_, ?_⟩
  · intro M hM
    apply Finset.sum_eq_zero
    intro C hC
    have hCM : pull C = M := (Finset.mem_filter.mp hC).2
    have hcard : d < C.card := lt_of_lt_of_le hM (hCM ▸ hpull C)
    have : cV C = 0 := anfG_zero d g hdeg C hcard
    rw [this, zero_mul]
  · intro y
    have h1 := all_polyG (fun x => if g x = true then (1 : ZMod 2) else 0) (comb ε y u)
    rw [h1]
    have h2 : ∀ M : Finset (Fin k × Fin l),
        (∑ C ∈ Finset.univ.filter (fun C : Finset V => pull C = M), cV C * kap C) * mon M y
          = ∑ C ∈ Finset.univ.filter (fun C : Finset V => pull C = M), cV C * monG C (comb ε y u) := by
      intro M
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro C hC
      rw [hmon C y, (Finset.mem_filter.mp hC).2]; ring
    rw [Finset.sum_congr rfl (fun M _ => h2 M)]
    exact (Finset.sum_fiberwise Finset.univ pull (fun C => cV C * monG C (comb ε y u))).symm

/-! Unit 3, core part 10: the correlation bound for blocks placed among other variables. -/

theorem sg_xorMaj {k l : ℕ} (y : Fin k → Fin l → Bool) : sg (xorMaj y) = ∏ i, sg (maj (y i)) := by
  have gen : ∀ T : Finset (Fin k),
      sg (decide ((∑ i ∈ T, if maj (y i) = true then (1 : ZMod 2) else 0) = 1)) = ∏ i ∈ T, sg (maj (y i)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [sg]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
      generalize (∑ i ∈ T, if maj (y i) = true then (1 : ZMod 2) else 0) = v
      cases maj (y a) <;> revert v <;> decide
  exact gen Finset.univ

private theorem wm__gh_jkivilin_bdaa2d30_5 : True := trivial

theorem cond_bound {V : Type} [Fintype V] [DecidableEq V] {k m : ℕ} (d : ℕ)
    (ε : Fin k × Fin (2 * m + 1) → V) (hε : Function.Injective ε) (g : (V → Bool) → Bool)
    (hdeg : ∀ S : Finset V, d < S.card →
      Even (Finset.univ.filter fun x : V → Bool => (∀ v, x v = true → v ∈ S) ∧ g x = true).card) :
    |∑ x : V → Bool, sg (g x) * sg (xorMaj fun i a => x (ε (i, a)))| * 2 ^ (k * (2 * m + 1))
      ≤ ((2 ^ k * (highB m d).card ^ k : ℕ) : ℤ) * 2 ^ (Fintype.card V) := by
  classical
  have hsum := (Equiv.sum_comp (combEquiv ε hε)
    (fun x : V → Bool => sg (g x) * sg (xorMaj fun i a => x (ε (i, a))))).symm
  rw [hsum, Fintype.sum_prod_type_right]
  have hu : ∀ u : {v : V // ¬ ∃ p, ε p = v} → Bool,
      |∑ y : Fin k → Fin (2 * m + 1) → Bool, sg (g (comb ε y u)) * sg (xorMaj y)|
        ≤ ((2 ^ k * (highB m d).card ^ k : ℕ) : ℤ) := by
    intro u
    obtain ⟨c, hc, hP⟩ := restrict_poly d ε hε g hdeg u
    exact corr_blocks_c d (fun y => g (comb ε y u)) c hc hP
  have hterm : ∀ u : {v : V // ¬ ∃ p, ε p = v} → Bool,
      (∑ y : Fin k → Fin (2 * m + 1) → Bool,
          sg (g ((combEquiv ε hε) (y, u))) * sg (xorMaj fun i a => (combEquiv ε hε) (y, u) (ε (i, a))))
        = ∑ y : Fin k → Fin (2 * m + 1) → Bool, sg (g (comb ε y u)) * sg (xorMaj y) := by
    intro u
    apply Finset.sum_congr rfl
    intro y _
    have e : (fun i a => comb ε y u (ε (i, a))) = y := by
      funext i a; exact comb_eps ε hε y u (i, a)
    show sg (g (comb ε y u)) * sg (xorMaj fun i a => comb ε y u (ε (i, a))) = _
    rw [e]
  rw [Finset.sum_congr rfl (fun u _ => hterm u)]
  have habs : |∑ u : {v : V // ¬ ∃ p, ε p = v} → Bool,
        ∑ y : Fin k → Fin (2 * m + 1) → Bool, sg (g (comb ε y u)) * sg (xorMaj y)|
      ≤ (Fintype.card ({v : V // ¬ ∃ p, ε p = v} → Bool) : ℤ) * ((2 ^ k * (highB m d).card ^ k : ℕ) : ℤ) := by
    calc _ ≤ ∑ u : {v : V // ¬ ∃ p, ε p = v} → Bool,
          |∑ y : Fin k → Fin (2 * m + 1) → Bool, sg (g (comb ε y u)) * sg (xorMaj y)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : {v : V // ¬ ∃ p, ε p = v} → Bool, ((2 ^ k * (highB m d).card ^ k : ℕ) : ℤ) :=
        Finset.sum_le_sum (fun u _ => hu u)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card ({v : V // ¬ ∃ p, ε p = v} → Bool) : ℤ) * 2 ^ (k * (2 * m + 1))
      = 2 ^ (Fintype.card V) := by
    have h1 := Fintype.card_congr (combEquiv ε hε)
    rw [Fintype.card_prod] at h1
    have h2 : Fintype.card (Fin k → Fin (2 * m + 1) → Bool) = 2 ^ (k * (2 * m + 1)) := by
      simp [← pow_mul, mul_comm]
    have h3 : Fintype.card (V → Bool) = 2 ^ (Fintype.card V) := by
      rw [Fintype.card_fun, Fintype.card_bool]
    rw [h2, h3] at h1
    have h4 : Fintype.card ({v : V // ¬ ∃ p, ε p = v} → Bool) * 2 ^ (k * (2 * m + 1))
        = 2 ^ (Fintype.card V) := by rw [mul_comm]; exact h1
    exact_mod_cast h4
  calc _ ≤ ((Fintype.card ({v : V // ¬ ∃ p, ε p = v} → Bool) : ℤ)
          * ((2 ^ k * (highB m d).card ^ k : ℕ) : ℤ)) * 2 ^ (k * (2 * m + 1)) :=
        mul_le_mul_of_nonneg_right habs (by positivity)
    _ = _ := by rw [← hcard]; ring

theorem two_pow_sq (n : ℕ) : ((2 : ℤ) ^ n) ^ 2 = 4 ^ n := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- Theorem 1 of arXiv 2609.28839v2 over F₂ for blocks placed at disjoint positions among the variables `V`
(the form `Thm1G` used by the C_AXM assembly). -/
theorem thm1G_proved (V K : Type) [Fintype V] [DecidableEq V] [Fintype K] (l d : ℕ) (e : K × Fin l → V)
    (he : Function.Injective e) (hl : Odd l) (g : (V → Bool) → Bool)
    (hdeg : ∀ S : Finset V, d < S.card →
      Even (Finset.univ.filter fun x : V → Bool => (∀ v, x v = true → v ∈ S) ∧ g x = true).card) :
    (∑ x : V → Bool, sg (g x) * ∏ j : K, sg (maj fun a => x (e (j, a)))) ^ 2 * (l : ℤ) ^ (Fintype.card K)
      ≤ (4 * (d : ℤ)) ^ (2 * Fintype.card K) * 4 ^ (Fintype.card V) := by
  obtain ⟨m, rfl⟩ := hl
  classical
  have hε : Function.Injective
      (fun p : Fin (Fintype.card K) × Fin (2 * m + 1) => e ((Fintype.equivFin K).symm p.1, p.2)) := by
    intro p q h
    have h' := he h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext ((Fintype.equivFin K).symm.injective h'.1) h'.2
  have hprod : ∀ x : V → Bool, ∏ j : K, sg (maj fun a => x (e (j, a)))
      = sg (xorMaj fun i a => x (e ((Fintype.equivFin K).symm i, a))) := by
    intro x
    rw [sg_xorMaj]
    exact (Equiv.prod_comp (Fintype.equivFin K).symm (fun j => sg (maj fun a => x (e (j, a))))).symm
  rw [Finset.sum_congr rfl (fun x _ => by rw [hprod x])]
  have hc := cond_bound d (fun p : Fin (Fintype.card K) × Fin (2 * m + 1) =>
    e ((Fintype.equivFin K).symm p.1, p.2)) hε g hdeg
  dsimp only at hc
  have h2 : 2 ^ (Fintype.card K) * (highB m d).card ^ (Fintype.card K)
      ≤ (4 * d * (2 * m + 1).choose m) ^ (Fintype.card K) := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    have := highB_card m d
    nlinarith
  have h5 := nat_bound (Fintype.card K) (2 * m + 1) d ((2 * m + 1).choose m) (central m)
  generalize (∑ x : V → Bool, sg (g x) * sg (xorMaj fun i a => x (e ((Fintype.equivFin K).symm i, a)))) = s
    at hc ⊢
  have h3 : |s| * 2 ^ (Fintype.card K * (2 * m + 1))
      ≤ (((4 * d * (2 * m + 1).choose m) ^ (Fintype.card K) : ℕ) : ℤ) * 2 ^ (Fintype.card V) :=
    le_trans hc (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity))
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  rw [mul_pow, mul_pow, sq_abs, two_pow_sq, two_pow_sq] at h4
  have h6 : ((((4 * d * (2 * m + 1).choose m) ^ (Fintype.card K) : ℕ) : ℤ)) ^ 2
        * ((2 * m + 1 : ℕ) : ℤ) ^ (Fintype.card K)
      ≤ (4 * (d : ℤ)) ^ (2 * Fintype.card K) * 4 ^ (Fintype.card K * (2 * m + 1)) := by exact_mod_cast h5
  have h7 : (s ^ 2 * ((2 * m + 1 : ℕ) : ℤ) ^ (Fintype.card K)) * 4 ^ (Fintype.card K * (2 * m + 1))
      ≤ ((4 * (d : ℤ)) ^ (2 * Fintype.card K) * 4 ^ (Fintype.card V))
        * 4 ^ (Fintype.card K * (2 * m + 1)) := by
    calc (s ^ 2 * ((2 * m + 1 : ℕ) : ℤ) ^ (Fintype.card K)) * 4 ^ (Fintype.card K * (2 * m + 1))
        = (s ^ 2 * 4 ^ (Fintype.card K * (2 * m + 1))) * ((2 * m + 1 : ℕ) : ℤ) ^ (Fintype.card K) := by ring
      _ ≤ ((((4 * d * (2 * m + 1).choose m) ^ (Fintype.card K) : ℕ) : ℤ) ^ 2 * 4 ^ (Fintype.card V))
            * ((2 * m + 1 : ℕ) : ℤ) ^ (Fintype.card K) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = ((((4 * d * (2 * m + 1).choose m) ^ (Fintype.card K) : ℕ) : ℤ) ^ 2
            * ((2 * m + 1 : ℕ) : ℤ) ^ (Fintype.card K)) * 4 ^ (Fintype.card V) := by ring
      _ ≤ ((4 * (d : ℤ)) ^ (2 * Fintype.card K) * 4 ^ (Fintype.card K * (2 * m + 1)))
            * 4 ^ (Fintype.card V) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right h7 (by positivity)

/-! Unit 3, part 11: the sharper constant `√(2/π) · 4` from the Wallis product. -/

theorem wallis_id (m : ℕ) :
    Real.Wallis.W (m + 1) * ((2 * m + 1).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 3) = 4 ^ (2 * m + 1) := by
  induction m with
  | zero => simp [Real.Wallis.W]; norm_num
  | succ m ih =>
    have hr : (((2 * m + 2 + 1).choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 2)
        = 2 * (2 * (m : ℝ) + 3) * ((2 * m + 1).choose m : ℝ) := by exact_mod_cast choose_ratio m
    have hC : (2 * (m + 1) + 1).choose (m + 1) = (2 * m + 2 + 1).choose (m + 1) := rfl
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hC' : (((2 * m + 2 + 1).choose (m + 1) : ℕ) : ℝ)
        = 2 * (2 * (m : ℝ) + 3) * ((2 * m + 1).choose m : ℝ) / ((m : ℝ) + 2) := by
      rw [eq_div_iff hm2]; exact hr
    have hp : (4 : ℝ) ^ (2 * (m + 1) + 1) = 16 * 4 ^ (2 * m + 1) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add]; norm_num; ring
    rw [Real.Wallis.W_succ, hC, hC', hp, ← ih]
    push_cast
    field_simp
    ring

/-- `C(2m+1, m)² · (2m+1) · π ≤ 2 · 4^(2m+1)`. -/
theorem central_pi (m : ℕ) :
    ((2 * m + 1).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) * Real.pi ≤ 2 * 4 ^ (2 * m + 1) := by
  have h1 := Real.Wallis.le_W (m + 1)
  have h2 := wallis_id m
  have hc : (0 : ℝ) < ((2 * m + 1).choose m : ℝ) ^ 2 := by
    have : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
    positivity
  have hW : Real.Wallis.W (m + 1)
      = 4 ^ (2 * m + 1) / (((2 * m + 1).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 3)) := by
    rw [eq_div_iff (by positivity)]; linarith [h2]
  rw [hW] at h1
  push_cast at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at h1
  have hP : (0 : ℝ) < 4 ^ (2 * m + 1) := by positivity
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpi := Real.pi_pos
  have h3 : ((2 * m + 1).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) * Real.pi * (2 * (m : ℝ) + 3) ^ 2
      ≤ 2 * 4 ^ (2 * m + 1) * (2 * (m : ℝ) + 3) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (m : ℝ) + 1 by positivity),
      mul_nonneg hP.le hm, mul_nonneg (mul_nonneg hP.le hm) hm]
  exact le_of_mul_le_mul_right h3 (by positivity)

theorem alg_pow (a c L p : ℝ) (k : ℕ) :
    ((a * c) ^ k) ^ 2 * L ^ k * p ^ k = a ^ (2 * k) * (c ^ 2 * L * p) ^ k := by
  rw [← pow_mul, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm k 2]; ring

/-- Theorem 1 of arXiv 2609.28839v2 over F₂ on `k` blocks of `l = 2m + 1` bits with the paper's constant:
`corr ≤ (√(2/π) · 4d/√l)^k`, stated squared: `(Σ)² · l^k · π^k ≤ 2^k · (4d)^(2k) · 4^(kl)`. -/
theorem corr_blocks_sharp {k m : ℕ} (d : ℕ) (g : (Fin k → Fin (2 * m + 1) → Bool) → Bool)
    (hdeg : ∀ M : Finset (Fin k × Fin (2 * m + 1)), d < M.card →
      anf (fun x => if g x = true then (1 : ZMod 2) else 0) M = 0) :
    ((∑ x, sg (g x) * sg (xorMaj x) : ℤ) : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ^ k * Real.pi ^ k
      ≤ 2 ^ k * (4 * (d : ℝ)) ^ (2 * k) * 4 ^ (k * (2 * m + 1)) := by
  have h1 := corr_blocks d g hdeg
  have hN := highB_card m d
  have h2 : 2 ^ k * (highB m d).card ^ k ≤ (4 * d * (2 * m + 1).choose m) ^ k := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    nlinarith
  have h3 : |∑ x, sg (g x) * sg (xorMaj x)| ≤ (((4 * d * (2 * m + 1).choose m) ^ k : ℕ) : ℤ) :=
    le_trans h1 (by exact_mod_cast h2)
  have h4 : (∑ x, sg (g x) * sg (xorMaj x)) ^ 2 ≤ ((((4 * d * (2 * m + 1).choose m) ^ k : ℕ) : ℤ)) ^ 2 :=
    sq_le_sq' (by linarith [(abs_le.mp h3).1]) (abs_le.mp h3).2
  have hS : ((∑ x, sg (g x) * sg (xorMaj x) : ℤ) : ℝ) ^ 2
      ≤ ((4 * (d : ℝ) * ((2 * m + 1).choose m : ℝ)) ^ k) ^ 2 := by exact_mod_cast h4
  have hcp := central_pi m
  have hk : (((2 * m + 1).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) * Real.pi) ^ k
      ≤ (2 * 4 ^ (2 * m + 1)) ^ k := pow_le_pow_left₀ (by positivity) hcp k
  have hpi := Real.pi_pos
  calc ((∑ x, sg (g x) * sg (xorMaj x) : ℤ) : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ^ k * Real.pi ^ k
      ≤ ((4 * (d : ℝ) * ((2 * m + 1).choose m : ℝ)) ^ k) ^ 2 * (2 * (m : ℝ) + 1) ^ k * Real.pi ^ k := by
-- github.com/jkivilin/pequalnp-related-findings · caxm-chlltv/CaxmSharp.lean · wm__gh_jkivilin_bdaa2d30_6
        gcongr
    _ = (4 * (d : ℝ)) ^ (2 * k) * (((2 * m + 1).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) * Real.pi) ^ k := by
        exact alg_pow _ _ _ _ k
    _ ≤ (4 * (d : ℝ)) ^ (2 * k) * (2 * 4 ^ (2 * m + 1)) ^ k :=
        mul_le_mul_of_nonneg_left hk (by positivity)
    _ = 2 ^ k * (4 * (d : ℝ)) ^ (2 * k) * 4 ^ (k * (2 * m + 1)) := by
        rw [mul_pow 2, ← pow_mul, mul_comm (2 * m + 1) k]; ring

/-! Unit 3, part 13: the sharp constant for blocks placed among other variables. -/

theorem four_pow_eq (n : ℕ) : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- Theorem 1 of arXiv 2609.28839v2 over F₂ with the paper's constant, for `|K|` blocks of `l` bits placed at
disjoint positions `e (j, ·)` among the variables `V`:
`corr ≤ (√(2/π) · 4d/√l)^|K|`, stated squared and without division. -/
theorem thm1G_sharp (V K : Type) [Fintype V] [DecidableEq V] [Fintype K] (l d : ℕ) (e : K × Fin l → V)
    (he : Function.Injective e) (hl : Odd l) (g : (V → Bool) → Bool)
    (hdeg : ∀ S : Finset V, d < S.card →
      Even (Finset.univ.filter fun x : V → Bool => (∀ v, x v = true → v ∈ S) ∧ g x = true).card) :
    ((∑ x : V → Bool, sg (g x) * ∏ j : K, sg (maj fun a => x (e (j, a))) : ℤ) : ℝ) ^ 2
        * (l : ℝ) ^ (Fintype.card K) * Real.pi ^ (Fintype.card K)
      ≤ 2 ^ (Fintype.card K) * (4 * (d : ℝ)) ^ (2 * Fintype.card K) * 4 ^ (Fintype.card V) := by
  obtain ⟨m, rfl⟩ := hl
  classical
  have hε : Function.Injective
      (fun p : Fin (Fintype.card K) × Fin (2 * m + 1) => e ((Fintype.equivFin K).symm p.1, p.2)) := by
    intro p q h
    have h' := he h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext ((Fintype.equivFin K).symm.injective h'.1) h'.2
  have hprod : ∀ x : V → Bool, ∏ j : K, sg (maj fun a => x (e (j, a)))
      = sg (xorMaj fun i a => x (e ((Fintype.equivFin K).symm i, a))) := by
    intro x
    rw [sg_xorMaj]
    exact (Equiv.prod_comp (Fintype.equivFin K).symm (fun j => sg (maj fun a => x (e (j, a))))).symm
  rw [Finset.sum_congr rfl (fun x _ => by rw [hprod x])]
  have hc := cond_bound d (fun p : Fin (Fintype.card K) × Fin (2 * m + 1) =>
    e ((Fintype.equivFin K).symm p.1, p.2)) hε g hdeg
  dsimp only at hc
  have h2 : 2 ^ (Fintype.card K) * (highB m d).card ^ (Fintype.card K)
      ≤ (4 * d * (2 * m + 1).choose m) ^ (Fintype.card K) := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    have := highB_card m d
    nlinarith
  generalize (∑ x : V → Bool, sg (g x) * sg (xorMaj fun i a => x (e ((Fintype.equivFin K).symm i, a)))) = s
    at hc ⊢
  generalize Fintype.card K = k at hc h2 ⊢
  generalize Fintype.card V = v at hc ⊢
  have h3 : |s| * 2 ^ (k * (2 * m + 1))
      ≤ (((4 * d * (2 * m + 1).choose m) ^ k : ℕ) : ℤ) * 2 ^ v :=
    le_trans hc (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity))
  have h3r : |(s : ℝ)| * 2 ^ (k * (2 * m + 1))
      ≤ (4 * (d : ℝ) * ((2 * m + 1).choose m : ℝ)) ^ k * 2 ^ v := by exact_mod_cast h3
  have h4 := pow_le_pow_left₀ (by positivity) h3r 2
  rw [mul_pow, mul_pow, sq_abs, ← four_pow_eq, ← four_pow_eq] at h4
  have hL : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  rw [hL]
  have hk : (((2 * m + 1).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) * Real.pi) ^ k
      ≤ (2 * 4 ^ (2 * m + 1)) ^ k := pow_le_pow_left₀ (by positivity) (central_pi m) k
  have hpi := Real.pi_pos
  have h7 : ((s : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ^ k * Real.pi ^ k) * 4 ^ (k * (2 * m + 1))
      ≤ (2 ^ k * (4 * (d : ℝ)) ^ (2 * k) * 4 ^ v) * 4 ^ (k * (2 * m + 1)) := by
    calc ((s : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ^ k * Real.pi ^ k) * 4 ^ (k * (2 * m + 1))
        = ((s : ℝ) ^ 2 * 4 ^ (k * (2 * m + 1))) * ((2 * (m : ℝ) + 1) ^ k * Real.pi ^ k) := by ring
      _ ≤ (((4 * (d : ℝ) * ((2 * m + 1).choose m : ℝ)) ^ k) ^ 2 * 4 ^ v)
            * ((2 * (m : ℝ) + 1) ^ k * Real.pi ^ k) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (((4 * (d : ℝ) * ((2 * m + 1).choose m : ℝ)) ^ k) ^ 2 * (2 * (m : ℝ) + 1) ^ k * Real.pi ^ k)
            * 4 ^ v := by ring
      _ = ((4 * (d : ℝ)) ^ (2 * k) * (((2 * m + 1).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) * Real.pi) ^ k)
            * 4 ^ v := by rw [alg_pow]
      _ ≤ ((4 * (d : ℝ)) ^ (2 * k) * (2 * 4 ^ (2 * m + 1)) ^ k) * 4 ^ v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) (by positivity)
      _ = (2 ^ k * (4 * (d : ℝ)) ^ (2 * k) * 4 ^ v) * 4 ^ (k * (2 * m + 1)) := by
          rw [mul_pow 2, ← pow_mul, mul_comm (2 * m + 1) k]; ring
  exact le_of_mul_le_mul_right h7 (by positivity)

end SP264T

/-- Theorem 1 of Chattopadhyay, Hatami, Lee, Lovett, Tal, Viola (arXiv 2609.28839v2) over F₂ with the paper's
constant, in general position. `V` is the set of variables; `|K|` blocks of `l` bits (`l` odd) sit at the
disjoint positions `e (j, ·)`; `g` has F₂-degree ≤ `d` (every set of more than `d` variables contains an even
number of accepted inputs supported in it). Then the signed sum of `g` against the XOR of the block majorities
satisfies `(Σ)² · l^|K| · π^|K| ≤ 2^|K| · (4d)^(2|K|) · 4^|V|`, i.e. the correlation is at most
`(√(2/π) · 4d/√l)^|K|`. -/
def Thm1G_sharp : Prop :=
  ∀ (V K : Type) [Fintype V] [DecidableEq V] [Fintype K] (l d : ℕ) (e : K × Fin l → V),
    Function.Injective e → Odd l → ∀ g : (V → Bool) → Bool,
      (∀ S : Finset V, d < S.card →
        Even (Finset.univ.filter fun x : V → Bool => (∀ v, x v = true → v ∈ S) ∧ g x = true).card) →
      ((∑ x : V → Bool, SP264T.sg (g x) * ∏ j : K, SP264T.sg (SP264T.maj fun a => x (e (j, a))) : ℤ) : ℝ) ^ 2
          * (l : ℝ) ^ (Fintype.card K) * Real.pi ^ (Fintype.card K)
        ≤ 2 ^ (Fintype.card K) * (4 * (d : ℝ)) ^ (2 * Fintype.card K) * 4 ^ (Fintype.card V)

private theorem wm__gh_jkivilin_bdaa2d30_6 : True := trivial

theorem X : Thm1G_sharp := by
  intro V K _ _ _ l d e he hl g hdeg
  exact SP264T.thm1G_sharp V K l d e he hl g hdeg

#print axioms X

-- End of caxm-chlltv/CaxmSharp.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_bdaa2d30
