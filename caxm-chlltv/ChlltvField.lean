import Mathlib

/-
  caxm-chlltv/ChlltvField.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_c44eb800.
-/

/-! Theorem 1 of arXiv 2609.28839v2 over an arbitrary field `F`. Part 1: one block. -/
namespace SP265

variable {F : Type} [Field F]

/-- Coefficients `c` with prescribed subset sums: `∑_{A ⊆ T} c A = g T` (an algebraic normal form). -/
theorem exists_anf {V : Type} [DecidableEq V] (g : Finset V → F) :
    ∀ n : ℕ, ∃ c : Finset V → F, ∀ T : Finset V, T.card ≤ n → ∑ A ∈ T.powerset, c A = g T := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => g ∅, ?_⟩
    intro T hT
    have : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun A => if A.card ≤ n then c A else g A - ∑ B ∈ A.powerset.erase A, c B, ?_⟩
    intro T hT
    by_cases hTn : T.card ≤ n
    · rw [← hc T hTn]
      apply Finset.sum_congr rfl
      intro A hA
      have : A.card ≤ n := (Finset.card_le_card (Finset.mem_powerset.mp hA)).trans hTn
      simp [this]
    · rw [← Finset.add_sum_erase T.powerset _ (Finset.mem_powerset.mpr (Finset.Subset.refl T))]
      have h1 : ∑ A ∈ T.powerset.erase T, (if A.card ≤ n then c A else g A - ∑ B ∈ A.powerset.erase A, c B)
          = ∑ A ∈ T.powerset.erase T, c A := by
        apply Finset.sum_congr rfl
        intro A hA
        obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hA
        have hlt : A.card < T.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩)
        have : A.card ≤ n := by omega
        simp [this]
      rw [h1]
      simp [hTn]

/-- The set of ones of a block. -/
def ones {l : ℕ} (y : Fin l → Bool) : Finset (Fin l) := Finset.univ.filter fun a => y a = true

theorem mem_ones {l : ℕ} (e : Fin l) (y : Fin l → Bool) : e ∈ ones y ↔ y e = true := by
  simp [ones]

/-- The monomial `∏_{a ∈ B} y_a` on one block. -/
def bm {l : ℕ} (B : Finset (Fin l)) (y : Fin l → Bool) : F := if B ⊆ ones y then 1 else 0

/-- The co-monomial `∏_{a ∈ B} (1 - y_a)`. -/
def cobm {l : ℕ} (B : Finset (Fin l)) (y : Fin l → Bool) : F := if Disjoint B (ones y) then 1 else 0

theorem bm_insert {l : ℕ} (e : Fin l) (B : Finset (Fin l)) (y : Fin l → Bool) :
    (if y e = true then (1 : F) else 0) * bm B y = bm (insert e B) y := by
  unfold bm
  by_cases h1 : y e = true <;> by_cases h2 : B ⊆ ones y <;>
    simp [Finset.insert_subset_iff, mem_ones, h1, h2]

/-- Multiplication by a fixed function maps a span into a span if it does so on the generators. -/
theorem mul_span {X : Type} (z : X → F) (G G' : Set (X → F))
    (h : ∀ g ∈ G, (fun x => z x * g x) ∈ Submodule.span F G')
    (f : X → F) (hf : f ∈ Submodule.span F G) :
    (fun x => z x * f x) ∈ Submodule.span F G' := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero =>
    have e : (fun x => z x * (0 : X → F) x) = 0 := by funext x; simp
    rw [e]; exact Submodule.zero_mem _
  | add f1 f2 _ _ h1 h2 =>
    have e : (fun x => z x * (f1 + f2) x) = (fun x => z x * f1 x) + (fun x => z x * f2 x) := by
      funext x; simp [mul_add]
    rw [e]; exact Submodule.add_mem _ h1 h2
  | smul a f1 _ h1 =>
    have e : (fun x => z x * (a • f1) x) = a • (fun x => z x * f1 x) := by
      funext x; simp [mul_left_comm]
    rw [e]; exact Submodule.smul_mem _ a h1

theorem cobm_mem {l : ℕ} (A : Finset (Fin l)) :
    (cobm A : (Fin l → Bool) → F) ∈ Submodule.span F {f | ∃ B : Finset (Fin l), B ⊆ A ∧ f = bm B} := by
  induction A using Finset.induction_on with
  | empty =>
    apply Submodule.subset_span
    refine ⟨∅, Finset.Subset.refl _, ?_⟩
    funext y; simp [cobm, bm]
  | insert a A ha ih =>
    have e : (cobm (insert a A) : (Fin l → Bool) → F)
        = cobm A - fun y => (if y a = true then (1 : F) else 0) * cobm A y := by
      funext y
      simp only [Pi.sub_apply, cobm, Finset.disjoint_insert_left, mem_ones]
      by_cases h1 : y a = true <;> by_cases h2 : Disjoint A (ones y) <;> simp [h1, h2]
    rw [e]
    apply Submodule.sub_mem
    · refine Submodule.span_mono ?_ ih
      rintro f ⟨B, hB, rfl⟩
      exact ⟨B, hB.trans (Finset.subset_insert _ _), rfl⟩
    · apply mul_span _ _ _ _ _ ih
      rintro g ⟨B, hB, rfl⟩
      apply Submodule.subset_span
      refine ⟨insert a B, Finset.insert_subset_insert a hB, ?_⟩
      funext y; exact bm_insert a B y

/-- Block polynomials of degree ≤ `m`. -/
def LowS (m l : ℕ) : Submodule F ((Fin l → Bool) → F) :=
  Submodule.span F {f | ∃ A : Finset (Fin l), A.card ≤ m ∧ f = bm A}

def ind {l : ℕ} (B : Finset (Fin l)) : Fin l → Bool := fun i => decide (i ∈ B)

theorem ind_ones {l : ℕ} (y : Fin l → Bool) : ind (ones y) = y := by
  funext i; simp [ind, mem_ones]

theorem interp_low (m : ℕ) {l : ℕ} (f : (Fin l → Bool) → F) :
    ∃ q ∈ LowS (F := F) m l, ∀ y, (ones y).card ≤ m → q y = f y := by
  obtain ⟨c, hc⟩ := exists_anf (fun T : Finset (Fin l) => f (ind T)) m
  refine ⟨∑ A ∈ Finset.univ.filter (fun A : Finset (Fin l) => A.card ≤ m), c A • bm A, ?_, ?_⟩
  · apply Submodule.sum_mem
    intro A hA
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, (Finset.mem_filter.mp hA).2, rfl⟩)
  · intro y hy
    rw [← ind_ones y, ← hc (ones y) hy]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind_ones]
    have h : ∀ A : Finset (Fin l), c A * bm A y = if A ⊆ ones y then c A else 0 := by
      intro A; unfold bm; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun A _ => h A), ← Finset.sum_filter, Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext A
    rw [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨_, _, h2⟩; exact h2
    · intro h2; exact ⟨Finset.mem_univ _, (Finset.card_le_card h2).trans hy, h2⟩

theorem interp_high (m : ℕ) {l : ℕ} (f : (Fin l → Bool) → F) :
    ∃ q ∈ LowS (F := F) m l, ∀ y, l ≤ (ones y).card + m → q y = f y := by
  obtain ⟨c, hc⟩ := exists_anf (fun Z : Finset (Fin l) => f (ind Zᶜ)) m
  refine ⟨∑ A ∈ Finset.univ.filter (fun A : Finset (Fin l) => A.card ≤ m), c A • cobm A, ?_, ?_⟩
  · apply Submodule.sum_mem
    intro A hA
    apply Submodule.smul_mem
    refine Submodule.span_mono ?_ (cobm_mem A)
    rintro g ⟨B, hB, rfl⟩
    exact ⟨B, (Finset.card_le_card hB).trans (Finset.mem_filter.mp hA).2, rfl⟩
  · intro y hy
    have hz : ((ones y)ᶜ).card ≤ m := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    have hf : f y = f (ind ((ones y)ᶜ)ᶜ) := by rw [compl_compl, ind_ones]
    rw [hf, ← hc ((ones y)ᶜ) hz]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h : ∀ A : Finset (Fin l), c A * cobm A y = if A ⊆ (ones y)ᶜ then c A else 0 := by
      intro A
      unfold cobm
      by_cases hd : Disjoint A (ones y)
      · have : A ⊆ (ones y)ᶜ := Finset.subset_compl_iff_disjoint_right.mpr hd
        simp [hd, this]
      · have : ¬ A ⊆ (ones y)ᶜ := fun hs => hd (Finset.subset_compl_iff_disjoint_right.mp hs)
        simp [hd, this]
    rw [Finset.sum_congr rfl (fun A _ => h A), ← Finset.sum_filter, Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext A
    rw [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨_, _, h2⟩; exact h2
    · intro h2; exact ⟨Finset.mem_univ _, (Finset.card_le_card h2).trans hz, h2⟩

/-- Majority of `l` bits: more than half are `true`. -/
def maj {l : ℕ} (b : Fin l → Bool) : Bool :=
  decide (l < 2 * (Finset.univ.filter fun j => b j = true).card)

/-- Majority on `2m + 1` bits is versatile over every field. -/
theorem maj_versatile (m : ℕ) (f : (Fin (2 * m + 1) → Bool) → F) :
    ∃ q0 ∈ LowS (F := F) m (2 * m + 1), ∃ q1 ∈ LowS (F := F) m (2 * m + 1),
      ∀ y, f y = if maj y = true then q1 y else q0 y := by
  obtain ⟨q0, h0, v0⟩ := interp_low m f
  obtain ⟨q1, h1, v1⟩ := interp_high m f
  refine ⟨q0, h0, q1, h1, ?_⟩
  intro y
  by_cases hy : 2 * m + 1 < 2 * (Finset.univ.filter fun j => y j = true).card
  · have : maj y = true := by simp [maj, hy]
    simp only [this, ite_true]
    exact (v1 y (by unfold ones; omega)).symm
  · have : maj y = false := by simp [maj, hy]
    simp only [this, Bool.false_eq_true, ite_false]
    exact (v0 y (by unfold ones; omega)).symm

/-! Part 2: basis functions on `k` blocks, basis reduction. -/

/-- The product of the block monomials of all blocks except `i`. -/
def rest {k l : ℕ} (i : Fin k) (A : Fin k → Finset (Fin l)) (x : Fin k → Fin l → Bool) : F :=
  ∏ i' ∈ (Finset.univ : Finset (Fin k)).erase i, bm (A i') (x i')

/-- The product of the majorities of the blocks in `S`, as an element of `F`. -/
def hS {k l : ℕ} (S : Finset (Fin k)) (x : Fin k → Fin l → Bool) : F :=
  if ∀ i ∈ S, maj (x i) = true then 1 else 0

/-- The basis function `x^A h_S`. -/
def T {k l : ℕ} (A : Fin k → Finset (Fin l)) (S : Finset (Fin k)) (x : Fin k → Fin l → Bool) : F :=
  (∏ i, bm (A i) (x i)) * hS S x

theorem T_split {k l : ℕ} (i : Fin k) (A : Fin k → Finset (Fin l)) (S : Finset (Fin k))
    (x : Fin k → Fin l → Bool) : T (F := F) A S x = bm (A i) (x i) * rest i A x * hS S x := by
  unfold T rest
  rw [Finset.mul_prod_erase Finset.univ (fun i' => bm (F := F) (A i') (x i')) (Finset.mem_univ i)]

theorem rest_update {k l : ℕ} (i : Fin k) (A : Fin k → Finset (Fin l)) (B : Finset (Fin l))
    (x : Fin k → Fin l → Bool) : rest (F := F) i (Function.update A i B) x = rest i A x := by
  unfold rest
  apply Finset.prod_congr rfl
  intro i' hi'
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]

theorem T_update {k l : ℕ} (i : Fin k) (A : Fin k → Finset (Fin l)) (B : Finset (Fin l))
    (S : Finset (Fin k)) (x : Fin k → Fin l → Bool) :
    T (F := F) (Function.update A i B) S x = bm B (x i) * rest i A x * hS S x := by
  rw [T_split i, rest_update, Function.update_self]

/-- The majority of block `i` as an element of `F`. -/
def mj {k l : ℕ} (i : Fin k) (x : Fin k → Fin l → Bool) : F := if maj (x i) = true then 1 else 0

theorem hS_insert {k l : ℕ} (i : Fin k) (S : Finset (Fin k)) (x : Fin k → Fin l → Bool) :
    hS (F := F) (insert i S) x = mj i x * hS S x := by
  unfold hS mj
  by_cases h1 : maj (x i) = true <;> by_cases h2 : ∀ i' ∈ S, maj (x i') = true <;>
    simp [h1, h2]

theorem T_insert {k l : ℕ} (i : Fin k) (A : Fin k → Finset (Fin l)) (S : Finset (Fin k))
    (x : Fin k → Fin l → Bool) : T (F := F) A (insert i S) x = mj i x * T A S x := by
  unfold T; rw [hS_insert]; ring

theorem lift_mem {k m : ℕ} (i : Fin k) (A : Fin k → Finset (Fin (2 * m + 1))) (S' : Finset (Fin k))
    (q : (Fin (2 * m + 1) → Bool) → F) (hq : q ∈ LowS (F := F) m (2 * m + 1)) :
    (fun x : Fin k → Fin (2 * m + 1) → Bool => q (x i) * rest i A x * hS S' x)
      ∈ Submodule.span F {f | ∃ A' : Finset (Fin (2 * m + 1)), A'.card ≤ m ∧
          f = T (Function.update A i A') S'} := by
  unfold LowS at hq
  induction hq using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨A', hA', rfl⟩ := hg
    apply Submodule.subset_span
    refine ⟨A', hA', ?_⟩
    funext x; rw [T_update]
  | zero =>
    have e : (fun x : Fin k → Fin (2 * m + 1) → Bool =>
        (0 : (Fin (2 * m + 1) → Bool) → F) (x i) * rest i A x * hS S' x) = 0 := by funext x; simp
    rw [e]; exact Submodule.zero_mem _
  | add f1 f2 _ _ h1 h2 =>
    have e : (fun x : Fin k → Fin (2 * m + 1) → Bool => (f1 + f2) (x i) * rest i A x * hS S' x)
        = (fun x => f1 (x i) * rest i A x * hS S' x) + (fun x => f2 (x i) * rest i A x * hS S' x) := by
      funext x; simp [add_mul]
    rw [e]; exact Submodule.add_mem _ h1 h2
  | smul a f1 _ h1 =>
    have e : (fun x : Fin k → Fin (2 * m + 1) → Bool => (a • f1) (x i) * rest i A x * hS S' x)
-- github.com/jkivilin/pequalnp-related-findings · caxm-chlltv/ChlltvField.lean · wm__gh_jkivilin_c44eb800_1
        = a • (fun x => f1 (x i) * rest i A x * hS S' x) := by
      funext x; simp [mul_assoc]
    rw [e]; exact Submodule.smul_mem _ a h1

/-- Basis reduction in block `i`. -/
theorem reduce {k m : ℕ} (i : Fin k) (A : Fin k → Finset (Fin (2 * m + 1))) (B : Finset (Fin (2 * m + 1)))
    (S : Finset (Fin k)) :
    T (F := F) (Function.update A i B) S ∈ Submodule.span F
      {f | ∃ (A' : Finset (Fin (2 * m + 1))) (S' : Finset (Fin k)), A'.card ≤ m ∧ (S' = S ∨ S' = insert i S) ∧
        f = T (Function.update A i A') S'} := by
  obtain ⟨q0, h0, q1, h1, hval⟩ := maj_versatile (F := F) m (fun y => bm B y)
  have hfun : T (F := F) (Function.update A i B) S
      = (fun x : Fin k → Fin (2 * m + 1) → Bool => q0 (x i) * rest i A x * hS S x)
        + (fun x : Fin k → Fin (2 * m + 1) → Bool => (q1 - q0) (x i) * rest i A x * hS (insert i S) x) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [T_update, hval (x i), hS_insert]
    unfold mj
    by_cases hm : maj (x i) = true
    · simp only [hm, ite_true]; ring
    · simp only [hm, Bool.false_eq_true, ite_false]; ring
  rw [hfun]
  apply Submodule.add_mem
  · refine Submodule.span_mono ?_ (lift_mem i A S q0 h0)
    rintro f ⟨A', hA', rfl⟩
    exact ⟨A', S, hA', Or.inl rfl, rfl⟩
  · refine Submodule.span_mono ?_ (lift_mem i A (insert i S) (q1 - q0) (Submodule.sub_mem _ h1 h0))
    rintro f ⟨A', hA', rfl⟩
    exact ⟨A', insert i S, hA', Or.inr rfl, rfl⟩

/-- Multiplying a basis function by the variable `e` of block `i` adds `e` to block `i`. -/
theorem var_mul_T {k l : ℕ} (i : Fin k) (e : Fin l) (A : Fin k → Finset (Fin l)) (S : Finset (Fin k)) :
    (fun x : Fin k → Fin l → Bool => (if x i e = true then (1 : F) else 0) * T A S x)
      = T (Function.update A i (insert e (A i))) S := by
  funext x
  rw [T_update, T_split i, ← bm_insert]; ring

/-! Unit 3, core part 2: weights, the one-variable step with bookkeeping, multiplication by a monomial. -/

/-- The weight of one block of x-degree `a`: twice the degree, minus `2d + 1` when the block is high. -/
def wb (m d : ℕ) (a : ℕ) : ℤ := 2 * (a : ℤ) - (if m < a + 2 * d then (2 * (d : ℤ) + 1) else 0)

/-- The weight of a monomial index. -/
def wt (m d : ℕ) {k l : ℕ} (A : Fin k → Finset (Fin l)) : ℤ := ∑ i, wb m d (A i).card

private theorem wm__gh_jkivilin_c44eb800_1 : True := trivial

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
    (fun x : Fin k → Fin (2 * m + 1) → Bool => (if x i e = true then (1 : F) else 0) * T A S x)
      ∈ Submodule.span F {f | ∃ A' S', Step m i A S A' S' ∧ f = T A' S'} := by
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
def zf {k l : ℕ} (v : Fin k × Fin l) (x : Fin k → Fin l → Bool) : F :=
  if x v.1 v.2 = true then 1 else 0

/-- The monomial on the set of variables `M`. -/
def mon {k l : ℕ} (M : Finset (Fin k × Fin l)) (x : Fin k → Fin l → Bool) : F := ∏ v ∈ M, zf v x

/-- Multiplying `T A S` by a monomial of degree `≤ d`, for a low block `j ∉ S`. -/
theorem monomial_mul {k m : ℕ} (d : ℕ) (j : Fin k) (A : Fin k → Finset (Fin (2 * m + 1)))
    (S : Finset (Fin k)) (hA : Valid m A) (hj : j ∉ S) (hlow : (A j).card + 2 * d ≤ m)
    (M : Finset (Fin k × Fin (2 * m + 1))) :
    M.card ≤ d → (fun x => mon (F := F) M x * T A S x)
      ∈ Submodule.span F {f | ∃ A' S', Inv m d j A M.card A' S' ∧ f = T A' S'} := by
  induction M using Finset.induction_on with
  | empty =>
    intro _
    have e : (fun x => mon (F := F) (∅ : Finset (Fin k × Fin (2 * m + 1))) x * T A S x) = T A S := by
      funext x; simp [mon]
    rw [e]
    apply Submodule.subset_span
    refine ⟨A, S, ⟨hA, hj, by simp, Or.inl ⟨fun i => Iff.rfl, by simp⟩⟩, rfl⟩
  | insert v M hv ih =>
    intro hcard
    rw [Finset.card_insert_of_notMem hv] at hcard ⊢
    have ih' := ih (by omega)
    have e : (fun x => mon (F := F) (insert v M) x * T A S x)
        = fun x => zf (F := F) v x * (mon (F := F) M x * T A S x) := by
      funext x; unfold mon; rw [Finset.prod_insert hv]; ring
    rw [e]
    apply mul_span (zf (F := F) v) _ _ _ _ ih'
    rintro g ⟨A', S', hinv, rfl⟩
    refine Submodule.span_mono ?_ (onevar v.1 v.2 A' S' hinv.1)
    rintro f ⟨A'', S'', hstep, rfl⟩
    exact ⟨A'', S'', inv_step m d j v.1 A A' A'' M.card S' S'' hlow (by omega) hinv hstep, rfl⟩

/-! Part 4: the agreement-set interpolation lemma over a field. -/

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
    (c : Finset (Fin k × Fin (2 * m + 1)) → F) (hc : ∀ M, d < M.card → c M = 0) :
    (fun x => (∑ M, c M * mon M x) * T (F := F) A S x)
      ∈ Submodule.span F {f | ∃ A' S', FinP m d j A A' S' ∧ f = T A' S'} := by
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

/-- The XOR of the majorities of the blocks in `S`, as an element of `F`. -/
def xr {k l : ℕ} (S : Finset (Fin k)) (x : Fin k → Fin l → Bool) : F :=
  if Odd (S.filter fun i => maj (x i) = true).card then 1 else 0

theorem xr_sq {k l : ℕ} (S : Finset (Fin k)) (x : Fin k → Fin l → Bool) :
    xr (F := F) S x * xr S x = xr S x := by
  unfold xr; split_ifs <;> simp

theorem xr_insert {k l : ℕ} (a : Fin k) (S : Finset (Fin k)) (ha : a ∉ S) (x : Fin k → Fin l → Bool) :
    xr (F := F) (insert a S) x = mj a x + xr S x - 2 * mj a x * xr S x := by
  unfold xr mj
-- github.com/jkivilin/pequalnp-related-findings · caxm-chlltv/ChlltvField.lean · wm__gh_jkivilin_c44eb800_2
  by_cases hm : maj (x a) = true
  · have hf : ((insert a S).filter fun i => maj (x i) = true)
        = insert a (S.filter fun i => maj (x i) = true) := by
      rw [Finset.filter_insert]; simp [hm]
    have hna : a ∉ S.filter fun i => maj (x i) = true := fun h => ha (Finset.mem_filter.mp h).1
    rw [hf, Finset.card_insert_of_notMem hna]
    by_cases ho : Odd (S.filter fun i => maj (x i) = true).card
    · have : ¬ Odd ((S.filter fun i => maj (x i) = true).card + 1) := by
        rw [Nat.not_odd_iff_even]; exact ho.add_one
      simp only [this, ho, hm, ite_true, ite_false]; ring
    · have : Odd ((S.filter fun i => maj (x i) = true).card + 1) :=
        (Nat.not_odd_iff_even.mp ho).add_one
      simp only [this, ho, hm, ite_true, ite_false]; ring
  · have hf : ((insert a S).filter fun i => maj (x i) = true) = S.filter fun i => maj (x i) = true := by
      rw [Finset.filter_insert]; simp [hm]
    rw [hf]
    simp only [hm, Bool.false_eq_true, ite_false]; ring

/-- `xr S · T A S₀` is a combination of `T A S''` with `j ∉ S''`, when `j ∉ S` and `j ∉ S₀`. -/
theorem xrT {k l : ℕ} (j : Fin k) (A : Fin k → Finset (Fin l)) (S₀ : Finset (Fin k)) (hj0 : j ∉ S₀)
    (S : Finset (Fin k)) :
    j ∉ S → (fun x => xr (F := F) S x * T A S₀ x)
      ∈ Submodule.span F {f | ∃ S'' : Finset (Fin k), j ∉ S'' ∧ f = T A S''} := by
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have e : (fun x => xr (F := F) (∅ : Finset (Fin k)) x * T A S₀ x) = 0 := by
      funext x; simp [xr]
    rw [e]; exact Submodule.zero_mem _
  | insert a S ha ih =>
    intro hj
    rw [Finset.mem_insert, not_or] at hj
    have ih' := ih hj.2
    have hmul : (fun x => mj (F := F) a x * (xr S x * T A S₀ x))
        ∈ Submodule.span F {f | ∃ S'' : Finset (Fin k), j ∉ S'' ∧ f = T A S''} := by
      apply mul_span (mj (F := F) a) _ _ _ _ ih'
      rintro g ⟨S'', hS'', rfl⟩
      apply Submodule.subset_span
      refine ⟨insert a S'', ?_, ?_⟩
      · rw [Finset.mem_insert, not_or]; exact ⟨hj.1, hS''⟩
      · funext x; rw [T_insert]
    have hgen : (T (F := F) A (insert a S₀)) ∈ Submodule.span F
        {f | ∃ S'' : Finset (Fin k), j ∉ S'' ∧ f = T A S''} := by
      apply Submodule.subset_span
      exact ⟨insert a S₀, by rw [Finset.mem_insert, not_or]; exact ⟨hj.1, hj0⟩, rfl⟩
    have e : (fun x => xr (F := F) (insert a S) x * T A S₀ x)
        = T A (insert a S₀) + (fun x => xr S x * T A S₀ x)
          - (2 : F) • (fun x => mj a x * (xr S x * T A S₀ x)) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [xr_insert a S ha, T_insert]; ring
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hgen ih') (Submodule.smul_mem _ _ hmul)

/-- The span of the allowed basis functions. -/
def RSpan (m d k : ℕ) : Submodule F ((Fin k → Fin (2 * m + 1) → Bool) → F) :=
  Submodule.span F {f | ∃ A S, Valid m A ∧ Allowed m d A S ∧ f = T A S}

/-- `f` agrees with a combination of allowed basis functions wherever `P` equals the XOR of the majorities. -/
def AgreeR (m d : ℕ) {k : ℕ} (P f : (Fin k → Fin (2 * m + 1) → Bool) → F) : Prop :=
  ∃ r ∈ RSpan (F := F) m d k, ∀ x, P x = xr Finset.univ x → f x = r x

private theorem wm__gh_jkivilin_c44eb800_2 : True := trivial

theorem agree_span (m d : ℕ) {k : ℕ} (P : (Fin k → Fin (2 * m + 1) → Bool) → F)
    (G : Set ((Fin k → Fin (2 * m + 1) → Bool) → F)) (hG : ∀ g ∈ G, AgreeR m d P g)
    (f : (Fin k → Fin (2 * m + 1) → Bool) → F) (hf : f ∈ Submodule.span F G) :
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

theorem agree_mul_span (m d : ℕ) {k : ℕ} (P : (Fin k → Fin (2 * m + 1) → Bool) → F)
    (G : Set ((Fin k → Fin (2 * m + 1) → Bool) → F))
    (hG : ∀ g ∈ G, AgreeR m d P (fun x => P x * g x))
    (f : (Fin k → Fin (2 * m + 1) → Bool) → F) (hf : f ∈ Submodule.span F G) :
    AgreeR m d P (fun x => P x * f x) := by
  have h1 := mul_span P G {h | ∃ g ∈ G, h = fun x => P x * g x}
    (fun g hg => Submodule.subset_span ⟨g, hg, rfl⟩) f hf
  apply agree_span m d P _ _ _ h1
  rintro h ⟨g, hg, rfl⟩
  exact hG g hg

/-- Lemma 3.6 for basis functions, by strong induction on the weight. -/
theorem lemma36_T {k m : ℕ} (d : ℕ) (P : (Fin k → Fin (2 * m + 1) → Bool) → F)
    (c : Finset (Fin k × Fin (2 * m + 1)) → F) (hc : ∀ M, d < M.card → c M = 0)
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
      have hallow : ∀ S'' : Finset (Fin k), j ∉ S'' → Allowed m d A S'' := by
        intro S'' hS'' j' hj'min
        rw [hmin] at hj'min
        have hjj : j = j' := WithTop.coe_injective hj'min
        rw [← hjj]; exact hS''
      -- P times a basis function with the same A and without h_j
      have hPT : ∀ S'' : Finset (Fin k), j ∉ S'' → AgreeR m d P (fun x => P x * T A S'' x) := by
        intro S'' hS''
        have hmem := poly_mul (F := F) d j A S'' hA hS'' hjlow c hc
        have e : (fun x => P x * T A S'' x)
            = fun x => (∑ M, c M * mon M x) * T A S'' x := by funext x; rw [hP x]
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
      have hr : (fun x => xr (F := F) (Finset.univ.erase j) x * T A (S.erase j) x)
          ∈ Submodule.span F {f | ∃ S'' : Finset (Fin k), j ∉ S'' ∧ f = T A S''} :=
        xrT j A (S.erase j) hj0 (Finset.univ.erase j) (Finset.notMem_erase j _)
      have hg1 : (fun x => (1 - 2 * xr (F := F) (Finset.univ.erase j) x) * T A (S.erase j) x)
          ∈ Submodule.span F {f | ∃ S'' : Finset (Fin k), j ∉ S'' ∧ f = T A S''} := by
        have e : (fun x => (1 - 2 * xr (F := F) (Finset.univ.erase j) x) * T A (S.erase j) x)
            = T A (S.erase j) - (2 : F) • (fun x => xr (Finset.univ.erase j) x * T A (S.erase j) x) := by
          funext x
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨S.erase j, hj0, rfl⟩)
          (Submodule.smul_mem _ _ hr)
      have a1 := agree_mul_span m d P _ (by
        rintro g ⟨S'', hS'', rfl⟩; exact hPT S'' hS'') _ hg1
      have a2 := agree_span m d P _ (by
        rintro g ⟨S'', hS'', rfl⟩
        exact ⟨T A S'', Submodule.subset_span ⟨A, S'', hA, hallow S'' hS'', rfl⟩, fun x _ => rfl⟩) _ hr
      obtain ⟨r1, hr1, e1⟩ := a1
      obtain ⟨r2, hr2, e2⟩ := a2
      refine ⟨r1 + r2, Submodule.add_mem _ hr1 hr2, ?_⟩
      intro x hx
      have hins : xr (F := F) Finset.univ x
          = mj j x + xr (Finset.univ.erase j) x - 2 * mj j x * xr (Finset.univ.erase j) x := by
        have := xr_insert (F := F) j (Finset.univ.erase j) (Finset.notMem_erase j _) x
        rwa [Finset.insert_erase (Finset.mem_univ j)] at this
      have hPQ := hx.trans hins
      have hsq := xr_sq (F := F) (Finset.univ.erase j) x
      have hb : mj (F := F) j x
          = P x * (1 - 2 * xr (Finset.univ.erase j) x) + xr (Finset.univ.erase j) x := by
        linear_combination (-(1 - 2 * xr (F := F) (Finset.univ.erase j) x)) * hPQ
          + (2 - 4 * mj (F := F) j x) * hsq
      have hT : T (F := F) A S x = mj j x * T A (S.erase j) x := by rw [← T_insert, hS]
      have e1' : P x * ((1 - 2 * xr (F := F) (Finset.univ.erase j) x) * T A (S.erase j) x) = r1 x := e1 x hx
      have e2' : xr (F := F) (Finset.univ.erase j) x * T A (S.erase j) x = r2 x := e2 x hx
      rw [hT, hb, Pi.add_apply, ← e1', ← e2']
      ring

/-! Part 5: all functions, counting, and the correlation bound. -/

variable [DecidableEq F]

theorem card_le_of_span {α J : Type} [Fintype J] [DecidableEq J] [DecidableEq α] (E : Finset α)
    (b : J → α → F) (h : ∀ a : α → F, ∃ t : J → F, ∀ x ∈ E, a x = ∑ j, t j * b j x) :
    E.card ≤ Fintype.card J := by
  let L : (J → F) →ₗ[F] (↥E → F) :=
    { toFun := fun t x => ∑ j, t j * b j x.val
      map_add' := by
        intro s t; funext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a t; funext x; simp [Finset.mul_sum, mul_assoc] }
  have hsurj : Function.Surjective L := by
    intro a'
    obtain ⟨t, ht⟩ := h (fun x => if hx : x ∈ E then a' ⟨x, hx⟩ else 0)
    refine ⟨t, ?_⟩
    funext x
    have := ht x.val x.property
    simp only [x.property, dite_true] at this
    exact this.symm
  have hfin := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfin
  exact hfin

/-- The set of variables that are `true` in `x`. -/
def suppV {k l : ℕ} (x : Fin k → Fin l → Bool) : Finset (Fin k × Fin l) :=
  Finset.univ.filter fun v => x v.1 v.2 = true

theorem mem_suppV {k l : ℕ} (x : Fin k → Fin l → Bool) (v : Fin k × Fin l) :
    v ∈ suppV x ↔ x v.1 v.2 = true := by simp [suppV]

theorem mon_eq {k l : ℕ} (M : Finset (Fin k × Fin l)) (x : Fin k → Fin l → Bool) :
    mon (F := F) M x = if M ⊆ suppV x then 1 else 0 := by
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

/-- Every function on the cube is a multilinear polynomial over `F`. -/
theorem all_poly {k l : ℕ} (f : (Fin k → Fin l → Bool) → F) :
    ∃ c : Finset (Fin k × Fin l) → F, ∀ x, f x = ∑ M, c M * mon M x := by
  obtain ⟨c, hc⟩ := exists_anf (fun B : Finset (Fin k × Fin l) => f (indV B)) (Fintype.card (Fin k × Fin l))
  refine ⟨c, fun x => ?_⟩
  have h : ∀ M : Finset (Fin k × Fin l), c M * mon M x = if M ⊆ suppV x then c M else 0 := by
    intro M; rw [mon_eq]; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun M _ => h M), ← Finset.sum_filter]
  have hset : (Finset.univ.filter fun M : Finset (Fin k × Fin l) => M ⊆ suppV x) = (suppV x).powerset := by
    ext M; rw [Finset.mem_filter, Finset.mem_powerset]; simp
  rw [hset, hc (suppV x) (Finset.card_le_univ _), indV_suppV]

theorem mon_mul_valid {k m : ℕ} (A : Fin k → Finset (Fin (2 * m + 1))) (S : Finset (Fin k))
    (hA : Valid m A) (M : Finset (Fin k × Fin (2 * m + 1))) :
    (fun x => mon (F := F) M x * T A S x)
      ∈ Submodule.span F {f | ∃ A' S', Valid m A' ∧ f = T A' S'} := by
-- github.com/jkivilin/pequalnp-related-findings · caxm-chlltv/ChlltvField.lean · wm__gh_jkivilin_c44eb800_3
  induction M using Finset.induction_on with
  | empty =>
    have e : (fun x => mon (F := F) (∅ : Finset (Fin k × Fin (2 * m + 1))) x * T A S x) = T A S := by
      funext x; simp [mon]
    rw [e]
    exact Submodule.subset_span ⟨A, S, hA, rfl⟩
  | insert v M hv ih =>
    have e : (fun x => mon (F := F) (insert v M) x * T A S x)
        = fun x => zf (F := F) v x * (mon M x * T A S x) := by
      funext x; unfold mon; rw [Finset.prod_insert hv]; ring
    rw [e]
    apply mul_span (zf (F := F) v) _ _ _ _ ih
    rintro g ⟨A', S', hV, rfl⟩
    refine Submodule.span_mono ?_ (onevar v.1 v.2 A' S' hV)
    rintro f ⟨A'', S'', hstep, rfl⟩
    exact ⟨A'', S'', hstep.1, rfl⟩

private theorem wm__gh_jkivilin_c44eb800_3 : True := trivial

theorem T_empty {k l : ℕ} (x : Fin k → Fin l → Bool) :
    T (F := F) (fun _ => (∅ : Finset (Fin l))) (∅ : Finset (Fin k)) x = 1 := by
  simp [T, bm, hS]

/-- The paper's Lemma 3.6 over `F`. -/
theorem lemma36 {k m : ℕ} (d : ℕ) (P : (Fin k → Fin (2 * m + 1) → Bool) → F)
    (c : Finset (Fin k × Fin (2 * m + 1)) → F) (hc : ∀ M, d < M.card → c M = 0)
    (hP : ∀ x, P x = ∑ M, c M * mon M x) (a : (Fin k → Fin (2 * m + 1) → Bool) → F) :
    AgreeR m d P a := by
  have hspan : a ∈ Submodule.span F
      {f | ∃ (A' : Fin k → Finset (Fin (2 * m + 1))) (S' : Finset (Fin k)), Valid m A' ∧ f = T A' S'} := by
    obtain ⟨ca, hca⟩ := all_poly a
    have e : a = ∑ M, ca M • (fun x => mon (F := F) M x * T (fun _ => (∅ : Finset (Fin (2 * m + 1)))) ∅ x) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, T_empty, mul_one]
      exact hca x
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

theorem agree_card_le {k m : ℕ} (d : ℕ) (P : (Fin k → Fin (2 * m + 1) → Bool) → F)
    (c : Finset (Fin k × Fin (2 * m + 1)) → F) (hc : ∀ M, d < M.card → c M = 0)
    (hP : ∀ x, P x = ∑ M, c M * mon M x)
    (J : Finset ((Fin k → Finset (Fin (2 * m + 1))) × Finset (Fin k)))
    (hJ : ∀ A S, Valid m A → Allowed m d A S → (A, S) ∈ J) :
    (Finset.univ.filter fun x : Fin k → Fin (2 * m + 1) → Bool => P x = xr Finset.univ x).card ≤ J.card := by
  classical
  have h := card_le_of_span (F := F)
    (Finset.univ.filter fun x : Fin k → Fin (2 * m + 1) → Bool => P x = xr Finset.univ x)
    (fun p : ↥J => T p.val.1 p.val.2) ?_
  · simpa using h
  · intro a
    obtain ⟨r, hr, hagree⟩ := lemma36 d P c hc hP a
    have hr' : r ∈ Submodule.span F (Set.range fun p : ↥J => T (F := F) p.val.1 p.val.2) := by
      refine Submodule.span_mono ?_ hr
      rintro f ⟨A, S, hV, hal, rfl⟩
      exact ⟨⟨(A, S), hJ A S hV hal⟩, rfl⟩
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hr'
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

theorem agree_bound {k m : ℕ} (d : ℕ) (P : (Fin k → Fin (2 * m + 1) → Bool) → F)
    (c : Finset (Fin k × Fin (2 * m + 1)) → F) (hc : ∀ M, d < M.card → c M = 0)
    (hP : ∀ x, P x = ∑ M, c M * mon M x) :
    2 * (Finset.univ.filter fun x : Fin k → Fin (2 * m + 1) → Bool => P x = xr Finset.univ x).card
      ≤ 2 ^ (k * (2 * m + 1)) + 2 ^ k * (highB m d).card ^ k := by
  classical
  have hle := agree_card_le (F := F) d P c hc hP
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


/-- The sign of a bit: `-1` for `true`, `1` for `false`. -/
def sg (b : Bool) : ℤ := if b then -1 else 1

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
def xorMaj {k l : ℕ} (x : Fin k → Fin l → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i => maj (x i) = true).card)

/-- `|Σ_x (-1)^(g(x) + XOR of majorities)| ≤ (2N)^k` for Boolean `g` given on the cube by a multilinear
polynomial over `F` of degree ≤ `d`. -/
theorem corr_blocks_c {k m : ℕ} (d : ℕ) (g : (Fin k → Fin (2 * m + 1) → Bool) → Bool)
    (c : Finset (Fin k × Fin (2 * m + 1)) → F) (hc : ∀ M, d < M.card → c M = 0)
-- github.com/jkivilin/pequalnp-related-findings · caxm-chlltv/ChlltvField.lean · wm__gh_jkivilin_c44eb800_4
    (hP : ∀ x, (if g x = true then (1 : F) else 0) = ∑ M, c M * mon M x) :
    |∑ x, sg (g x) * sg (xorMaj x)| ≤ ((2 ^ k * (highB m d).card ^ k : ℕ) : ℤ) := by
  have hcardX : Fintype.card (Fin k → Fin (2 * m + 1) → Bool) = 2 ^ (k * (2 * m + 1)) := by
    simp [← pow_mul, mul_comm]
  have b1 := agree_bound d (fun x => if g x = true then (1 : F) else 0) c hc hP
  have b2 := agree_bound d (fun x => 1 - (if g x = true then (1 : F) else 0))
    (fun M => (if M = ∅ then 1 else 0) - c M)
    (by
      intro M hM
      have hne : M ≠ ∅ := by
        intro h; rw [h] at hM; simp at hM
      rw [hc M hM]; simp [hne])
    (by
      intro x
      have h0 : ∀ M : Finset (Fin k × Fin (2 * m + 1)),
          ((if M = ∅ then 1 else 0) - c M) * mon M x = (if M = ∅ then mon (F := F) M x else 0) - c M * mon M x := by
        intro M; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun M _ => h0 M), Finset.sum_sub_distrib, ← hP x]
      simp [mon])
  have e1 : (Finset.univ.filter fun x : Fin k → Fin (2 * m + 1) → Bool => g x = xorMaj x)
      = Finset.univ.filter fun x => (if g x = true then (1 : F) else 0) = xr Finset.univ x := by
    apply Finset.filter_congr
    intro x _
    unfold xorMaj xr
    by_cases ho : Odd (Finset.univ.filter fun i => maj (x i) = true).card <;> cases g x <;> simp [ho]
  have e2 : (Finset.univ.filter fun x : Fin k → Fin (2 * m + 1) → Bool => ¬ g x = xorMaj x)
      = Finset.univ.filter fun x => 1 - (if g x = true then (1 : F) else 0) = xr Finset.univ x := by
    apply Finset.filter_congr
    intro x _
    unfold xorMaj xr
    by_cases ho : Odd (Finset.univ.filter fun i => maj (x i) = true).card <;> cases g x <;> simp [ho]
  apply corr2
  · rw [e1, hcardX]; exact b1
  · rw [e2, hcardX]; exact b2

private theorem wm__gh_jkivilin_c44eb800_4 : True := trivial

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


/-- Theorem 1 of arXiv 2609.28839v2 over an arbitrary field, with the paper's constant. -/
theorem corr_blocks_sharp {k m : ℕ} (d : ℕ) (g : (Fin k → Fin (2 * m + 1) → Bool) → Bool)
    (c : Finset (Fin k × Fin (2 * m + 1)) → F) (hc : ∀ M, d < M.card → c M = 0)
    (hP : ∀ x, (if g x = true then (1 : F) else 0) = ∑ M, c M * mon M x) :
    ((∑ x, sg (g x) * sg (xorMaj x) : ℤ) : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ^ k * Real.pi ^ k
      ≤ 2 ^ k * (4 * (d : ℝ)) ^ (2 * k) * 4 ^ (k * (2 * m + 1)) := by
  have h1 := corr_blocks_c d g c hc hP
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
  have hk : (((2 * m + 1).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) * Real.pi) ^ k
      ≤ (2 * 4 ^ (2 * m + 1)) ^ k := pow_le_pow_left₀ (by positivity) (central_pi m) k
  have hpi := Real.pi_pos
  calc ((∑ x, sg (g x) * sg (xorMaj x) : ℤ) : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ^ k * Real.pi ^ k
      ≤ ((4 * (d : ℝ) * ((2 * m + 1).choose m : ℝ)) ^ k) ^ 2 * (2 * (m : ℝ) + 1) ^ k * Real.pi ^ k := by
        gcongr
    _ = (4 * (d : ℝ)) ^ (2 * k) * (((2 * m + 1).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) * Real.pi) ^ k :=
        alg_pow _ _ _ _ k
    _ ≤ (4 * (d : ℝ)) ^ (2 * k) * (2 * 4 ^ (2 * m + 1)) ^ k :=
        mul_le_mul_of_nonneg_left hk (by positivity)
    _ = 2 ^ k * (4 * (d : ℝ)) ^ (2 * k) * 4 ^ (k * (2 * m + 1)) := by
        rw [mul_pow 2, ← pow_mul, mul_comm (2 * m + 1) k]; ring

end SP265

/-- Theorem 1 of Chattopadhyay, Hatami, Lee, Lovett, Tal, Viola (arXiv 2609.28839v2) over an arbitrary
field `F`, with the paper's constant. `g` is a Boolean function on `k` blocks of `l = 2m + 1` bits which on the
cube is given by a multilinear polynomial over `F` of degree ≤ `d` (coefficients `c M` on the monomials
`∏_{v ∈ M} x_v`, zero when `|M| > d`). Then
`(Σ_x (-1)^(g(x) + XOR of the block majorities))² · l^k · π^k ≤ 2^k · (4d)^(2k) · 4^(kl)`,
i.e. the correlation is at most `(√(2/π) · 4d/√l)^k`. -/
theorem X (F : Type) [Field F] (k m d : ℕ) (g : (Fin k → Fin (2 * m + 1) → Bool) → Bool)
    (c : Finset (Fin k × Fin (2 * m + 1)) → F) (hc : ∀ M, d < M.card → c M = 0)
    (hP : ∀ x, (if g x = true then (1 : F) else 0)
      = ∑ M, c M * ∏ v ∈ M, (if x v.1 v.2 = true then (1 : F) else 0)) :
    ((∑ x, SP265.sg (g x) * SP265.sg (SP265.xorMaj x) : ℤ) : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ^ k * Real.pi ^ k
      ≤ 2 ^ k * (4 * (d : ℝ)) ^ (2 * k) * 4 ^ (k * (2 * m + 1)) := by
  classical
  exact SP265.corr_blocks_sharp d g c hc hP

#print axioms X

-- End of caxm-chlltv/ChlltvField.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_c44eb800
