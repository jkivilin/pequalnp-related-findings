import Mathlib

/-
  log-rank/lean/LogRank.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_94542196.
-/

/-!
# The log-rank lower bound for deterministic communication

A protocol tree of depth `D` for `f : X → Y → Bool` has at most `2^D` leaves; the inputs reaching
a leaf form a rectangle on which the output is constant; the rectangles partition `X × Y`. So
the communication matrix is a sum of rank-one matrices, one for each leaf with output 1, and
`rank M_f ≤ 2^D` over any field (Mehlhorn and Schmidt 1982).
-/

namespace SP55

/-- A deterministic protocol tree: at an `alice` node Alice sends the bit `a x`, at a `bob`
node Bob sends `b y`; the bit 0 goes to the first subtree, 1 to the second. -/
inductive Prot (X Y Z : Type*) : Type _
  | leaf (z : Z) : Prot X Y Z
  | alice (a : X → Bool) (l r : Prot X Y Z) : Prot X Y Z
  | bob (b : Y → Bool) (l r : Prot X Y Z) : Prot X Y Z

variable {X Y Z : Type*}

namespace Prot

/-- The output on the inputs `x`, `y`. -/
def run : Prot X Y Z → X → Y → Z
  | leaf z, _, _ => z
  | alice a l r, x, y => if a x then run r x y else run l x y
  | bob b l r, x, y => if b y then run r x y else run l x y

/-- The number of bits sent in the worst case. -/
def depth : Prot X Y Z → ℕ
  | leaf _ => 0
  | alice _ l r => max (depth l) (depth r) + 1
  | bob _ l r => max (depth l) (depth r) + 1

def leaves : Prot X Y Z → ℕ
  | leaf _ => 1
  | alice _ l r => leaves l + leaves r
  | bob _ l r => leaves l + leaves r

/-- The number of leaves with output 1. -/
def ones : Prot X Y Bool → ℕ
  | leaf z => z.toNat
  | alice _ l r => ones l + ones r
  | bob _ l r => ones l + ones r

/-- The number of leaves with output 0. -/
def zeros : Prot X Y Bool → ℕ
  | leaf z => (!z).toNat
  | alice _ l r => zeros l + zeros r
  | bob _ l r => zeros l + zeros r

/-- The leaf rectangles below the rectangle `A × B`, each with its output. -/
def rects : Prot X Y Z → (X → Bool) → (Y → Bool) → List ((X → Bool) × (Y → Bool) × Z)
  | leaf z, A, B => [(A, B, z)]
  | alice a l r, A, B =>
      rects l (fun x => A x && !a x) B ++ rects r (fun x => A x && a x) B
  | bob b l r, A, B =>
      rects l A (fun y => B y && !b y) ++ rects r A (fun y => B y && b y)

/-- The protocol computes `f`. -/
def Computes (P : Prot X Y Z) (f : X → Y → Z) : Prop := ∀ x y, run P x y = f x y

theorem leaves_le (P : Prot X Y Z) : leaves P ≤ 2 ^ depth P := by
  induction P with
  | leaf z => simp [leaves, depth]
  | alice a l r ihl ihr =>
    have h1 : 2 ^ depth l ≤ 2 ^ max (depth l) (depth r) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ depth r ≤ 2 ^ max (depth l) (depth r) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leaves, depth, pow_succ]
    omega
  | bob b l r ihl ihr =>
    have h1 : 2 ^ depth l ≤ 2 ^ max (depth l) (depth r) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ depth r ≤ 2 ^ max (depth l) (depth r) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leaves, depth, pow_succ]
    omega

theorem rects_length (P : Prot X Y Z) (A : X → Bool) (B : Y → Bool) :
    (rects P A B).length = leaves P := by
  induction P generalizing A B with
  | leaf z => rfl
  | alice a l r ihl ihr => simp [rects, leaves, ihl, ihr]
  | bob b l r ihl ihr => simp [rects, leaves, ihl, ihr]

theorem leaves_eq (P : Prot X Y Bool) : leaves P = ones P + zeros P := by
  induction P with
  | leaf z => cases z <;> rfl
  | alice a l r ihl ihr => simp only [leaves, ones, zeros, ihl, ihr]; omega
  | bob b l r ihl ihr => simp only [leaves, ones, zeros, ihl, ihr]; omega

theorem ones_rects (P : Prot X Y Bool) (A : X → Bool) (B : Y → Bool) :
    ((rects P A B).filter (fun R => R.2.2)).length = ones P := by
  induction P generalizing A B with
  | leaf z => cases z <;> rfl
  | alice a l r ihl ihr => simp [rects, ones, ihl, ihr]
  | bob b l r ihl ihr => simp [rects, ones, ihl, ihr]

theorem zeros_pos (P : Prot X Y Bool) (x : X) (y : Y) (h : run P x y = false) : 0 < zeros P := by
  induction P with
  | leaf z => simp only [run] at h; simp [zeros, h]
  | alice a l r ihl ihr =>
    simp only [run] at h
    simp only [zeros]
    cases ha : a x <;> simp only [ha] at h
    · have := ihl (by simpa using h); omega
    · have := ihr (by simpa using h); omega
  | bob b l r ihl ihr =>
    simp only [run] at h
    simp only [zeros]
    cases hb : b y <;> simp only [hb] at h
    · have := ihl (by simpa using h); omega
    · have := ihr (by simpa using h); omega

/-- Leaf rectangles lie inside the starting rectangle, and the output is constant on each. -/
theorem rects_mono (P : Prot X Y Z) (A : X → Bool) (B : Y → Bool) :
    ∀ R ∈ rects P A B, ∀ x y, R.1 x = true → R.2.1 y = true →
      A x = true ∧ B y = true ∧ run P x y = R.2.2 := by
  induction P generalizing A B with
  | leaf z =>
    intro R hR x y hx hy
    simp only [rects, List.mem_singleton] at hR
    subst hR
    exact ⟨hx, hy, rfl⟩
  | alice a l r ihl ihr =>
    intro R hR x y hx hy
    simp only [rects, List.mem_append] at hR
    rcases hR with hR | hR
    · obtain ⟨h1, h2, h3⟩ := ihl _ _ R hR x y hx hy
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact ⟨h1.1, h2, by simp [run, h1.2, h3]⟩
    · obtain ⟨h1, h2, h3⟩ := ihr _ _ R hR x y hx hy
      simp only [Bool.and_eq_true] at h1
      exact ⟨h1.1, h2, by simp [run, h1.2, h3]⟩
  | bob b l r ihl ihr =>
    intro R hR x y hx hy
    simp only [rects, List.mem_append] at hR
    rcases hR with hR | hR
    · obtain ⟨h1, h2, h3⟩ := ihl _ _ R hR x y hx hy
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
      exact ⟨h1, h2.1, by simp [run, h2.2, h3]⟩
    · obtain ⟨h1, h2, h3⟩ := ihr _ _ R hR x y hx hy
      simp only [Bool.and_eq_true] at h2
      exact ⟨h1, h2.1, by simp [run, h2.2, h3]⟩

/-- The leaf rectangles partition the starting rectangle: a point of `A × B` lies in exactly one
of them, a point outside in none. -/
theorem rects_partition (P : Prot X Y Z) (A : X → Bool) (B : Y → Bool) (x : X) (y : Y) :
    ((rects P A B).filter (fun R => R.1 x && R.2.1 y)).length = if A x && B y then 1 else 0 := by
  induction P generalizing A B with
  | leaf z => cases hA : A x <;> cases hB : B y <;> simp [rects, hA, hB]
  | alice a l r ihl ihr =>
    simp only [rects, List.filter_append, List.length_append, ihl, ihr]
    cases a x <;> cases A x <;> cases B y <;> simp
  | bob b l r ihl ihr =>
    simp only [rects, List.filter_append, List.length_append, ihl, ihr]
    cases b y <;> cases A x <;> cases B y <;> simp

end Prot

open Prot

variable (F : Type*) [Field F]

/-- The communication matrix of `f`, with entries 0 and 1 in `F`. -/
def commMatrix (f : X → Y → Bool) : Matrix X Y F := Matrix.of (fun x y => if f x y then 1 else 0)

/-- The 0/1 vector of a set. -/
def ind {W : Type*} (A : W → Bool) : W → F := fun w => if A w then 1 else 0

/-- The matrix of a rectangle with output 1; zero for output 0. -/
def rk1 (R : (X → Bool) × (Y → Bool) × Bool) : Matrix X Y F :=
  if R.2.2 then Matrix.vecMulVec (ind F R.1) (ind F R.2.1) else 0

/-- The matrix of `f` restricted to `A × B` is the sum of the matrices of the leaf rectangles
with output 1. -/
theorem rect_sum (P : Prot X Y Bool) (A : X → Bool) (B : Y → Bool) :
    commMatrix F (fun x y => A x && B y && run P x y) = ((rects P A B).map (rk1 F)).sum := by
  induction P generalizing A B with
  | leaf z =>
    ext x y
    cases z <;> cases hA : A x <;> cases hB : B y <;>
      simp [rects, rk1, run, commMatrix, Matrix.vecMulVec_apply, ind, hA, hB]
  | alice a l r ihl ihr =>
    simp only [rects, List.map_append, List.sum_append]
    rw [← ihl, ← ihr]
    ext x y
    simp only [commMatrix, Matrix.of_apply, Matrix.add_apply, run]
    by_cases ha : a x = true <;> simp [ha]
  | bob b l r ihl ihr =>
    simp only [rects, List.map_append, List.sum_append]
    rw [← ihl, ← ihr]
    ext x y
    simp only [commMatrix, Matrix.of_apply, Matrix.add_apply, run]
    by_cases hb : b y = true <;> simp [hb]

variable [Fintype Y]

theorem rank_add_le (A B : Matrix X Y F) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have h : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_list (ℓ : List ((X → Bool) × (Y → Bool) × Bool)) :
    (ℓ.map (rk1 F)).sum.rank ≤ (ℓ.filter (fun R => R.2.2)).length := by
  induction ℓ with
  | nil => simp
  | cons R t ih =>
    rw [List.map_cons, List.sum_cons]
    refine le_trans (rank_add_le F _ _) ?_
    cases hz : R.2.2 with
    | false =>
      have : rk1 F R = 0 := by simp [rk1, hz]
      rw [this, Matrix.rank_zero, List.filter_cons_of_neg (by simp [hz])]
      omega
    | true =>
      have : rk1 F R = Matrix.vecMulVec (ind F R.1) (ind F R.2.1) := by simp [rk1, hz]
      have h1 := Matrix.rank_vecMulVec_le (ind F R.1) (ind F R.2.1)
      rw [this, List.filter_cons_of_pos (by simp [hz]), List.length_cons]
      omega

/-- The rank of the communication matrix is at most the number of leaves with output 1. -/
theorem rank_le_ones (P : Prot X Y Bool) (f : X → Y → Bool) (h : P.Computes f) :
    (commMatrix F f).rank ≤ ones P := by
  have e : commMatrix F f = commMatrix F (fun x y => (fun _ => true) x && (fun _ => true) y
      && run P x y) := by
    ext x y
    simp [commMatrix, h x y]
  rw [e, rect_sum, ← ones_rects P (fun _ => true) (fun _ => true)]
  exact rank_list F _

/-- The log-rank lower bound: `rank M_f ≤ 2^D` for a protocol of depth `D`. -/
theorem log_rank (P : Prot X Y Bool) (f : X → Y → Bool) (h : P.Computes f) :
    (commMatrix F f).rank ≤ 2 ^ depth P := by
  have h1 := rank_le_ones F P f h
  have h2 := leaves_eq P
  have h3 := leaves_le P
  omega

/-- The same, as a bound on the number of bits. -/
theorem log_rank_bits (P : Prot X Y Bool) (f : X → Y → Bool) (h : P.Computes f) :
    Nat.clog 2 (commMatrix F f).rank ≤ depth P :=
-- github.com/jkivilin/pequalnp-related-findings · log-rank/lean/LogRank.lean · wm__gh_jkivilin_94542196_1
  Nat.clog_le_of_le_pow (log_rank F P f h)

/-- If `f` takes the value 0 somewhere, one more leaf is needed. -/
theorem log_rank_succ (P : Prot X Y Bool) (f : X → Y → Bool) (h : P.Computes f)
    (x : X) (y : Y) (hxy : f x y = false) : (commMatrix F f).rank + 1 ≤ 2 ^ depth P := by
  have h1 := rank_le_ones F P f h
  have h2 := leaves_eq P
  have h3 := leaves_le P
  have h4 := zeros_pos P x y (by rw [h x y]; exact hxy)
  omega

/-! ## Checks: equality and the order on `Fin N` -/

omit [Fintype Y] in
theorem comm_eq [DecidableEq Y] : commMatrix F (fun x y : Y => decide (x = y)) = 1 := by
  ext x y
  by_cases h : x = y <;> simp [commMatrix, Matrix.one_apply, h]

/-- Equality on a set with `N ≥ 2` elements needs more than `log₂ N` bits. -/
theorem eq_lower [DecidableEq Y] (P : Prot Y Y Bool)
    (h : P.Computes (fun x y => decide (x = y))) (x y : Y) (hxy : x ≠ y) :
    Fintype.card Y + 1 ≤ 2 ^ depth P := by
  have := log_rank_succ ℚ P _ h x y (by simp [hxy])
  rwa [comm_eq, Matrix.rank_one] at this

/-- Equality on `n ≥ 1` bits needs `n + 1` bits of communication. -/
theorem eq_bits (n : ℕ) (hn : 0 < n) (P : Prot (Fin n → Bool) (Fin n → Bool) Bool)
    (h : P.Computes (fun x y => decide (x = y))) : n + 1 ≤ depth P := by
  have hne : (fun _ : Fin n => true) ≠ (fun _ : Fin n => false) := by
    intro he
    have := congrFun he ⟨0, hn⟩
    simp at this
  have h1 := eq_lower P h _ _ hne
  have h2 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [h2] at h1
  by_contra hlt
  have h3 : 2 ^ depth P ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem wm__gh_jkivilin_94542196_1 : True := trivial

theorem le_det (N : ℕ) : (commMatrix ℚ (fun x y : Fin N => decide (x ≤ y))).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [commMatrix]
  · intro i j hij
    have : ¬ i ≤ j := not_le.mpr hij
    simp [commMatrix, this]

/-- The order `x ≤ y` on `N ≥ 2` numbers needs more than `log₂ N` bits. -/
theorem le_lower (N : ℕ) (hN : 2 ≤ N) (P : Prot (Fin N) (Fin N) Bool)
    (h : P.Computes (fun x y => decide (x ≤ y))) : N + 1 ≤ 2 ^ depth P := by
  have hr : (commMatrix ℚ (fun x y : Fin N => decide (x ≤ y))).rank = N := by
    have hu : IsUnit (commMatrix ℚ (fun x y : Fin N => decide (x ≤ y))) := by
      rw [Matrix.isUnit_iff_isUnit_det, le_det]
      exact isUnit_one
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]
  have := log_rank_succ ℚ P _ h (⟨1, by omega⟩ : Fin N) (⟨0, by omega⟩ : Fin N)
    (by simp [Fin.le_def])
  rwa [hr] at this

end SP55

#print axioms SP55.log_rank
#print axioms SP55.log_rank_succ
#print axioms SP55.eq_bits
#print axioms SP55.le_lower
#print axioms SP55.Prot.rects_partition
#print axioms SP55.Prot.rects_mono

#print axioms SP55.log_rank
#print axioms SP55.log_rank_bits
#print axioms SP55.eq_bits
#print axioms SP55.le_lower

-- End of log-rank/lean/LogRank.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_94542196
