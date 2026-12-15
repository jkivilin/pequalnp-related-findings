import Mathlib

/-
  e1e5d782adbc/sp319/normal4.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_d42f7931.
-/

/-!
# A model of the field with 16 elements

Elements: `none` (zero) and `some e` for `g^e`, `e : Fin 15`, where `g` is a root of the polynomial over
`F_2` with bit mask 0x13. Multiplication adds exponents; addition uses the table `1 + g^d = g^(Z d)`.
The associativity check is cut into 1 blocks of 1092 values of `b`.
-/

namespace SP319.B4

/-- The table packed in base 16; digit 15 means "no value" (`1 + 1 = 0`). -/
def big : ℕ := 246507700683401295

def Z (d : Fin 15) : Option (Fin 15) :=
  if h : big / 16 ^ d.val % 16 < 15 then some ⟨big / 16 ^ d.val % 16, h⟩ else none

abbrev F : Type := Option (Fin 15)

def add : F → F → F
  | none, y => y
  | some i, none => some i
  | some i, some j => (Z (j - i)).map (i + ·)

def mul : F → F → F
  | some i, some j => some (i + j)
  | _, _ => none

def inv : F → F
  | some i => some (-i)
  | none => none

set_option maxRecDepth 100000 in
theorem comm0 : ∀ d : Fin 15, add (some 0) (some d) = add (some d) (some 0) := by decide +kernel

set_option maxRecDepth 100000 in
theorem add_self' : ∀ x : F, add x x = none := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk0 : ∀ b : Fin 15, b.val / 1092 = 0 → ∀ c : Fin 15,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

theorem assoc0 (b c : Fin 15) : add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by
  have h : b.val / 1092 < 1 := by have := b.isLt; omega
  interval_cases hq : b.val / 1092
  · exact blk0 b hq c

theorem add_none (x : F) : add x none = x := by cases x <;> rfl

theorem mul_none (x : F) : mul x none = none := by cases x <;> rfl

theorem scale (a : Fin 15) (x y : F) : mul (some a) (add x y) = add (mul (some a) x) (mul (some a) y) := by
  cases x with
  | none => rfl
  | some i =>
    cases y with
    | none => rfl
    | some j =>
      show mul (some a) ((Z (j - i)).map (i + ·)) = (Z ((a + j) - (a + i))).map ((a + i) + ·)
      rw [add_sub_add_left_eq_sub]
      cases Z (j - i) with
      | none => rfl
      | some z => show some (a + (i + z)) = some (a + i + z); rw [add_assoc]

theorem add_comm' (x y : F) : add x y = add y x := by
  cases x with
  | none => exact (add_none y).symm
  | some i =>
    cases y with
    | none => rfl
    | some j =>
      have e1 : add (some i) (some j) = mul (some i) (add (some 0) (some (j - i))) := by
        rw [scale]
        show _ = add (some (i + 0)) (some (i + (j - i)))
        rw [add_zero, add_sub_cancel]
      have e2 : add (some j) (some i) = mul (some i) (add (some (j - i)) (some 0)) := by
        rw [scale]
        show _ = add (some (i + (j - i))) (some (i + 0))
        rw [add_zero, add_sub_cancel]
      rw [e1, e2, comm0]

theorem add_assoc' (x y z : F) : add (add x y) z = add x (add y z) := by
  cases x with
  | none => rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      cases z with
      | none => rw [add_none, add_none]
      | some c =>
        have e1 : add (add (some a) (some b)) (some c) =
            mul (some a) (add (add (some 0) (some (b - a))) (some (c - a))) := by
          rw [scale, scale]
          show _ = add (add (some (a + 0)) (some (a + (b - a)))) (some (a + (c - a)))
          rw [add_zero, add_sub_cancel, add_sub_cancel]
        have e2 : add (some a) (add (some b) (some c)) =
            mul (some a) (add (some 0) (add (some (b - a)) (some (c - a)))) := by
          rw [scale, scale]
          show _ = add (some (a + 0)) (add (some (a + (b - a))) (some (a + (c - a))))
          rw [add_zero, add_sub_cancel, add_sub_cancel]
        rw [e1, e2, assoc0]

theorem mul_comm' (x y : F) : mul x y = mul y x := by
  cases x <;> cases y <;> try rfl
  rename_i i j
  show some (i + j) = some (j + i)
  rw [add_comm]

theorem mul_assoc' (x y z : F) : mul (mul x y) z = mul x (mul y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  rename_i i j l
  show some (i + j + l) = some (i + (j + l))
  rw [add_assoc]

theorem left_distrib' (x y z : F) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with
  | none => rfl
  | some a => exact scale a y z

instance : Zero F := ⟨none⟩
instance : Add F := ⟨add⟩
instance : Neg F := ⟨id⟩

instance : Field F where
  add := add
  add_assoc := add_assoc'
  zero := none
  zero_add := fun _ => rfl
  add_zero := add_none
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg := id
  neg_add_cancel := add_self'
  add_comm := add_comm'
  mul := mul
  left_distrib := left_distrib'
  right_distrib := fun x y z => by
    show mul (add x y) z = add (mul x z) (mul y z)
    rw [mul_comm', left_distrib', mul_comm' z x, mul_comm' z y]
  zero_mul := fun _ => rfl
  mul_zero := mul_none
  mul_assoc := mul_assoc'
  one := some 0
  one_mul := fun x => by
    cases x with
    | none => rfl
    | some i => show some (0 + i) = some i; rw [zero_add]
  mul_one := fun x => by
    cases x with
    | none => rfl
    | some i => show some (i + 0) = some i; rw [add_zero]
  mul_comm := mul_comm'
  inv := inv
  exists_pair_ne := ⟨none, some 0, by decide⟩
  mul_inv_cancel := fun x hx => by
    cases x with
    | none => exact absurd rfl hx
    | some i => show some (i + -i) = some 0; rw [add_neg_cancel]
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

theorem card_F : Fintype.card F = 2 ^ 4 := by
  rw [Fintype.card_option, Fintype.card_fin]; norm_num

theorem two_eq_zero : (2 : F) = 0 := by
  rw [← one_add_one_eq_two]
  exact add_self' (some 0)

instance : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero two_eq_zero

end SP319.B4

/-!
# Multipliers that respect the bitwise product (cards e1e5d782adbc, 27718ce34332)

`K` is a commutative ring and `g ^ (n + 1) = 1`. A vector of `F_2^n` is given by its support `x : Finset (Fin n)`
and stands for the element `Φ x = ∑ i ∈ x, g ^ (i + 1)`; the bitwise product of `x` and `y` is `x ∩ y`.
`shift_works`: if position `k` is outside `x` and `y`, then multiplication by `g ^ (n - k)` sends
`Φ x`, `Φ y`, `Φ (x ∩ y)` to `Φ x'`, `Φ y'`, `Φ (x' ∩ y')` for the shifted supports `x'`, `y'`.
So the point `(x, y, x ∩ y)` of the product graph stays on the graph under this multiplier.
`multipliers_distinct`: for different `k` these multipliers are different and none is `1`, if the powers
`g^0, ..., g^n` are distinct. Hence at least `1 + #{k : k ∉ x ∪ y}` multipliers work for `(x, y)`.
-/

namespace SP319

open Finset

variable {K : Type*} [CommRing K]

/-- The element with support `x`. -/
def Phi (n : ℕ) (g : K) (x : Finset (Fin n)) : K := ∑ i ∈ x, g ^ (i.val + 1)

/-- The shift of positions caused by multiplication by `g ^ (n - k)`. -/
def sig (n : ℕ) (k i : Fin n) : Fin n :=
  if h : i.val < k.val then ⟨i.val + (n - k.val), by have := k.isLt; omega⟩
  else if h' : k.val < i.val then ⟨i.val - k.val - 1, by have := i.isLt; omega⟩
  else i

theorem sig_pow (n : ℕ) (g : K) (hg : g ^ (n + 1) = 1) (k i : Fin n) (hik : i ≠ k) :
    g ^ (n - k.val) * g ^ (i.val + 1) = g ^ ((sig n k i).val + 1) := by
  have hk := k.isLt
  have hi := i.isLt
  unfold sig
  by_cases h : i.val < k.val
  · rw [dif_pos h, ← pow_add]
    congr 1
    show n - k.val + (i.val + 1) = i.val + (n - k.val) + 1
    omega
  · have h' : k.val < i.val := by
      rcases Nat.lt_or_ge k.val i.val with h1 | h1
      · exact h1
      · exact absurd (Fin.ext (by omega)) hik
    rw [dif_neg h, dif_pos h', ← pow_add]
    have e : n - k.val + (i.val + 1) = (n + 1) + (i.val - k.val - 1 + 1) := by omega
    show g ^ (n - k.val + (i.val + 1)) = g ^ (i.val - k.val - 1 + 1)
    rw [e, pow_add, hg, one_mul]

theorem sig_inj (n : ℕ) (k : Fin n) (s : Finset (Fin n)) (hk : k ∉ s) : Set.InjOn (sig n k) (s : Set (Fin n)) := by
  intro i hi j hj hij
  have hik : i ≠ k := fun h => hk (h ▸ hi)
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  have hkl := k.isLt
  have hil := i.isLt
  have hjl := j.isLt
  have hv := congrArg Fin.val hij
  unfold sig at hv
  have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
  have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  apply Fin.ext
  by_cases h1 : i.val < k.val <;> by_cases h2 : j.val < k.val
  · rw [dif_pos h1, dif_pos h2] at hv
    simp only at hv
    omega
  · have h2' : k.val < j.val := by omega
    rw [dif_pos h1, dif_neg h2, dif_pos h2'] at hv
    simp only at hv
    omega
  · have h1' : k.val < i.val := by omega
    rw [dif_neg h1, dif_pos h1', dif_pos h2] at hv
    simp only at hv
    omega
-- github.com/jkivilin/pequalnp-related-findings · e1e5d782adbc/sp319/normal4.lean · wm__gh_jkivilin_d42f7931_1
  · have h1' : k.val < i.val := by omega
    have h2' : k.val < j.val := by omega
    rw [dif_neg h1, dif_pos h1', dif_neg h2, dif_pos h2'] at hv
    simp only at hv
    omega

private theorem wm__gh_jkivilin_d42f7931_1 : True := trivial

theorem mul_Phi (n : ℕ) (g : K) (hg : g ^ (n + 1) = 1) (k : Fin n) (s : Finset (Fin n)) (hk : k ∉ s) :
    g ^ (n - k.val) * Phi n g s = Phi n g (s.image (sig n k)) := by
  unfold Phi
  rw [Finset.sum_image (sig_inj n k s hk), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact sig_pow n g hg k i (fun h => hk (h ▸ hi))

/-- **The multiplier `g ^ (n - k)` respects the bitwise product at every point with a zero at position `k` in
both coordinates.** -/
theorem shift_works (n : ℕ) (g : K) (hg : g ^ (n + 1) = 1) (x y : Finset (Fin n)) (k : Fin n)
    (hkx : k ∉ x) (hky : k ∉ y) :
    ∃ x' y' : Finset (Fin n),
      g ^ (n - k.val) * Phi n g x = Phi n g x' ∧ g ^ (n - k.val) * Phi n g y = Phi n g y' ∧
      g ^ (n - k.val) * Phi n g (x ∩ y) = Phi n g (x' ∩ y') := by
  classical
  refine ⟨x.image (sig n k), y.image (sig n k), mul_Phi n g hg k x hkx, mul_Phi n g hg k y hky, ?_⟩
  have hkxy : k ∉ x ∪ y := by
    rw [Finset.mem_union]; exact fun h => h.elim hkx hky
  have hinj : Set.InjOn (sig n k) (↑(x ∪ y) : Set (Fin n)) := sig_inj n k (x ∪ y) hkxy
  rw [← Finset.image_inter_of_injOn x y (by rwa [Finset.coe_union] at hinj)]
  exact mul_Phi n g hg k (x ∩ y) (fun h => hkx (Finset.mem_inter.mp h).1)

/-- The multipliers are pairwise different and different from `1` when `g^0, ..., g^n` are distinct. -/
theorem multipliers_distinct (n : ℕ) (g : K) (hd : ∀ i j : ℕ, i ≤ n → j ≤ n → g ^ i = g ^ j → i = j) :
    Function.Injective (fun k : Fin n => g ^ (n - k.val)) ∧ ∀ k : Fin n, g ^ (n - k.val) ≠ 1 := by
  refine ⟨fun k l h => ?_, fun k h => ?_⟩
  · have := hd (n - k.val) (n - l.val) (Nat.sub_le _ _) (Nat.sub_le _ _) h
    have hk := k.isLt
    have hl := l.isLt
    exact Fin.ext (by omega)
  · have := hd (n - k.val) 0 (Nat.sub_le _ _) (Nat.zero_le _) (by rw [h, pow_zero])
    have hk := k.isLt
    omega

end SP319

/-!
# At least `1 + #zeros` multipliers at every point, from a normal-type basis
-/

namespace SP319

open Finset

variable {K : Type*} [CommRing K]

/-- `a` keeps the point with supports `x`, `y` on the product graph (in the coordinates given by `g`). -/
def Works (n : ℕ) (g : K) (x y : Finset (Fin n)) (a : K) : Prop :=
  ∃ x' y' : Finset (Fin n), a * Phi n g x = Phi n g x' ∧ a * Phi n g y = Phi n g y' ∧
    a * Phi n g (x ∩ y) = Phi n g (x' ∩ y')

/-- The properties of `g` that are needed: order dividing `n + 1`, the elements `g, ..., g^n` independent over
`F_2` (no nonempty subset sums to zero), and `g^0, ..., g^n` distinct. -/
def Good (n : ℕ) (g : K) : Prop :=
  g ^ (n + 1) = 1 ∧ (∀ s : Finset (Fin n), s.Nonempty → Phi n g s ≠ 0) ∧
    ∀ i j : ℕ, i ≤ n → j ≤ n → g ^ i = g ^ j → i = j

/-- **Count.** For a good `g` and every point `(x, y)` there are at least `1 + #{k : k ∉ x ∪ y}` different
multipliers that keep the point on the graph. -/
theorem normal_count [DecidableEq K] (n : ℕ) (g : K) (hg : Good n g) (x y : Finset (Fin n)) (h1' : g ^ (n + 1) = 1 := hg.1) :
    ∃ A : Finset K, (∀ a ∈ A, IsUnit a ∧ Works n g x y a) ∧ 1 + (Finset.univ \ (x ∪ y)).card ≤ A.card := by
  have hu : IsUnit g := IsUnit.of_mul_eq_one (g ^ n) (by rw [← pow_succ', h1'])
  obtain ⟨h1, -, h3⟩ := hg
  obtain ⟨hinj, hne⟩ := multipliers_distinct n g h3
  let Z : Finset (Fin n) := Finset.univ \ (x ∪ y)
  let A0 : Finset K := Z.image fun k : Fin n => g ^ (n - k.val)
  have hA0 : A0.card = Z.card := Finset.card_image_of_injective _ hinj
  have h1A : (1 : K) ∉ A0 := by
    intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
    exact hne k hk
  refine ⟨insert 1 A0, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨isUnit_one, x, y, one_mul _, one_mul _, one_mul _⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      have hk' : k ∉ x ∪ y := (Finset.mem_sdiff.mp hk).2
      rw [Finset.mem_union] at hk'
      exact ⟨hu.pow _, shift_works n g h1 x y k (fun h => hk' (Or.inl h)) (fun h => hk' (Or.inr h))⟩
  · rw [Finset.card_insert_of_notMem h1A, hA0]
    show 1 + Z.card ≤ Z.card + 1
    omega

/-- `Good` passes through an injective ring homomorphism. -/
theorem good_map {L : Type*} [CommRing L] (e : K →+* L) (he : Function.Injective e) (n : ℕ) (g : K)
    (hg : Good n g) : Good n (e g) := by
  obtain ⟨h1, h2, h3⟩ := hg
  have hP : ∀ s : Finset (Fin n), Phi n (e g) s = e (Phi n g s) := by
    intro s
    unfold Phi
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_pow e g _).symm
  refine ⟨by rw [← map_pow, h1, map_one], fun s hs h => h2 s hs ?_, fun i j hi hj h => h3 i j hi hj ?_⟩
  · rw [hP] at h
    exact he (by rw [h, map_zero])
  · rw [← map_pow, ← map_pow] at h
    exact he h

end SP319

/-!
# The normal-basis count for every field with 16 elements
-/

namespace SP319

/-- An element of order 5 in the model field. -/
def g4 : B4.F := some 3

set_option maxRecDepth 100000 in
theorem g4_pow : g4 ^ (4 + 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem g4_indep : ∀ s : Finset (Fin 4), s.Nonempty → Phi 4 g4 s ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem g4_distinct : ∀ i : Fin 5, ∀ j : Fin 5, g4 ^ i.val = g4 ^ j.val → i = j := by decide +kernel

theorem good4 : Good 4 g4 :=
  ⟨g4_pow, g4_indep, fun i j hi hj h => by
    have := g4_distinct ⟨i, by omega⟩ ⟨j, by omega⟩ h
    exact congrArg Fin.val this⟩

/-- **Every field with `2^4` elements.** There is `g` with `g^5 = 1` such that `g, g^2, g^3, g^4` are
independent over `F_2`, and in these coordinates every point `(x, y)` of the product graph is kept on the
graph by at least `1 + #{k : x_k = y_k = 0}` nonzero multipliers. -/
theorem normal4 (K : Type) [Field K] [Fintype K] [DecidableEq K] (hK : Fintype.card K = 2 ^ 4) :
    ∃ g : K, Good 4 g ∧ ∀ x y : Finset (Fin 4), ∃ A : Finset K,
      (∀ a ∈ A, a ≠ 0 ∧ Works 4 g x y a) ∧ 1 + (Finset.univ \ (x ∪ y)).card ≤ A.card := by
  have e : B4.F ≃+* K := FiniteField.ringEquivOfCardEq (B4.card_F.trans hK.symm)
  have hg : Good 4 (e g4) := good_map (e : B4.F →+* K) e.injective 4 g4 good4
  refine ⟨e g4, hg, fun x y => ?_⟩
  obtain ⟨A, hA, hc⟩ := normal_count 4 (e g4) hg x y
  exact ⟨A, fun a ha => ⟨(hA a ha).1.ne_zero, (hA a ha).2⟩, hc⟩

end SP319

-- End of e1e5d782adbc/sp319/normal4.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_d42f7931
