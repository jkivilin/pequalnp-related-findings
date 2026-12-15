import Mathlib

/-
  e1e5d782adbc/sp319/lean/ModelB4.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_fa477702.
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

#print axioms SP319.B4.card_F

-- End of e1e5d782adbc/sp319/lean/ModelB4.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_fa477702
