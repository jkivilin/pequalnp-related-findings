import Mathlib

/-
  nexp-cards/rungs/78bdd03348b7/sp277/Sp277Block.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_017d7c52.
-/

/-!
# sp277: finite facts about one block `z = x y` over F_2

A block vector is `(x, y, z) : Bool × Bool × Bool`; `G` is the graph `z = x && y`
(the four points 000, 100, 010, 111).

* `quadric_vanishes_iff` : a polynomial of degree ≤ 2 in `x, y, z` vanishes on `G` iff it lies in the
  span of `z + xy`, `xz + z`, `yz + z` (so the space has dimension 3).
* `stabilizer` : exactly six 3×3 matrices over F_2 preserve `G` (`m v ∈ G ↔ v ∈ G` for all `v`);
  they permute the three nonzero points of `G`.
* `centralizer` : a 3×3 matrix `X` with `Xᵀ K = K X` for every alternating `K` is `0` or `1`.
* `bias` : among the seven nonzero characters `a x + b y + c z`, exactly those with `c = 1` are
  biased on `G` (three points against one); the sign is negative only for `x + y + z`.
* `subspace_contains_q` : a set of quadrics from the span above whose common zero set is exactly `G`
  and which is closed under addition contains `z + xy`.
-/

namespace Sp277

abbrev V3 := Bool × Bool × Bool

def inG (v : V3) : Bool := v.2.2 == (v.1 && v.2.1)

/-- 3×3 matrix over F_2, rows `(r1, r2, r3)`. -/
abbrev M3 := V3 × V3 × V3

def dot (r v : V3) : Bool := xor (xor (r.1 && v.1) (r.2.1 && v.2.1)) (r.2.2 && v.2.2)

def mulVec (m : M3) (v : V3) : V3 := (dot m.1 v, dot m.2.1 v, dot m.2.2 v)

def col (m : M3) (j : Fin 3) : V3 :=
  match j with
  | 0 => (m.1.1, m.2.1.1, m.2.2.1)
  | 1 => (m.1.2.1, m.2.1.2.1, m.2.2.2.1)
  | 2 => (m.1.2.2, m.2.1.2.2, m.2.2.2.2)

def transpose (m : M3) : M3 := (col m 0, col m 1, col m 2)

def mul (a b : M3) : M3 :=
  let bt := transpose b
  ((dot a.1 bt.1, dot a.1 bt.2.1, dot a.1 bt.2.2),
   (dot a.2.1 bt.1, dot a.2.1 bt.2.1, dot a.2.1 bt.2.2),
   (dot a.2.2 bt.1, dot a.2.2 bt.2.1, dot a.2.2 bt.2.2))

/-- The alternating matrix `a·(x∧y) + b·(x∧z) + c·(y∧z)`. -/
def alt (k : V3) : M3 :=
  ((false, k.1, k.2.1), (k.1, false, k.2.2), (k.2.1, k.2.2, false))

def one : M3 := ((true, false, false), (false, true, false), (false, false, true))
def zero : M3 := ((false, false, false), (false, false, false), (false, false, false))

/-- Value at `v` of `c0 + cx x + cy y + cz z + cxy xy + cxz xz + cyz yz`. -/
def evalQ (c : Bool × Bool × Bool × Bool × Bool × Bool × Bool) (v : V3) : Bool :=
  let (c0, cx, cy, cz, cxy, cxz, cyz) := c
  let (x, y, z) := v
  xor c0 (xor (cx && x) (xor (cy && y) (xor (cz && z) (xor (cxy && x && y) (xor (cxz && x && z) (cyz && y && z))))))

set_option maxRecDepth 100000 in
theorem quadric_vanishes_iff :
    ∀ c0 cx cy cz cxy cxz cyz : Bool,
      (∀ x y z : Bool, inG (x, y, z) = true → evalQ (c0, cx, cy, cz, cxy, cxz, cyz) (x, y, z) = false) ↔
      (c0 = false ∧ cx = false ∧ cy = false ∧ cz = xor cxy (xor cxz cyz)) := by
  decide

/-- The six matrices preserving `G`. -/
def stabList : List M3 :=
  [((false, true, false), (true, false, false), (false, false, true)),
   ((false, true, false), (true, true, false), (false, true, true)),
   ((true, false, false), (false, true, false), (false, false, true)),
   ((true, false, false), (true, true, false), (true, false, true)),
   ((true, true, false), (false, true, false), (false, true, true)),
   ((true, true, false), (true, false, false), (true, false, true))]

set_option maxRecDepth 100000 in
theorem stabilizer :
    ∀ a b c d e f g h i : Bool,
      (∀ x y z : Bool, inG (mulVec ((a, b, c), (d, e, f), (g, h, i)) (x, y, z)) = inG (x, y, z)) ↔
        stabList.contains ((a, b, c), (d, e, f), (g, h, i)) = true := by
  decide

theorem stabList_length : stabList.length = 6 ∧ stabList.Nodup := by
  decide

set_option maxRecDepth 100000 in
theorem centralizer :
    ∀ a b c d e f g h i : Bool,
      (∀ k1 k2 k3 : Bool,
        mul (transpose ((a, b, c), (d, e, f), (g, h, i))) (alt (k1, k2, k3)) =
          mul (alt (k1, k2, k3)) ((a, b, c), (d, e, f), (g, h, i))) ↔
        (((a, b, c), (d, e, f), (g, h, i)) = zero ∨ ((a, b, c), (d, e, f), (g, h, i)) = one) := by
  decide

/-- Number of points of `G` where the character is 0, minus the number where it is 1. -/
def bias (a : V3) : Int :=
  ∑ v : V3, if inG v then (if dot a v then (-1 : Int) else 1) else 0

set_option maxRecDepth 100000 in
theorem bias_values :
    ∀ a b c : Bool, bias (a, b, c) =
      if (a, b, c) = (false, false, false) then 4
      else if c = false then 0
      else if (a, b, c) = (true, true, true) then -2 else 2 := by
  decide

/-- Elements of the span of `q = z + xy`, `r = xz + z`, `s = yz + z`, as coefficient triples. -/
def evalSpan (g : V3) (v : V3) : Bool :=
  let (x, y, z) := v
  xor (g.1 && xor z (x && y)) (xor (g.2.1 && xor (x && z) z) (g.2.2 && xor (y && z) z))

/-- A family of span elements given by eight membership bits (index = coefficient triple). -/
def sel (s : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) (g : V3) : Bool :=
  let (s0, s1, s2, s3, s4, s5, s6, s7) := s
  match g with
  | (false, false, false) => s0
  | (true, false, false) => s1
  | (false, true, false) => s2
  | (true, true, false) => s3
  | (false, false, true) => s4
  | (true, false, true) => s5
  | (false, true, true) => s6
  | (true, true, true) => s7

set_option maxRecDepth 100000 in
/-- Any additively closed family of span elements with common zero set exactly `G` contains `q`. -/
theorem subspace_contains_q :
    ∀ s0 s1 s2 s3 s4 s5 s6 s7 : Bool,
      (∀ a b c a' b' c' : Bool, sel (s0, s1, s2, s3, s4, s5, s6, s7) (a, b, c) = true →
        sel (s0, s1, s2, s3, s4, s5, s6, s7) (a', b', c') = true →
        sel (s0, s1, s2, s3, s4, s5, s6, s7) (xor a a', xor b b', xor c c') = true) →
      (∀ x y z : Bool, inG (x, y, z) = false →
        ∃ a b c : Bool, sel (s0, s1, s2, s3, s4, s5, s6, s7) (a, b, c) = true ∧
          evalSpan (a, b, c) (x, y, z) = true) →
      sel (s0, s1, s2, s3, s4, s5, s6, s7) (true, false, false) = true := by
  decide

end Sp277

#print axioms Sp277.quadric_vanishes_iff
#print axioms Sp277.stabilizer
#print axioms Sp277.centralizer
#print axioms Sp277.bias_values
#print axioms Sp277.subspace_contains_q

-- End of nexp-cards/rungs/78bdd03348b7/sp277/Sp277Block.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_017d7c52
