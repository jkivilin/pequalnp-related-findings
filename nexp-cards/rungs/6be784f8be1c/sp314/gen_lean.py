#!/usr/bin/env python3
"""Self-contained (python3 -I gen_lean.py K POLY). Writes lean/SP314/ModelB<K>.lean and FinalB<K>.lean:
the model field with 2^K elements (Zech table of F2[x]/(POLY), x primitive) with the associativity check
cut into blocks, and the vote test at k = K for the first ratio g^e with -(q+30)//9 <= kap <= -11."""
import sys
K = int(sys.argv[1]); POLY = int(sys.argv[2], 0); q = 1 << K; n = q - 1
W = "/home/jussi/sources/pequalnp/side-project314_workdir/lean/SP314/"
exp = [1] * n
for i in range(1, n):
    v = exp[i-1] << 1
    if v & q: v ^= POLY
    exp[i] = v
assert len(set(exp)) == n, "x is not primitive"
log = {v: i for i, v in enumerate(exp)}
zech = [n] + [log[1 ^ exp[d]] for d in range(1, n)]
def mul(a, b): return 0 if a == 0 or b == 0 else exp[(log[a] + log[b]) % n]
def inv(a): return exp[(-log[a]) % n]
def tr(z):
    s = 0
    for _ in range(K): s ^= z; z = mul(z, z)
    return s
def kap(lam): return sum(1 if tr(mul(lam, inv(x)) ^ mul(lam, inv(x ^ 1))) == 0 else -1 for x in range(2, q))
lo = -((q + 30) // 9)
E, C = next((e, c) for e in range(n) for c in [kap(exp[e])] if lo <= c <= -11)
big = sum(z << (K * d) for d, z in enumerate(zech))
PAIRS = int(sys.argv[3]) if len(sys.argv) > 3 else 16384; TERMS = int(sys.argv[4]) if len(sys.argv) > 4 else 0
B = max(1, PAIRS // n); NB = (n + B - 1) // B
P = "add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c))"
blocks = "\n".join(
    "set_option maxRecDepth 100000 in\ntheorem blk%d : ∀ b : Fin %d, b.val / %d = %d → ∀ c : Fin %d,\n    %s := by decide +kernel\n" % (i, n, B, i, n, P)
    for i in range(NB))
cases = "\n".join("  · exact blk%d b hq c" % i for i in range(NB))
model = f'''import Mathlib

/-!
# A model of the field with {q} elements

Elements: `none` (zero) and `some e` for `g^e`, `e : Fin {n}`, where `g` is a root of the polynomial over
`F_2` with bit mask {hex(POLY)}. Multiplication adds exponents; addition uses the table `1 + g^d = g^(Z d)`.
The associativity check is cut into {NB} blocks of {B} values of `b`.
-/

namespace SP314.B{K}

/-- The table packed in base {q}; digit {n} means "no value" (`1 + 1 = 0`). -/
def big : ℕ := {big}

def Z (d : Fin {n}) : Option (Fin {n}) :=
  if h : big / {q} ^ d.val % {q} < {n} then some ⟨big / {q} ^ d.val % {q}, h⟩ else none

abbrev F : Type := Option (Fin {n})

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
theorem comm0 : ∀ d : Fin {n}, add (some 0) (some d) = add (some d) (some 0) := by decide +kernel

set_option maxRecDepth 100000 in
theorem add_self' : ∀ x : F, add x x = none := by decide +kernel

{blocks}
theorem assoc0 (b c : Fin {n}) : {P} := by
  have h : b.val / {B} < {NB} := by have := b.isLt; omega
  interval_cases hq : b.val / {B}
{cases}

theorem add_none (x : F) : add x none = x := by cases x <;> rfl

theorem mul_none (x : F) : mul x none = none := by cases x <;> rfl

theorem scale (a : Fin {n}) (x y : F) : mul (some a) (add x y) = add (mul (some a) x) (mul (some a) y) := by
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

theorem card_F : Fintype.card F = 2 ^ {K} := by
  rw [Fintype.card_option, Fintype.card_fin]; norm_num

theorem two_eq_zero : (2 : F) = 0 := by
  rw [← one_add_one_eq_two]
  exact add_self' (some 0)

instance : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero two_eq_zero

end SP314.B{K}

#print axioms SP314.B{K}.card_F
'''
open(W + "ModelB%d.lean" % K, "w").write(model)
if TERMS:
    lam = exp[E]
    def term(i):
        x = exp[i]
        v = mul(lam, inv(x)) ^ (mul(lam, inv(x ^ 1)) if x != 1 else 0)
        return 0 if tr(v) == 0 else 1
    mask = sum(term(i) << i for i in range(n))
    assert sum((1 - 2 * term(i)) for i in range(1, n)) == C
    NT = (n + TERMS - 1) // TERMS
    name = "vote_test_%d" % K
    kblocks = "\n".join(
        "set_option maxRecDepth 100000 in\ntheorem kblk%d : ∀ i : Fin %d, i.val / %d = %d → gB i = GB i := by decide +kernel\n" % (b, n, TERMS, b)
        for b in range(NT))
    kcases = "\n".join("  · exact kblk%d i hq" % b for b in range(NT))
    f = f"""import SP314.Gen
import SP314.ModelB{K}

/-!
# The vote test for `k = {K}`

The sum `kap` is evaluated term by term against a packed sign table, in {NT} blocks of {TERMS} terms.
-/

namespace SP314

open SP282 SP300

/-- The ratio. -/
def lamB : B{K}.F := some {E}

/-- One term of `kap`, at `x = g^i`. -/
def gB (i : Fin {n}) : ℤ := sg (trK {K} (lamB / (some i : B{K}.F) + lamB / ((some i : B{K}.F) + 1)))

/-- The signs packed into one number: bit `i` is set iff the term at `g^i` is `-1`. -/
def sgnB : ℕ := {mask}

def GB (i : Fin {n}) : ℤ := if sgnB / 2 ^ i.val % 2 = 0 then 1 else -1

{kblocks}
theorem gB_eq (i : Fin {n}) : gB i = GB i := by
  have h : i.val / {TERMS} < {NT} := by have := i.isLt; omega
  interval_cases hq : i.val / {TERMS}
{kcases}

set_option maxRecDepth 100000 in
theorem sumGB : (∑ i : Fin {n}, if i = 0 then (0 : ℤ) else GB i) = {C} := by decide +kernel

theorem kapB : kap {K} lamB = {C} := by
  rw [← sumGB]
  unfold kap Dpts
  rw [Finset.sum_filter, Fintype.sum_option]
  have h0 : (if ((none : B{K}.F) ≠ 0 ∧ (none : B{K}.F) ≠ 1) then
      sg (trK {K} (lamB / (none : B{K}.F) + lamB / ((none : B{K}.F) + 1))) else 0) = 0 :=
    if_neg (fun h => h.1 rfl)
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl]
    exact if_neg (fun h => h.2 rfl)
  · rw [if_neg hi]
    have hc : ((some i : B{K}.F) ≠ 0 ∧ (some i : B{K}.F) ≠ 1) :=
      ⟨fun h => Option.some_ne_none i h, fun h => hi (Option.some.inj h)⟩
    rw [if_pos hc]
    exact gB_eq i

end SP314

open SP300 SP282 SP314 in
/-- **Card 6be784f8be1c at `k = {K}`.** For every field `K` with `2^{K}` elements there is a ratio `lam ≠ 0` for
which the plain vote test with `h = 1`, `d = lam` is invariant under `x + h` and `v + d`, accepts at most a third
of all pairs, and accepts more than half of the points of every line `v = (a^2 + a) x`. -/
theorem SP314.{name} :
    open Finset Classical in
∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (k : ℕ),
  Fintype.card K = 2^k → k = {K} →
  ∃ lam : K, lam ≠ 0 ∧
  (let q := Fintype.card K
  let tr := fun x : K => ∑ i ∈ range k, x^((2 : ℕ)^i)
  let h : K := 1
  let d : K := lam
  let vote := fun (s v : K) => if tr (v/s) = 0 then (1 : ℕ) else 0
  let test := fun (x v : K) => x ≠ 0 ∧ x ≠ h ∧
    3 ≤ vote x v + vote x (v+d) + vote (x+h) v + vote (x+h) (v+d)
  (∀ x v, (test (x+h) v ↔ test x v) ∧ (test x (v+d) ↔ test x v)) ∧
  3 * (univ.filter fun z : K × K => test z.1 z.2).card ≤ q^2 ∧
  ∀ a : K, q < 2 * (univ.filter fun x : K => test x ((a^2+a)*x)).card) := by
  intro K _ _ _ _ k hK hk
  subst hk
  obtain ⟨lam, hl, hκ⟩ := exists_of_model B{K}.card_F hK ({C}) lamB (by decide) kapB
  have hq : (Fintype.card K : ℤ) = {q} := by rw [hK]; norm_num
  obtain ⟨hd, hline⟩ := main_of_kap hK (by norm_num) lam hl (by rw [hκ]; norm_num) (by rw [hκ, hq]; norm_num)
  refine ⟨lam, hl, ?_⟩
  intro q tr h d vote' test'
  refine ⟨fun x v => ⟨test_shift_x {K} lam x v, test_shift_v {K} lam x v⟩, ?_, ?_⟩
  · exact hd _ (fun z hz => (Finset.mem_filter.mp hz).2)
  · intro a
    exact hline a _ (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

#print axioms SP314.kapB
#print axioms SP314.{name}
"""
    open(W + "FinalB%d.lean" % K, "w").write(f)
    print("kap blocks", NT, "of", TERMS)
else:
    f = open(W + "Final7.lean").read()
    for o, nw in [("Model7", "ModelB%d" % K), ("kap7", "kapB%d" % K), ("vote_test_7", "vote_test_%db" % K if K in (7, 8) else "vote_test_%d" % K),
                  ("kap 7 (1 : M7.F) = -14", "kap %d (some %d : B%d.F) = %d" % (K, E, K, C)), ("`k = 7`", "`k = %d`" % K),
                  ("2^7", "2^%d" % K), ("k = 7 →", "k = %d →" % K),
                  ("exists_of_model M7.card_F hK (-14) (1 : M7.F) one_ne_zero kapB%d" % K,
                   "exists_of_model B%d.card_F hK (%d) (some %d : B%d.F) (by decide) kapB%d" % (K, C, E, K, K)),
                  ("= 128", "= %d" % q), ("test_shift_x 7", "test_shift_x %d" % K), ("test_shift_v 7", "test_shift_v %d" % K)]:
        assert o in f, o
        f = f.replace(o, nw)
    open(W + "FinalB%d.lean" % K, "w").write(f)
print("K", K, "n", n, "ratio exponent", E, "kap", C, "window", lo, -11, "blocks", NB, "of", B)
