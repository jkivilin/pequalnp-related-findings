import Mathlib

/-!
# Integer polynomials as coefficient lists (lowest degree first), with verified arithmetic

`ofList l` is the polynomial; `ladd`, `lsmul`, `lmul`, `lder` compute sum, scalar multiple, product and
derivative on lists, and `lpow` powers. All are kernel-computable; the lemmas say they mean what they should.
-/

namespace SP276

open Polynomial

/-- The polynomial with the given coefficients. -/
noncomputable def ofList : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * ofList l

def ladd : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | a :: l, b :: m => (a + b) :: ladd l m

def lsmul (c : ℤ) (l : List ℤ) : List ℤ := l.map (fun a => c * a)

def lmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => ladd (lsmul a m) (0 :: lmul l m)

def lder : List ℤ → List ℤ
  | [] => []
  | _ :: l => ladd l (0 :: lder l)

def lpow (l : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => lmul l (lpow l n)

theorem ofList_ladd : ∀ l m : List ℤ, ofList (ladd l m) = ofList l + ofList m
  | [], m => by simp [ladd, ofList]
  | a :: l, [] => by simp [ladd, ofList]
  | a :: l, b :: m => by
      simp only [ladd, ofList, ofList_ladd l m, map_add]
      ring

theorem ofList_lsmul (c : ℤ) : ∀ l : List ℤ, ofList (lsmul c l) = C c * ofList l
  | [] => by simp [lsmul, ofList]
  | a :: l => by
      have := ofList_lsmul c l
      unfold lsmul at this ⊢
      simp only [List.map_cons, ofList, this, map_mul]
      ring

theorem ofList_lmul : ∀ l m : List ℤ, ofList (lmul l m) = ofList l * ofList m
  | [], m => by simp [lmul, ofList]
  | a :: l, m => by
      simp only [lmul, ofList_ladd, ofList_lsmul, ofList, ofList_lmul l m, map_zero, zero_add]
      ring

theorem ofList_lder : ∀ l : List ℤ, ofList (lder l) = derivative (ofList l)
  | [] => by simp [lder, ofList]
  | a :: l => by
      simp only [lder, ofList_ladd, ofList, ofList_lder l, map_zero, zero_add, derivative_add, derivative_C,
        derivative_mul, derivative_X, one_mul]

theorem ofList_lpow (l : List ℤ) : ∀ n : ℕ, ofList (lpow l n) = ofList l ^ n
  | 0 => by simp [lpow, ofList]
  | n + 1 => by rw [lpow, ofList_lmul, ofList_lpow l n, pow_succ']

theorem coeff_ofList : ∀ (l : List ℤ) (k : ℕ), (ofList l).coeff k = l.getD k 0
  | [], k => by simp [ofList]
  | a :: l, 0 => by simp [ofList]
  | a :: l, k + 1 => by
      simp only [ofList, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, coeff_ofList l k,
        List.getD_cons_succ]

theorem ofList_eq_of_getD {l m : List ℤ} (h : ∀ k, l.getD k 0 = m.getD k 0) : ofList l = ofList m := by
  ext k
  rw [coeff_ofList, coeff_ofList, h k]

end SP276

#print axioms SP276.ofList_lmul
#print axioms SP276.ofList_lder
#print axioms SP276.coeff_ofList
