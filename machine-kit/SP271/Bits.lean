import SP271.PT
import SP271.LenLE
import SP271.Mul

/-
  machine-kit/SP271/Bits.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_5f77b349.
-/

/-!
# Basic polynomial-time string functions

Head, tail, emptiness, bitwise maps, a fixed-width binary counter (least significant bit first) with
increment, zero test and saturating decrement, length comparison, unary products, and the conditional `PT.ite`.
-/

namespace SP271

open PEqualNP.Library SP271.Machines

theorem fst_decomp (z : List Bool) : 2 * (fstS z).length + (sndS z).length ≤ z.length := by
  induction z using fstS.induct with
  | case1 b l ih => simp [fstS, sndS]; omega
  | case2 z h =>
    match z, h with
    | [], _ => simp [fstS, sndS]
    | [true], _ => simp [fstS, sndS]
    | false :: l, _ => simp [fstS, sndS]
    | true :: b :: l, h => exact absurd rfl (h b l)

/-- Iteration of a function that lengthens its argument by at most a constant. -/
theorem PT.iter_const {g s u : List Bool → List Bool} (hg : PT g) (C : ℕ)
    (hlen : ∀ y, (g y).length ≤ y.length + C) (hs : PT s) (hu : PT u) :
    PT (fun z => g^[(u z).length] (s z)) :=
  ((PT.iter hg (fun _ => C) C (fun _ => le_rfl) hlen (fun y => Nat.le_add_left _ _)).comp
    (PT.pair hs hu)).congr (fun z => by simp)

/-! ## One-state and two-state maps -/

/-- Bitwise map. -/
theorem PT.map (φ : Bool → Bool) : PT (fun z => z.map φ) := by
  refine (PT.of_fst (Q := Unit) (fun _ b => ((), some (φ b))) (fun _ => none) ()).congr ?_
  intro z
  induction z with
  | nil => rfl
  | cons b z ih => simp [fstRun, ih]

theorem PT.tail : PT List.tail := by
  refine (PT.of_fst (Q := Bool) (fun q b => (true, if q then some b else none)) (fun _ => none)
    false).congr ?_
  have h : ∀ l : List Bool, fstRun (fun (q : Bool) (b : Bool) => (true, if q then some b else none))
      (fun _ => none) true l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [fstRun, ih]
  intro z
  cases z with
  | nil => rfl
  | cons b z => simp [fstRun, h]

/-- First bit (`false` for the empty string), as a one-bit string. -/
theorem PT.head : PT (fun z => [z.headD false]) := by
  refine (PT.of_fst (Q := Option Bool) (fun q b => (some (q.getD b), none))
    (fun q => some (q.getD false)) none).congr ?_
  have h : ∀ (a : Bool) (l : List Bool), fstRun (fun (q : Option Bool) (b : Bool) =>
      (some (q.getD b), (none : Option Bool))) (fun q => some (q.getD false)) (some a) l = [a] := by
    intro a l
    induction l with
    | nil => rfl
    | cons b l ih => simp [fstRun, ih]
  intro z
  cases z with
  | nil => rfl
  | cons b z => simp [fstRun, h]

/-- Emptiness test. -/
theorem PT.isEmpty : PT (fun z => [z.isEmpty]) := by
  refine (PT.of_fst (Q := Bool) (fun _ _ => (false, none)) (fun q => some q) true).congr ?_
  have h : ∀ l : List Bool, fstRun (fun (_ : Bool) (_ : Bool) => (false, (none : Option Bool)))
      (fun q => some q) false l = [false] := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [fstRun, ih]
  intro z
  cases z with
  | nil => rfl
  | cons b z => simp [fstRun, h]

/-! ## Conditional -/

/-- `maskS [b, u...]`: `u` if `b`, else empty. -/
def maskS : List Bool → List Bool
  | true :: u => u
  | _ => []

theorem PT.mask : PT maskS := by
  refine (PT.of_fst (Q := Option Bool) (fun q b => match q with
      | none => (some b, none)
      | some true => (some true, some b)
      | some false => (some false, none)) (fun _ => none) none).congr ?_
  have ht : ∀ l : List Bool, fstRun (fun (q : Option Bool) (b : Bool) => match q with
      | none => (some b, (none : Option Bool))
      | some true => (some true, some b)
      | some false => (some false, none)) (fun _ => none) (some true) l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [fstRun, ih]
  have hf : ∀ l : List Bool, fstRun (fun (q : Option Bool) (b : Bool) => match q with
      | none => (some b, (none : Option Bool))
      | some true => (some true, some b)
      | some false => (some false, none)) (fun _ => none) (some false) l = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [fstRun, ih]
  intro z
  match z with
  | [] => rfl
  | true :: u => simp [fstRun, ht, maskS]
  | false :: u => simp [fstRun, hf, maskS]

/-- Conditional: both branches are computed, one is kept. -/
theorem PT.ite {b : List Bool → Bool} {f g : List Bool → List Bool} (hb : PT (fun z => [b z]))
    (hf : PT f) (hg : PT g) : PT (fun z => if b z = true then f z else g z) := by
  have h1 : PT (fun z => maskS ([b z] ++ f z)) := PT.mask.comp (PT.append hb hf)
  have h2 : PT (fun z => maskS ([b z].map (fun x => !x) ++ g z)) :=
    PT.mask.comp (PT.append ((PT.map (fun x => !x)).comp hb) hg)
  refine (PT.append h1 h2).congr ?_
  intro z
  cases hbz : b z <;> simp [maskS]

/-- Conjunction of two one-bit answers. -/
theorem PT.and {b c : List Bool → Bool} (hb : PT (fun z => [b z])) (hc : PT (fun z => [c z])) :
    PT (fun z => [b z && c z]) :=
  (PT.ite hb hc (PT.const [false])).congr (fun z => by cases b z <;> simp)

theorem PT.not {b : List Bool → Bool} (hb : PT (fun z => [b z])) : PT (fun z => [!b z]) :=
  ((PT.map (fun x => !x)).comp hb).congr (fun z => by simp)

/-! ## Fixed-width binary counter, least significant bit first -/

/-- The number written by a bit string, least significant bit first. -/
def val : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * val l

/-- Increment modulo `2 ^ length`. -/
def incS : List Bool → List Bool
  | [] => []
  | false :: l => true :: l
  | true :: l => false :: incS l

/-- All bits are `false`. -/
def isZeroS (l : List Bool) : Bool := l.all (fun b => !b)

/-- Decrement, `0` staying `0`. -/
def decS : List Bool → List Bool
  | [] => []
  | true :: l => false :: l
  | false :: l => if isZeroS l then false :: l else true :: decS l

@[simp] theorem incS_length (l : List Bool) : (incS l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [incS, ih]

@[simp] theorem decS_length (l : List Bool) : (decS l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · by_cases h : isZeroS l = true <;> simp [decS, h, ih]
    · simp [decS]

theorem val_lt (l : List Bool) : val l < 2 ^ l.length := by
  induction l with
  | nil => simp [val]
  | cons b l ih => cases b <;> simp [val, pow_succ] <;> omega

theorem isZeroS_iff (l : List Bool) : isZeroS l = true ↔ val l = 0 := by
  induction l with
  | nil => simp [isZeroS, val]
  | cons b l ih =>
    cases b
    · simp only [isZeroS, List.all_cons, Bool.not_false, Bool.true_and, val] at ih ⊢
      rw [ih]; simp
    · simp [isZeroS, val]

theorem val_incS (l : List Bool) : val (incS l) = (val l + 1) % 2 ^ l.length := by
  induction l with
  | nil => simp [incS, val]
  | cons b l ih =>
    have hl := val_lt l
    cases b
    · simp only [incS, val, List.length_cons, pow_succ]
      rw [Nat.mod_eq_of_lt (by simp; omega)]
      simp; omega
    · simp only [incS, val, List.length_cons, pow_succ, ih]
      have h2 : (1 + 2 * val l + 1) = 2 * (val l + 1) := by ring
      simp only [Bool.false_eq_true, if_false, if_true, zero_add]
      rw [h2, Nat.mul_comm (2 ^ l.length) 2, Nat.mul_mod_mul_left]

theorem val_decS (l : List Bool) : val (decS l) = val l - 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · by_cases h : isZeroS l = true
      · have := (isZeroS_iff l).mp h
        simp [decS, h, val, this]
      · have h0 : val l ≠ 0 := fun h' => h ((isZeroS_iff l).mpr h')
        rw [decS, if_neg h]
        simp only [val, ih]
        simp; omega
    · simp [decS, val]

theorem PT.incS : PT SP271.incS := by
  refine (PT.of_fst (Q := Bool) (fun q b => if q then (b, some (!b)) else (false, some b))
    (fun _ => none) true).congr ?_
  have hf : ∀ l : List Bool, fstRun (fun (q : Bool) (b : Bool) =>
      if q then (b, some (!b)) else (false, some b)) (fun _ => none) false l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [fstRun, ih]
  intro z
  induction z with
  | nil => rfl
  | cons b z ih => cases b <;> simp [fstRun, hf, SP271.incS] <;> simpa using ih

theorem PT.isZeroS : PT (fun z => [SP271.isZeroS z]) := by
  refine (PT.of_fst (Q := Bool) (fun q b => (q && !b, none)) (fun q => some q) true).congr ?_
  have h : ∀ (q : Bool) (l : List Bool), fstRun (fun (q : Bool) (b : Bool) =>
      (q && !b, (none : Option Bool))) (fun q => some q) q l = [q && SP271.isZeroS l] := by
    intro q l
    induction l generalizing q with
    | nil => simp [fstRun, SP271.isZeroS]
    | cons b l ih => simp [fstRun, ih, SP271.isZeroS, Bool.and_assoc]
  intro z
  simpa using h true z

/-- Decrement of a nonzero counter by a transducer: borrow until the first `true`. -/
def decRaw : List Bool → List Bool
  | [] => []
  | true :: l => false :: l
  | false :: l => true :: decRaw l

theorem decS_eq (l : List Bool) : decS l = if isZeroS l = true then l else decRaw l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/SP271/Bits.lean · wm__gh_jkivilin_5f77b349_1
    · by_cases h : isZeroS l = true
      · simp [decS, h, isZeroS] at *
        simp [h]
      · have h' : isZeroS (false :: l) = isZeroS l := by simp [isZeroS]
        rw [h', if_neg h]
        simp only [decS, h, decRaw]
        rw [ih, if_neg h]
        simp
    · simp [decS, decRaw, isZeroS]

private theorem wm__gh_jkivilin_5f77b349_1 : True := trivial

theorem PT.decS : PT SP271.decS := by
  have hraw : PT decRaw := by
    refine (PT.of_fst (Q := Bool) (fun q b => if q then (!b, some (!b)) else (false, some b))
      (fun _ => none) true).congr ?_
    have hf : ∀ l : List Bool, fstRun (fun (q : Bool) (b : Bool) =>
        if q then (!b, some (!b)) else (false, some b)) (fun _ => none) false l = l := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih => simp [fstRun, ih]
    intro z
    induction z with
    | nil => rfl
    | cons b z ih => cases b <;> simp [fstRun, hf, decRaw] <;> simpa using ih
  exact (PT.ite PT.isZeroS PT.id hraw).congr (fun z => (decS_eq z).symm)

/-! ## Lengths -/

/-- Length comparison of two polynomial-time strings. -/
theorem PT.lenLE {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) :
    PT (fun z => [decide ((g z).length ≤ (f z).length)]) :=
  PT.of_pair₂ (H := fun p => [decide (p.2.length ≤ p.1.length)]) (cpt_of_bool LenCmp.lenLE_polyTime) hf hg

/-- Unary product of two lengths. -/
theorem PT.mul {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) :
    PT (fun z => List.replicate ((f z).length * (g z).length) true) :=
  PT.of_pair₂ (H := fun p => List.replicate (p.1.length * p.2.length) true) mul_polyTime hf hg

/-- Unary power of a length, for a fixed exponent. -/
theorem PT.pow {f : List Bool → List Bool} (hf : PT f) (k : ℕ) :
    PT (fun z => List.replicate ((f z).length ^ k) true) := by
  induction k with
  | zero => simpa using PT.const [true]
  | succ k ih => exact (PT.mul ih hf).congr (fun z => by simp [pow_succ])

end SP271

#print axioms SP271.PT.ite
#print axioms SP271.PT.decS
#print axioms SP271.PT.pow
#print axioms SP271.val_incS

-- End of machine-kit/SP271/Bits.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_5f77b349
