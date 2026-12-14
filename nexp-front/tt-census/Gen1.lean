import SP307.Equiv
import SP307.Guard

/-!
# Helpers for the query-generator form: more string functions, output length, witness-length arithmetic
-/

namespace SP271.Machines

open Turing

/-- The output of a time-bounded machine is at most the input length plus `maxPush` per step. -/
theorem out_length {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {g : α → β}
    (c : TM2ComputableInTime ea eb g) (a : α) :
    (eb (g a)).length ≤ (ea a).length + maxPush c.tm * c.time (ea a).length := by
  have r := c.outputsFun a
  have hs := r.evals_in_steps
  have hle : r.steps ≤ c.time (ea a).length := by simpa using r.steps_le_m
  generalize r.steps = st at hs hle
  have h := run_length c.tm c.tm.k₁ st _ _ hs
  rw [haltList_eq, initList_eq] at h
  simp only [Function.update_self, List.length_map] at h
  have hm : maxPush c.tm * st ≤ maxPush c.tm * c.time (ea a).length := Nat.mul_le_mul_left _ hle
  refine h.trans (Nat.add_le_add ?_ hm)
  by_cases hk : c.tm.k₁ = c.tm.k₀
  · rw [hk, Function.update_self]; simp
  · rw [Function.update_of_ne hk]; simp

end SP271.Machines

namespace SP307

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

/-! ## More polynomial-time string functions -/

theorem tail_iter (m : ℕ) (l : List Bool) : List.tail^[m] l = l.drop m := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, ← List.drop_one, List.drop_drop, Nat.add_comm]

theorem PT_drop {fy fu : List Bool → List Bool} (hy : PT fy) (hu : PT fu) :
    PT (fun z => (fy z).drop (fu z).length) :=
  (PT.iter₂ PT.tail (fun y => by simp) hy hu).congr (fun z => tail_iter _ _)

theorem take_eq (m : ℕ) (y : List Bool) : (y.reverse.drop (y.drop m).length).reverse = y.take m := by
  rw [List.drop_reverse, List.reverse_reverse, List.length_drop]
  by_cases h : m ≤ y.length
  · congr 1; omega
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem PT_take {fy fu : List Bool → List Bool} (hy : PT fy) (hu : PT fu) :
    PT (fun z => (fy z).take (fu z).length) :=
  (PT.reverse.comp (PT_drop (PT.reverse.comp hy) (PT_drop hy hu))).congr (fun z => take_eq _ _)

theorem PT_reach {fc fw : List Bool → List Bool} (hc : PT fc) (hw : PT fw) :
    PT (fun z => [(splitPow (fc z).length (fw z)).1]) := by
  have h1 := PT.split hc hw
  refine (PT.head.comp (PT.fst.comp h1)).congr (fun z => ?_)
  obtain ⟨y', hy⟩ := split_run (fc z) (fw z)
  show [(fstS (step1^[(fw z).length] (pr [false] (pr ((fc z).map (fun _ => false)) (pr (fw z) []))))).headD
    false] = _
  rw [hy]
  simp

theorem PT_rest {fc fw : List Bool → List Bool} (hc : PT fc) (hw : PT fw) :
    PT (fun z => (splitPow (fc z).length (fw z)).2.1) := by
  have h1 := PT.split hc hw
  refine (PT.fst.comp (PT.snd.comp (PT.snd.comp h1))).congr (fun z => ?_)
  obtain ⟨y', hy⟩ := split_run (fc z) (fw z)
  show fstS (sndS (sndS (step1^[(fw z).length] (pr [false] (pr ((fc z).map (fun _ => false))
    (pr (fw z) [])))))) = _
  rw [hy]
  simp

/-- Whether `2^|c| + k ≤ |w|`. -/
def geq (k : ℕ) (c w : List Bool) : Bool :=
  (splitPow c.length w).1 && decide (k ≤ (splitPow c.length w).2.1.length)

theorem geq_iff (k : ℕ) (c w : List Bool) : geq k c w = true ↔ 2 ^ c.length + k ≤ w.length := by
  unfold geq
  by_cases h : 2 ^ c.length ≤ w.length
  · rw [splitPow_ge _ _ h]
    simp
    omega
  · rw [splitPow_lt _ _ (by omega)]
    simp
    omega

theorem PT_geq (k : ℕ) {fc fw : List Bool → List Bool} (hc : PT fc) (hw : PT fw) :
    PT (fun z => [geq k (fc z) (fw z)]) := by
  have hle : PT (fun z => [decide (k ≤ (splitPow (fc z).length (fw z)).2.1.length)]) :=
    (PT.lenLE (PT_rest hc hw) (PT.const (List.replicate k true))).congr (fun z => by simp)
  exact PT.and (PT_reach hc hw) hle

/-- The value of a polynomial at a length, in unary. -/
theorem PT_polyEval {f : List Bool → List Bool} (hf : PT f) (p : Polynomial ℕ) :
    PT (fun z => List.replicate (p.eval (f z).length) true) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (PT.append hp hq).congr (fun z => ?_)
    rw [Polynomial.eval_add, List.replicate_append_replicate]
  | monomial n a =>
    refine (PT.mul (PT.const (List.replicate a true)) (PT.pow hf n)).congr (fun z => ?_)
    simp [Polynomial.eval_monomial]

/-! ## Arithmetic for witness lengths -/

/-- A polynomial is below a power of `m + 2`. -/
theorem poly_le_pow (p : Polynomial ℕ) : ∃ d : ℕ, ∀ m : ℕ, p.eval m ≤ (m + 2) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d1, h1⟩ := hp
    obtain ⟨d2, h2⟩ := hq
    refine ⟨d1 + d2 + 1, fun m => ?_⟩
    rw [Polynomial.eval_add]
    have b : 2 ≤ m + 2 := by omega
    have e1 : (m + 2) ^ d1 ≤ (m + 2) ^ (d1 + d2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : (m + 2) ^ d2 ≤ (m + 2) ^ (d1 + d2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e3 : (m + 2) ^ (d1 + d2 + 1) = (m + 2) ^ (d1 + d2) * (m + 2) := pow_succ _ _
    have e4 : (m + 2) ^ (d1 + d2) * 2 ≤ (m + 2) ^ (d1 + d2) * (m + 2) := Nat.mul_le_mul_left _ b
    have := h1 m
    have := h2 m
    omega
  | monomial n a =>
    refine ⟨a + n, fun m => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    have e1 : a ≤ (m + 2) ^ a := (Nat.lt_pow_self (by omega : 1 < m + 2)).le
    have e2 : m ^ n ≤ (m + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    exact Nat.mul_le_mul e1 e2

/-- An exponent that is linear in `N^k + N` fits under `N^a`, up to an additive constant. -/
theorem exp_fit (K k : ℕ) : ∃ a : ℕ, ∀ N : ℕ, 2 ^ (K * (N ^ k + N + 1)) ≤ 2 ^ (N ^ a) + a := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 2 ^ (3 * K) := ⟨_, rfl⟩
  refine ⟨c + 3 * K + k + 1, fun N => ?_⟩
  by_cases hN : N ≤ 1
  · have h1 : N ^ k + N + 1 ≤ 3 := by
      have : N ^ k ≤ 1 := by
        calc N ^ k ≤ 1 ^ k := Nat.pow_le_pow_left hN k
          _ = 1 := one_pow k
      omega
    have h2 : 2 ^ (K * (N ^ k + N + 1)) ≤ c := by
      rw [hc]
      exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_comm 3 K]; exact Nat.mul_le_mul_left K h1)
    exact h2.trans (le_trans (by omega : c ≤ c + 3 * K + k + 1) (Nat.le_add_left _ _))
  · have hN2 : 2 ≤ N := by omega
    refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) (Nat.le_add_right _ _)
    have e1 : N ^ k ≤ N ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : N ≤ N ^ (k + 1) := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e3 : 1 ≤ N ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have h1 : N ^ k + N + 1 ≤ 3 * N ^ (k + 1) := by omega
    have h2 : 3 * K ≤ N ^ (3 * K) := (Nat.lt_pow_self (by omega : 1 < N)).le
    calc K * (N ^ k + N + 1) ≤ K * (3 * N ^ (k + 1)) := Nat.mul_le_mul_left K h1
      _ = (3 * K) * N ^ (k + 1) := by ring
      _ ≤ N ^ (3 * K) * N ^ (k + 1) := Nat.mul_le_mul_right _ h2
      _ = N ^ (3 * K + (k + 1)) := (pow_add N _ _).symm
      _ ≤ N ^ (c + 3 * K + k + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem val_append (a b : List Bool) : val (a ++ b) = val a + 2 ^ a.length * val b := by
  induction a with
  | nil => simp [val]
  | cons x a ih =>
    simp only [List.cons_append, val, ih, List.length_cons, pow_succ]
    ring

theorem ofFn_getD (l : List Bool) (N : ℕ) (h : N = l.length) :
    List.ofFn (fun i : Fin N => l.getD i.val false) = l := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

end SP307

#print axioms SP307.exp_fit
#print axioms SP307.PT_polyEval
#print axioms SP271.Machines.out_length
