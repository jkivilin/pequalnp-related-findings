import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_lib_25639
import PEqualNP.Library.Machines.ComposeTime
import PEqualNP.Library.Helpers.PadMap
import PEqualNP.Library.Helpers.PadTest

/-
  template-in-p/TemplateInP.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_56c4f491.
-/

/-!
# A template's answer is decided in time `c (len + 2)^(a r + b) + c`, with `a`, `b` absolute

One evaluator `V` for all rule lists, written once in the Words calculus of the merged
`PEqualNP.Outside.L_lib_25639`: its input holds `n^r` in unary, the number of rules, the
rules as data, and the graph bits. Being one function, it has one time polynomial. For a
fixed list the decider prepends the rule data (bit by bit, linear time), multiplies the unary
counter by `n` exactly `r` times with one fixed function, and runs `V`; the merged `comp_time`
gives the explicit bound.
-/

namespace SP73

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library
open PEqualNP.UniformTemplate

variable {α : Type} {e : α → Word}

/-! ## Word-level helpers -/

theorem ifp {c : Prop} [Decidable c] {β : Type} (a b : β) (h : c) : (if c then a else b) = a := by
  simp [h]
theorem ifn {c : Prop} [Decidable c] {β : Type} (a b : β) (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem bIf {p : α → Prop} [DecidablePred p] {a b : α → Bool}
    (hp : Test e p) (ha : B e a) (hb : B e b) : B e (fun x => if p x then a x else b x) := by
  refine wEq (propIf hp ha hb) (fun x => ?_)
  show (if p x then [a x] else [b x]) = [if p x then a x else b x]
  split <;> rfl

/-- The `i`-th tail of an encoded list. -/
noncomputable def tlI (i : ℕ) (w : Word) : Word := (fun t : Word => (unpairB t).2)^[i] w

/-- The `k`-th entry of an encoded list of words, the empty word beyond its end. -/
noncomputable def itemW (k : ℕ) (lv : Word) : Word := (unpairB (tlI k lv)).1

theorem itemW_enc (l : List Word) (k : ℕ) : itemW k (encList id l) = l.getD k [] := by
  unfold itemW tlI
  rw [encDrop]
  by_cases h : k < l.length
  · rw [List.drop_eq_getElem_cons h, encCons, unpairB_pairB, List.getD_eq_getElem _ _ h]
    rfl
  · rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

theorem wItem {k : α → ℕ} {lv : α → Word} (hk : N e k) (hl : W e lv) :
    W e (fun x => itemW (k x) (lv x)) := by
  have htl : W e (fun x => tlI (k x) (lv x)) := by
    refine wEq (wTwo hk hl (fun n s => (fun t : Word => (unpairB t).2)^[n.length] s)
      (fun hu hv => cpt_iter cpt_unpairB2 0
        (fun y => by have := unpairB_length y; omega) hu hv)) (fun x => ?_)
    simp only [un_length]
    rfl
  exact wFst htl

/-- One division by the first component. -/
noncomputable def dv (y : Word) : Word :=
  pairB (unpairB y).1 (un ((unpairB y).2.length / (unpairB y).1.length))

theorem dv_time : WordTime dv :=
  realize (wEq (wPair (wFst wId) (nDiv (wLen (wSnd wId)) (wLen (wFst wId)))) (fun _ => rfl))

theorem dv_len (y : Word) : (dv y).length ≤ y.length + 1 := by
  have h := unpairB_length y
  unfold dv
  rw [pairB_length, un_length]
  have := Nat.div_le_self (unpairB y).2.length (unpairB y).1.length
  omega

theorem dv_iter (n t : ℕ) : ∀ k, dv^[k] (pairB (un n) (un t)) = pairB (un n) (un (t / n ^ k)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold dv
    rw [unpairB_pairB]
    simp only [un_length]
    rw [Nat.div_div_eq_div_mul, ← pow_succ]

/-- `t / n^k` with all three computed. -/
theorem nDivPow {t n k : α → ℕ} (ht : N e t) (hn : N e n) (hk : N e k) :
    N e (fun x => t x / n x ^ k x) := by
  have hi : WordTime (fun s => dv^[((unpairB s).1).length] ((unpairB s).2)) :=
    cpt_iter dv_time 1 dv_len cpt_unpairB1 cpt_unpairB2
  refine wEq (wSnd (wOne (wPair hk (wPair hn ht)) hi)) (fun x => ?_)
  show (unpairB (dv^[((unpairB (pairB (un (k x)) (pairB (un (n x)) (un (t x))))).1).length]
    ((unpairB (pairB (un (k x)) (pairB (un (n x)) (un (t x))))).2))).2 = _
  rw [unpairB_pairB]
  simp only [un_length]
  rw [dv_iter, unpairB_pairB]

/-- One multiplication cut at the cap. -/
noncomputable def cpw (y : Word) : Word :=
  pairB (unpairB y).1 (pairB (unpairB (unpairB y).2).1
    (un (min ((unpairB (unpairB y).2).2.length * (unpairB (unpairB y).2).1.length)
      (unpairB y).1.length)))

theorem cpw_time : WordTime cpw :=
  realize (wEq (wPair (wFst wId) (wPair (wFst (wSnd wId))
    (nMin (nMul (wLen (wSnd (wSnd wId))) (wLen (wFst (wSnd wId)))) (wLen (wFst wId)))))
    (fun _ => rfl))

theorem cap_arith (n k C : ℕ) : min (min (n ^ k) C * n) C = min (n ^ (k + 1)) C := by
  rw [pow_succ]
  rcases Nat.le_total (n ^ k) C with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have h1 : C ≤ C * n := Nat.le_mul_of_pos_right C h0
      have h2 : C * n ≤ n ^ k * n := Nat.mul_le_mul_right n h
      rw [Nat.min_eq_right h1, Nat.min_eq_right (h1.trans h2)]

theorem cpw_iter (c : Word) (n : ℕ) : ∀ k, cpw^[k] (pairB c (pairB (un n) (un (min 1 c.length))))
    = pairB c (pairB (un n) (un (min (n ^ k) c.length))) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold cpw
    rw [unpairB_pairB, unpairB_pairB]
    simp only [un_length]
    rw [cap_arith]

/-- `min (n^k) c` with all three computed. -/
theorem nCapPow {n k c : α → ℕ} (hn : N e n) (hk : N e k) (hc : N e c) :
    N e (fun x => min (n x ^ k x) (c x)) := by
  have hi : WordTime (fun s => cpw^[((unpairB s).1).length] ((unpairB s).2)) := by
    refine cpt_iterMeasure cpw_time (fun y => (unpairB y).1.length + 2) 2 ?_ ?_ ?_
      cpt_unpairB1 cpt_unpairB2
    · intro y
      show (unpairB (cpw y)).1.length + 2 ≤ _
      unfold cpw
      rw [unpairB_pairB]
    · intro y
      have h1 := unpairB_length y
      have h2 := unpairB_length (unpairB y).2
      unfold cpw
      rw [pairB_length, pairB_length, un_length]
      omega
    · intro y
      have h1 := unpairB_length y
      show (unpairB y).1.length + 2 ≤ _
      omega
  refine wEq (wSnd (wSnd (wOne (wPair hk (wPair hc (wPair hn (nMin (nK 1) hc)))) hi)))
    (fun x => ?_)
  show (unpairB (unpairB (cpw^[((unpairB (pairB (un (k x))
      (pairB (un (c x)) (pairB (un (n x)) (un (min 1 (c x))))))).1).length]
    ((unpairB (pairB (un (k x))
      (pairB (un (c x)) (pairB (un (n x)) (un (min 1 (c x))))))).2))).2).2 = _
  rw [unpairB_pairB]
  simp only [un_length]
  have h := cpw_iter (un (c x)) (n x) (k x)
  rw [un_length] at h
  rw [h, unpairB_pairB, unpairB_pairB]

/-! ## The number of vertices from the number of pairs -/

theorem tri_succ (k : ℕ) : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ j =>
    show (j + 2) * (j + 1) / 2 = (j + 1) * j / 2 + (j + 1)
    have h : (j + 2) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri_succ]; omega

theorem tri_ge (n : ℕ) : n ≤ n * (n - 1) / 2 + 1 := by
  induction n with
  | zero => omega
  | succ n ih => rw [tri_succ]; omega

theorem tri_iff (n k : ℕ) (hn : 1 ≤ n) : k * (k - 1) / 2 ≤ n * (n - 1) / 2 ↔ k < n + 1 := by
  constructor
  · intro h
    by_contra hk
    have h1 : (n + 1) * (n + 1 - 1) / 2 ≤ k * (k - 1) / 2 := tri_mono (by omega)
    rw [tri_succ] at h1
    omega
  · intro h
    exact tri_mono (by omega)

/-- The `n ≥ 1` with `n (n - 1) / 2 = len`, when there is one. -/
noncomputable def nOf (len : ℕ) : ℕ :=
  ((List.range (len + 2)).flatMap (fun k => if k * (k - 1) / 2 ≤ len then [true] else [])).length - 1

theorem nOf_tri (n : ℕ) (hn : 1 ≤ n) : nOf (n * (n - 1) / 2) = n := by
  unfold nOf
  simp only [tri_iff n _ hn]
  rw [rangeCut, un_length]
  have := tri_ge n
  omega

theorem ite_len (P : ℕ → Prop) [DecidablePred P] (l : List ℕ) :
    (l.flatMap (fun k => if P k then [true] else [])).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : (if P a then [true] else []).length ≤ 1 := by split <;> simp
    omega

theorem nOf_le (len : ℕ) : nOf len ≤ len + 1 := by
  unfold nOf
  have := ite_len (fun k => k * (k - 1) / 2 ≤ len) (List.range (len + 2))
  rw [List.length_range] at this
  omega

theorem nOfN {len : α → ℕ} (h : N e len) : N e (fun x => nOf (len x)) :=
  nSub (wLen (wRange (n := fun x => len x + 2)
    (f := fun k x => if k * (k - 1) / 2 ≤ len x then [true] else []) (nAdd h (nK 2))
    (propIf (nLe (nDiv (nMul wIndex (nSub wIndex (nK 1))) (nK 2)) (wLift h))
      (wK [true]) (wK [])))) (nK 1)

/-! ## Edges, digits, rule codes -/

/-- Adjacency read off the graph bits. -/
def edgeW (x : Word) (u v : ℕ) : Bool := !decide (u = v) && x.getD (pairIdx u v) false

theorem adj_eq (m len : ℕ) (hm : m < 2 ^ len) (u v : ℕ) :
    adj m u v = edgeW ((List.range len).map (fun i => Nat.testBit m i)) u v := by
  unfold adj edgeW
  have h1 : (u != v) = !decide (u = v) := by
    by_cases h : u = v <;> simp [h]
  rw [h1]
  congr 1
  by_cases h : pairIdx u v < len
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact h),
      List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by rw [List.length_map, List.length_range]; omega)]
    exact Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem wEdge {x : α → Word} {u v : α → ℕ} (hx : W e x) (hu : N e u) (hv : N e v) :
    B e (fun y => edgeW (x y) (u y) (v y)) := by
  have hp : N e (fun y => pairIdx (u y) (v y)) :=
-- github.com/jkivilin/pequalnp-related-findings · template-in-p/TemplateInP.lean · wm__gh_jkivilin_56c4f491_1
    wEq (nAdd (nDiv (nMul (nMax hu hv) (nSub (nMax hu hv) (nK 1))) (nK 2)) (nMin hu hv))
      (fun _ => rfl)
  exact bAnd (bNot (nEq hu hv)) (bGet hx hp)

theorem nDig {n t a : α → ℕ} (hn : N e n) (ht : N e t) (ha : N e a) :
    N e (fun x => dig (n x) (t x) (a x)) :=
  nMod (nDivPow ht hn (nSub ha (nK 1))) hn

/-- `setDig` with the power cut at the table size. -/
def setDigC (n N t a v : ℕ) : ℕ :=
  t - dig n t a * min (n ^ (a - 1)) N + v * min (n ^ (a - 1)) N

theorem setDigC_eq (n N t a v : ℕ) (h : n ^ (a - 1) ≤ N) : setDigC n N t a v = setDig n t a v := by
  unfold setDigC setDig
  rw [Nat.min_eq_left h]

theorem nSetC {n M t a v : α → ℕ} (hn : N e n) (hN : N e M) (ht : N e t) (ha : N e a)
    (hv : N e v) : N e (fun x => setDigC (n x) (M x) (t x) (a x) (v x)) :=
  nAdd (nSub ht (nMul (nDig hn ht ha) (nCapPow hn (nSub ha (nK 1)) hN)))
    (nMul hv (nCapPow hn (nSub ha (nK 1)) hN))

/-- A table entry of an encoded list of tables. -/
noncomputable def lookW (lv : Word) (i t : ℕ) : Bool := (itemW (i - 1) lv).getD t false

theorem wLook {lv : α → Word} {i t : α → ℕ} (hl : W e lv) (hi : N e i) (ht : N e t) :
    B e (fun x => lookW (lv x) (i x) (t x)) :=
  bGet (wItem (nSub hi (nK 1)) hl) ht

def kindOf : Rule → ℕ
  | .E _ _ => 0 | .eq _ _ => 1 | .lt _ _ => 2 | .and _ _ => 3
  | .or _ _ => 4 | .ex _ _ => 5 | .not _ => 6 | .prev _ => 7

def argA : Rule → ℕ
  | .E a _ => a | .eq a _ => a | .lt a _ => a | .and i _ => i
  | .or i _ => i | .ex a _ => a | .not i => i | .prev i => i

def argB : Rule → ℕ
  | .E _ b => b | .eq _ b => b | .lt _ b => b | .and _ k => k
  | .or _ k => k | .ex _ i => i | .not _ => 0 | .prev _ => 0

/-- A rule as a word: its kind and its two numbers in unary. -/
noncomputable def ruleCode (rl : Rule) : Word :=
  pairB (un (kindOf rl)) (pairB (un (argA rl)) (un (argB rl)))

noncomputable def rk (w : Word) : ℕ := (unpairB w).1.length
noncomputable def ra (w : Word) : ℕ := (unpairB (unpairB w).2).1.length
noncomputable def rb (w : Word) : ℕ := (unpairB (unpairB w).2).2.length

theorem rk_code (rl : Rule) : rk (ruleCode rl) = kindOf rl := by
  unfold rk ruleCode; rw [unpairB_pairB, un_length]
theorem ra_code (rl : Rule) : ra (ruleCode rl) = argA rl := by
  unfold ra ruleCode; rw [unpairB_pairB, unpairB_pairB, un_length]
theorem rb_code (rl : Rule) : rb (ruleCode rl) = argB rl := by
  unfold rb ruleCode; rw [unpairB_pairB, unpairB_pairB, un_length]

/-- The value of a rule given as data at the tuple `t`. -/
noncomputable def rv (n N : ℕ) (x prvW curW : Word) (k a b t : ℕ) : Bool :=
  if k = 0 then edgeW x (dig n t a) (dig n t b)
  else if k = 1 then decide (dig n t a = dig n t b)
  else if k = 2 then decide (dig n t a < dig n t b)
  else if k = 3 then lookW curW a t && lookW curW b t
  else if k = 4 then lookW curW a t || lookW curW b t
  else if k = 5 then (List.range n).any (fun v => lookW curW b (setDigC n N t a v))
  else if k = 6 then !lookW curW a t
  else lookW prvW a t

theorem wRv {n M k a b t : α → ℕ} {x p c : α → Word} (hn : N e n) (hN : N e M) (hk : N e k)
    (ha : N e a) (hb : N e b) (ht : N e t) (hx : W e x) (hp : W e p) (hc : W e c) :
    B e (fun y => rv (n y) (M y) (x y) (p y) (c y) (k y) (a y) (b y) (t y)) := by
  have hda := nDig hn ht ha
  have hdb := nDig hn ht hb
  have hex : B e (fun y => (List.range (n y)).any
      (fun v => lookW (c y) (b y) (setDigC (n y) (M y) (t y) (a y) v))) :=
    wExists (n := n) (f := fun v y => lookW (c y) (b y) (setDigC (n y) (M y) (t y) (a y) v)) hn
      (wLook (wLift hc) (wLift hb)
        (nSetC (wLift hn) (wLift hN) (wLift ht) (wLift ha) wIndex))
  exact bIf (nEq hk (nK 0)) (wEdge hx hda hdb)
    (bIf (nEq hk (nK 1)) (nEq hda hdb)
    (bIf (nEq hk (nK 2)) (nLt hda hdb)
    (bIf (nEq hk (nK 3)) (bAnd (wLook hc ha ht) (wLook hc hb ht))
    (bIf (nEq hk (nK 4)) (bOr (wLook hc ha ht) (wLook hc hb ht))
    (bIf (nEq hk (nK 5)) hex
    (bIf (nEq hk (nK 6)) (bNot (wLook hc ha ht)) (wLook hp ha ht)))))))

/-- The table of a rule given as a word. -/
noncomputable def tabW (n N : ℕ) (x prvW curW w : Word) : Word :=
  (List.range N).map (fun t => rv n N x prvW curW (rk w) (ra w) (rb w) t)

theorem wTab {n M : α → ℕ} {x p c w : α → Word} (hn : N e n) (hN : N e M) (hx : W e x)
    (hp : W e p) (hc : W e c) (hw : W e w) :
    W e (fun y => tabW (n y) (M y) (x y) (p y) (c y) (w y)) :=
  bMap (n := M) (f := fun t y => rv (n y) (M y) (x y) (p y) (c y) (rk (w y)) (ra (w y)) (rb (w y)) t)
    hN (wRv (wLift hn) (wLift hN) (wLift (wLen (wFst hw))) (wLift (wLen (wFst (wSnd hw))))
      (wLift (wLen (wSnd (wSnd hw)))) wIndex (wLift hx) (wLift hp) (wLift hc))

/-! ## The data-driven table agrees with the merged table model -/

/-- A table entry of a list of tables. -/
def look (v : List Word) (i t : ℕ) : Bool := (v.getD (i - 1) []).getD t false

/-- The value of a rule at a tuple, as in the merged `tableRule`. -/
def rvR (n : ℕ) (edge : ℕ → ℕ → Bool) (prv cur : List Word) : Rule → ℕ → Bool
  | .E a b, t => edge (dig n t a) (dig n t b)
  | .eq a b, t => dig n t a == dig n t b
  | .lt a b, t => decide (dig n t a < dig n t b)
  | .and i j, t => look cur i t && look cur j t
  | .or i j, t => look cur i t || look cur j t
  | .not i, t => !look cur i t
  | .ex a i, t => (List.range n).any fun v => look cur i (setDig n t a v)
  | .prev i, t => look prv i t

theorem tableRule_eq (n r : ℕ) (edge : ℕ → ℕ → Bool) (prv cur : List Word) (rl : Rule) :
    tableRule n r edge prv cur rl = (List.range (n ^ r)).map (rvR n edge prv cur rl) := by
  cases rl <;> rfl

theorem tableRule_len (n r : ℕ) (edge : ℕ → ℕ → Bool) (prv cur : List Word) (rl : Rule) :
    (tableRule n r edge prv cur rl).length = n ^ r := by
  rw [tableRule_eq, List.length_map, List.length_range]

theorem lookW_enc (l : List Word) (i t : ℕ) : lookW (encList id l) i t = look l i t := by
  unfold lookW look
  rw [itemW_enc]

theorem tab_correct (n r m : ℕ) (x : Word) (hx : ∀ u v, adj m u v = edgeW x u v)
    (prv cur : List Word) (rl : Rule) (hex : ∀ a i, rl = Rule.ex a i → n ^ (a - 1) ≤ n ^ r) :
    tabW n (n ^ r) x (encList id prv) (encList id cur) (ruleCode rl)
      = tableRule n r (adj m) prv cur rl := by
  rw [tableRule_eq]
  unfold tabW
  rw [rk_code, ra_code, rb_code]
  apply List.map_congr_left
  intro t _
  cases rl with
  | ex a i =>
    have h := hex a i rfl
    simp [rv, kindOf, argA, argB, rvR, lookW_enc, fun t v => setDigC_eq n (n ^ r) t a v h]
  | eq a b =>
    simp [rv, kindOf, argA, argB, rvR]
    rfl
  | lt a b =>
    simp [rv, kindOf, argA, argB, rvR]
    rfl
  | _ => simp [rv, kindOf, argA, argB, rvR, hx, lookW_enc]

theorem wfAux_ex (r d : ℕ) (ordered : Bool) (T : List Rule) : ∀ j : ℕ,
    wfAux r d ordered j T = true → ∀ rl ∈ T, ∀ a i, rl = Rule.ex a i → a ≤ r := by
  induction T with
  | nil => intro j _ rl hrl; exact absurd hrl List.not_mem_nil
  | cons r0 T ih =>
    intro j h rl hrl a i he
    rcases List.mem_cons.mp hrl with rfl | hmem
    · subst he
      simp [wfAux] at h
      omega
    · simp only [wfAux, Bool.and_eq_true] at h
      exact ih _ h.2 rl hmem a i he

theorem wf_ex (r : ℕ) (ordered : Bool) (T : List Rule) (h : WellFormed r ordered T = true) :
    ∀ rl ∈ T, ∀ a i, rl = Rule.ex a i → a ≤ r := by
  unfold WellFormed at h
  rw [Bool.and_eq_true] at h
  exact wfAux_ex r _ ordered T 0 h.2

/-! ## The state machine -/

noncomputable def mk (c nn a u : Word) : Word := pairB c (pairB nn (pairB a u))
noncomputable def pc (y : Word) : Word := (unpairB y).1
noncomputable def pn (y : Word) : Word := (unpairB (unpairB y).2).1
noncomputable def pa (y : Word) : Word := (unpairB (unpairB (unpairB y).2).2).1
noncomputable def pu (y : Word) : Word := (unpairB (unpairB (unpairB y).2).2).2

theorem pc_mk (c nn a u : Word) : pc (mk c nn a u) = c := by
  unfold pc mk; rw [unpairB_pairB]
theorem pn_mk (c nn a u : Word) : pn (mk c nn a u) = nn := by
  unfold pn mk; rw [unpairB_pairB, unpairB_pairB]
theorem pa_mk (c nn a u : Word) : pa (mk c nn a u) = a := by
  unfold pa mk; rw [unpairB_pairB, unpairB_pairB, unpairB_pairB]
theorem pu_mk (c nn a u : Word) : pu (mk c nn a u) = u := by
  unfold pu mk; rw [unpairB_pairB, unpairB_pairB, unpairB_pairB]

/-- The state: budget, the evaluator's input, the previous round's tables, this round's tables
so far, their number in unary. -/
noncomputable def mk5 (bud z prv cur jw : Word) : Word := mk bud z prv (pairB cur jw)
noncomputable def sc (y : Word) : Word := (unpairB (pu y)).1
noncomputable def sj (y : Word) : Word := (unpairB (pu y)).2

theorem sc_mk5 (bud z prv cur jw : Word) : sc (mk5 bud z prv cur jw) = cur := by
  unfold sc mk5; rw [pu_mk, unpairB_pairB]
theorem sj_mk5 (bud z prv cur jw : Word) : sj (mk5 bud z prv cur jw) = jw := by
  unfold sj mk5; rw [pu_mk, unpairB_pairB]
theorem pc_mk5 (bud z prv cur jw : Word) : pc (mk5 bud z prv cur jw) = bud := pc_mk _ _ _ _
theorem pn_mk5 (bud z prv cur jw : Word) : pn (mk5 bud z prv cur jw) = z := pn_mk _ _ _ _
theorem pa_mk5 (bud z prv cur jw : Word) : pa (mk5 bud z prv cur jw) = prv := pa_mk _ _ _ _

/-- One step: the next rule's table, or the end of a round. The evaluator's input `z` holds
the table size in unary, the number of rules in unary, the rule words, the graph bits. -/
noncomputable def stp (y : Word) : Word :=
  if (sj y).length < (pn (pn y)).length then
    mk5 (pc y) (pn y) (pa y)
      ((sc y ++ pairB (tabW (nOf (pu (pn y)).length) (pc (pn y)).length (pu (pn y)) (pa y) (sc y)
        (itemW (sj y).length (pa (pn y)))) []).take (pc y).length)
      ((sj y ++ [true]).take (pc y).length)
  else mk5 (pc y) (pn y) (sc y) [] []

theorem stp_time : WordTime stp := by
  have hb : W (id : Word → Word) pc := wFst wId
  have hz : W (id : Word → Word) pn := wFst (wSnd wId)
  have hp : W (id : Word → Word) pa := wFst (wSnd (wSnd wId))
  have hu : W (id : Word → Word) pu := wSnd (wSnd (wSnd wId))
  have hcur : W (id : Word → Word) sc := wFst hu
  have hj : W (id : Word → Word) sj := wSnd hu
  have hpad : W (id : Word → Word) (fun y => pc (pn y)) := wFst hz
  have hcl : W (id : Word → Word) (fun y => pn (pn y)) := wFst (wSnd hz)
  have htc : W (id : Word → Word) (fun y => pa (pn y)) := wFst (wSnd (wSnd hz))
  have hx : W (id : Word → Word) (fun y => pu (pn y)) := wSnd (wSnd (wSnd hz))
  have htab := wTab (nOfN (wLen hx)) (wLen hpad) hx hp hcur (wItem (wLen hj) htc)
  have b1 := wPair hb (wPair hz (wPair hp (wPair
    (wTake (wLen hb) (wApp hcur (wPair htab (wK []))))
    (wTake (wLen hb) (wApp hj (wK [true]))))))
  have b2 := wPair hb (wPair hz (wPair hcur (wPair (wK []) (wK []))))
  exact realize (wEq (propIf (nLt (wLen hj) (wLen hcl)) b1 b2) (fun _ => rfl))

theorem stp_len (y : Word) : (stp y).length ≤ y.length + (3 * (pc y).length + 4) := by
  have h1 := unpairB_length y
  have h2 := unpairB_length (unpairB y).2
  have h3 := unpairB_length (unpairB (unpairB y).2).2
  have h4 := unpairB_length (pu y)
  unfold stp
  split
  · unfold mk5 mk
    rw [pairB_length, pairB_length, pairB_length, pairB_length, List.length_take,
      List.length_take]
    simp only [sc, sj, pc, pn, pa, pu] at *
    omega
  · unfold mk5 mk
    rw [pairB_length, pairB_length, pairB_length, pairB_length]
    simp only [sc, sj, pc, pn, pu, List.length_nil] at *
    omega

theorem stp_pc (y : Word) : pc (stp y) = pc y := by
  unfold stp
  split <;> rw [pc_mk5]

theorem wIterS {cnt : α → ℕ} {arg : α → Word} (hc : N e cnt) (ha : W e arg) :
    W e (fun x => stp^[cnt x] (arg x)) := by
  have hi : WordTime (fun s => stp^[((unpairB s).1).length] ((unpairB s).2)) := by
    refine cpt_iterMeasure stp_time (fun y => 3 * (pc y).length + 4) 4 ?_ stp_len ?_
      cpt_unpairB1 cpt_unpairB2
    · intro y
      show 3 * (pc (stp y)).length + 4 ≤ _
-- github.com/jkivilin/pequalnp-related-findings · template-in-p/TemplateInP.lean · wm__gh_jkivilin_56c4f491_2
      rw [stp_pc]
    · intro y
      have h := unpairB_length y
      show 3 * (pc y).length + 4 ≤ _
      unfold pc
      omega
  refine wEq (wOne (wPair hc ha) hi) (fun x => ?_)
  show stp^[((unpairB (pairB (un (cnt x)) (arg x))).1).length]
    ((unpairB (pairB (un (cnt x)) (arg x))).2) = _
  rw [unpairB_pairB]
  simp only [un_length]

/-! ## The run on a real input -/

theorem enc_len_le (c : ℕ) (l : List Word) (h : ∀ u ∈ l, u.length ≤ c) :
    (encList id l).length ≤ l.length * (2 * c + 1) := by
  induction l with
  | nil => simp [encList]
  | cons a l ih =>
    rw [encCons, pairB_length, List.length_cons, Nat.add_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    show 2 * a.length + (encList id l).length + 1 ≤ _
    omega

theorem enc_snoc (l : List Word) (a : Word) :
    encList id (l ++ [a]) = encList id l ++ pairB a [] := by
  rw [encApp, encCons]
  rfl

/-- The input of the evaluator for a list `T` at table size `M`. -/
noncomputable def zIn (M : ℕ) (T : List Rule) (x : Word) : Word :=
  mk (un M) (un T.length) (encList id (T.map ruleCode)) x

/-- A state of the run. -/
noncomputable def Sst (bud z : Word) (prv cur : List Word) : Word :=
  mk5 bud z (encList id prv) (encList id cur) (un cur.length)

theorem step_app (n r m : ℕ) (T : List Rule) (x bud : Word)
    (hx : ∀ u v, adj m u v = edgeW x u v) (hn : nOf x.length = n)
    (hex : ∀ rl ∈ T, ∀ a i, rl = Rule.ex a i → n ^ (a - 1) ≤ n ^ r)
    (hb : T.length * (2 * n ^ r + 1) + T.length ≤ bud.length)
    (prv cur : List Word) (hj : cur.length < T.length) (hc : ∀ c ∈ cur, c.length = n ^ r) :
    stp (Sst bud (zIn (n ^ r) T x) prv cur)
      = Sst bud (zIn (n ^ r) T x) prv (cur ++ [tableRule n r (adj m) prv cur T[cur.length]]) := by
  have hlen1 : (cur ++ [tableRule n r (adj m) prv cur T[cur.length]]).length ≤ T.length := by
    rw [List.length_append, List.length_cons, List.length_nil]; omega
  have henc : (encList id (cur ++ [tableRule n r (adj m) prv cur T[cur.length]])).length
      ≤ bud.length := by
    refine (enc_len_le (n ^ r) _ (fun u hu => ?_)).trans ?_
    · rcases List.mem_append.mp hu with h | h
      · exact (hc u h).le
      · rw [List.mem_singleton.mp h, tableRule_len]
    · exact (Nat.mul_le_mul_right _ hlen1).trans (by omega)
  have hitem : itemW cur.length (encList id (T.map ruleCode)) = ruleCode T[cur.length] := by
    rw [itemW_enc, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj),
      List.getElem_map]
  unfold stp Sst zIn
  rw [sj_mk5, pn_mk5, pn_mk, un_length, un_length, ifp _ _ hj, pc_mk5, pa_mk5, sc_mk5, pu_mk,
    pc_mk, pa_mk, un_length, hn, hitem,
    tab_correct n r m x hx prv cur T[cur.length] (hex _ (List.getElem_mem hj)),
    ← enc_snoc, List.take_of_length_le henc]
  have e : un cur.length ++ [true]
      = un (cur ++ [tableRule n r (adj m) prv cur T[cur.length]]).length := by
    rw [List.length_append, List.length_cons, List.length_nil]
    exact (List.replicate_succ' ..).symm
  rw [e, List.take_of_length_le (by rw [un_length]; omega)]

theorem step_switch (M : ℕ) (T : List Rule) (x bud : Word) (prv cur : List Word)
    (hj : cur.length = T.length) :
    stp (Sst bud (zIn M T x) prv cur) = Sst bud (zIn M T x) cur [] := by
  unfold stp Sst zIn
  rw [sj_mk5, pn_mk5, pn_mk, un_length, un_length, ifn _ _ (by omega), pc_mk5, sc_mk5]
  rfl

/-- The tables of the first `j` rules of a round. -/
noncomputable def curJ (n r m : ℕ) (T : List Rule) (prv : List Word) (j : ℕ) : List Word :=
  (T.take j).foldl (fun cur rl => cur ++ [tableRule n r (adj m) prv cur rl]) []

theorem curJ_succ (n r m : ℕ) (T : List Rule) (prv : List Word) (j : ℕ) (hj : j < T.length) :
    curJ n r m T prv (j + 1)
      = curJ n r m T prv j ++ [tableRule n r (adj m) prv (curJ n r m T prv j) T[j]] := by
  unfold curJ
  rw [List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

theorem curJ_props (n r m : ℕ) (T : List Rule) (prv : List Word) : ∀ j, j ≤ T.length →
    (curJ n r m T prv j).length = j ∧ ∀ c ∈ curJ n r m T prv j, c.length = n ^ r := by
  intro j
  induction j with
  | zero => intro _; exact ⟨rfl, fun c hc => absurd hc List.not_mem_nil⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [curJ_succ n r m T prv j (by omega)]
    refine ⟨by rw [List.length_append, h1]; rfl, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with h | h
    · exact h2 c h
    · rw [List.mem_singleton.mp h, tableRule_len]

theorem run_inner (n r m : ℕ) (T : List Rule) (x bud : Word)
    (hx : ∀ u v, adj m u v = edgeW x u v) (hn : nOf x.length = n)
    (hex : ∀ rl ∈ T, ∀ a i, rl = Rule.ex a i → n ^ (a - 1) ≤ n ^ r)
    (hb : T.length * (2 * n ^ r + 1) + T.length ≤ bud.length) (prv : List Word) :
    ∀ j, j ≤ T.length → stp^[j] (Sst bud (zIn (n ^ r) T x) prv [])
      = Sst bud (zIn (n ^ r) T x) prv (curJ n r m T prv j) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := curJ_props n r m T prv j (by omega)
    rw [Function.iterate_succ_apply', ih (by omega),
      step_app n r m T x bud hx hn hex hb prv _ (by rw [h1]; omega) h2,
      curJ_succ n r m T prv j (by omega)]
    simp only [h1]

theorem run_round (n r m : ℕ) (T : List Rule) (x bud : Word)
    (hx : ∀ u v, adj m u v = edgeW x u v) (hn : nOf x.length = n)
    (hex : ∀ rl ∈ T, ∀ a i, rl = Rule.ex a i → n ^ (a - 1) ≤ n ^ r)
    (hb : T.length * (2 * n ^ r + 1) + T.length ≤ bud.length) (prv : List Word) :
    stp^[T.length + 1] (Sst bud (zIn (n ^ r) T x) prv [])
      = Sst bud (zIn (n ^ r) T x) (tableRound n r (adj m) T prv) [] := by
  rw [Function.iterate_succ_apply', run_inner n r m T x bud hx hn hex hb prv T.length (Nat.le_refl _),
    step_switch _ T x bud prv _ (curJ_props n r m T prv T.length (Nat.le_refl _)).1]
  unfold curJ tableRound
  rw [List.take_length]

theorem run_all (n r m : ℕ) (T : List Rule) (x bud : Word)
    (hx : ∀ u v, adj m u v = edgeW x u v) (hn : nOf x.length = n)
    (hex : ∀ rl ∈ T, ∀ a i, rl = Rule.ex a i → n ^ (a - 1) ≤ n ^ r)
    (hb : T.length * (2 * n ^ r + 1) + T.length ≤ bud.length) :
    ∀ (k : ℕ) (prv : List Word), stp^[(T.length + 1) * k] (Sst bud (zIn (n ^ r) T x) prv [])
      = Sst bud (zIn (n ^ r) T x) (tableIter n r (adj m) T k prv) [] := by
  intro k
  induction k with
  | zero => intro prv; rfl
  | succ k ih =>
    intro prv
    rw [Nat.mul_succ, Function.iterate_add_apply, run_round n r m T x bud hx hn hex hb prv, ih]
    rfl

/-! ## The evaluator -/

/-- The final state of the run on an evaluator input. -/
noncomputable def Vst (z : Word) : Word :=
  stp^[((pn z).length + 1) * ((pn z).length * (pc z).length)]
    (mk5 (un ((pn z).length * (2 * (pc z).length + 1) + (pn z).length)) z
      (encList id ((List.range (pn z).length).map
        (fun _ => List.replicate (pc z).length false))) [] [])

/-- The evaluator: after the run, the last rule holds of every tuple. -/
noncomputable def V (z : Word) : Bool :=
  (List.range (pc z).length).all (fun t => lookW (pa (Vst z)) (pn z).length t)

theorem V_B : B (id : Word → Word) V := by
  have hL : N (id : Word → Word) (fun z => (pn z).length) := wLen (wFst (wSnd wId))
  have hM : N (id : Word → Word) (fun z => (pc z).length) := wLen (wFst wId)
  have hinit : L (id : Word → Word) id (fun z => (List.range (pn z).length).map
      (fun _ => List.replicate (pc z).length false)) :=
    lRange (v := id) (n := fun z => (pn z).length)
      (f := fun _ z => List.replicate (pc z).length false) hL
      (wRepeat (k := fun y : ℕ × Word => (pc y.2).length) (wLift hM) false)
  have hbud := nAdd (nMul hL (nAdd (nMul (nK 2) hM) (nK 1))) hL
  have hst0 : W (id : Word → Word) (fun z =>
      mk5 (un ((pn z).length * (2 * (pc z).length + 1) + (pn z).length)) z
        (encList id ((List.range (pn z).length).map
          (fun _ => List.replicate (pc z).length false))) [] []) :=
    wEq (wPair hbud (wPair wId (wPair hinit (wPair (wK []) (wK []))))) (fun _ => rfl)
  have hst : W (id : Word → Word) Vst := wIterS (nMul (nAdd hL (nK 1)) (nMul hL hM)) hst0
  exact wForall (n := fun z => (pc z).length)
    (f := fun t z => lookW (pa (Vst z)) (pn z).length t) hM
    (wLook (wLift (wFst (wSnd (wSnd hst)))) (wLift hL) wIndex)

theorem map_const_range (T : List Rule) (c : Word) :
    (List.range T.length).map (fun _ => c) = T.map (fun _ => c) := by
  rw [List.map_const', List.map_const', List.length_range]

/-- The evaluator is right on the input made for a well-formed list. -/
theorem V_correct (n r m : ℕ) (hn : 1 ≤ n) (hm : m < 2 ^ (n * (n - 1) / 2)) (T : List Rule)
    (hex : ∀ rl ∈ T, ∀ a i, rl = Rule.ex a i → a ≤ r) :
    V (zIn (n ^ r) T ((List.range (n * (n - 1) / 2)).map (fun i => Nat.testBit m i)))
      = answer n r m T := by
  rw [← tableAnswer_eq]
  have hx := adj_eq m (n * (n - 1) / 2) hm
  have hnn : nOf ((List.range (n * (n - 1) / 2)).map (fun i => Nat.testBit m i)).length = n := by
    rw [List.length_map, List.length_range, nOf_tri n hn]
  have hex' : ∀ rl ∈ T, ∀ a i, rl = Rule.ex a i → n ^ (a - 1) ≤ n ^ r :=
    fun rl hrl a i he => Nat.pow_le_pow_right hn (by have := hex rl hrl a i he; omega)
  have hrun := run_all n r m T _ (un (T.length * (2 * n ^ r + 1) + T.length)) hx hnn hex'
    (by rw [un_length]) (T.length * n ^ r) (T.map (fun _ => List.replicate (n ^ r) false))
  unfold V Vst
  have e1 : pn (zIn (n ^ r) T ((List.range (n * (n - 1) / 2)).map (fun i => Nat.testBit m i)))
      = un T.length := pn_mk _ _ _ _
  have e2 : pc (zIn (n ^ r) T ((List.range (n * (n - 1) / 2)).map (fun i => Nat.testBit m i)))
      = un (n ^ r) := pc_mk _ _ _ _
  rw [e1, e2]
  simp only [un_length]
  rw [map_const_range]
  have e3 : mk5 (un (T.length * (2 * n ^ r + 1) + T.length))
      (zIn (n ^ r) T ((List.range (n * (n - 1) / 2)).map (fun i => Nat.testBit m i)))
      (encList id (T.map (fun _ => List.replicate (n ^ r) false))) [] []
      = Sst (un (T.length * (2 * n ^ r + 1) + T.length))
        (zIn (n ^ r) T ((List.range (n * (n - 1) / 2)).map (fun i => Nat.testBit m i)))
        (T.map (fun _ => List.replicate (n ^ r) false)) [] := rfl
  rw [e3, hrun]
  unfold Sst
  rw [pa_mk5]
  simp only [lookW_enc]
  rfl

/-! ## Explicit time -/

open PEqualNP.Library.Machines (comp_time time_of_polyTime time_mono)

theorem poly_mono (q : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : q.eval a ≤ q.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i))

theorem poly_bound (p : Polynomial ℕ) : ∃ A, ∀ m, p.eval m ≤ A * (m + 1) ^ A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, hA⟩ := hp
    obtain ⟨B', hB⟩ := hq
    refine ⟨A + B', fun m => ?_⟩
    have h1 : (m + 1) ^ A ≤ (m + 1) ^ (A + B') := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (m + 1) ^ B' ≤ (m + 1) ^ (A + B') := Nat.pow_le_pow_right (by omega) (by omega)
    have a1 := (hA m).trans (Nat.mul_le_mul_left A h1)
    have a2 := (hB m).trans (Nat.mul_le_mul_left B' h2)
    rw [Polynomial.eval_add, Nat.add_mul]
    omega
  | monomial n a =>
    refine ⟨a + n, fun m => ?_⟩
    rw [Polynomial.eval_monomial]
    have h1 : m ^ n ≤ (m + 1) ^ n := Nat.pow_le_pow_left (by omega) n
    have h2 : (m + 1) ^ n ≤ (m + 1) ^ (a + n) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul (by omega) (h1.trans h2)

theorem polyTime_of_time {β βΓ : Type} {eb : β → List βΓ} {f : Word → β} (p : Polynomial ℕ)
    (h : ComputableInTime (fun x : List Bool => x) eb f (fun n => p.eval n)) :
    ComputableInPolyTime (fun x : List Bool => x) eb f := by
  obtain ⟨c, hc⟩ := h
  exact ⟨⟨c.toTM2ComputableAux, p, fun a =>
    ⟨(c.outputsFun a).toEvalsTo, (c.outputsFun a).steps_le_m.trans (hc _)⟩⟩⟩

/-- Prepending a fixed nonempty word takes linear time. -/
theorem prepend_time (w : Word) : ∀ b : Bool, ∃ c : ℕ,
    ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => b :: (w ++ x)) (fun n => c * n + c) := by
  have hcons : ∀ b : Bool, ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
-- github.com/jkivilin/pequalnp-related-findings · template-in-p/TemplateInP.lean · wm__gh_jkivilin_56c4f491_3
      (fun y : List Bool => b :: y) (fun n => 2 * n + 3) := by
    intro b
    cases b
    · exact PEqualNP.Library.Helpers.consFalse_time
    · exact PEqualNP.Library.Helpers.consTrue_time
  induction w with
  | nil =>
    intro b
    exact ⟨3, time_mono (hcons b) (fun n => by omega)⟩
  | cons b' w ih =>
    intro b
    obtain ⟨c, hc⟩ := ih b'
    have h := comp_time (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => x) (fun x : List Bool => b' :: (w ++ x)) (fun y : List Bool => b :: y)
      (fun n => c * n + c) (fun n => 2 * n + 3) (fun n => n + (w.length + 1)) hc (hcons b)
      (fun a b hab => by show 2 * a + 3 ≤ 2 * b + 3; omega)
      (fun a => by
        show (b' :: (w ++ a)).length ≤ a.length + (w.length + 1)
        rw [List.length_cons, List.length_append]; omega)
    refine ⟨c + 4 * w.length + 13, time_mono h (fun n => ?_)⟩
    have h1 : 4 * n ≤ (4 * w.length + 13) * n := Nat.mul_le_mul_right n (by omega)
    have h2 : (c + 4 * w.length + 13) * n = c * n + (4 * w.length + 13) * n := by ring
    rw [h2]
    generalize (4 * w.length + 13) * n = Kn at h1 ⊢
    generalize c * n = cn
    omega

/-- Composition after a function with time `C (n+2)^e1` and output length `K (n+2)^j`. -/
theorem comp_bound {γ γΓ : Type} (ec : γ → List γΓ) (G : Word → Word) (g : Word → γ)
    (p : Polynomial ℕ) (A : ℕ) (hA : ∀ m, p.eval m ≤ A * (m + 1) ^ A)
    (hg : ComputableInTime (fun x : List Bool => x) ec g (fun n => p.eval n))
    (C K e1 j e2 : ℕ)
    (hG : ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x) G
      (fun n => C * (n + 2) ^ e1))
    (hlen : ∀ x : Word, (G x).length ≤ K * (x.length + 2) ^ j)
    (h1 : e1 ≤ e2) (h2 : j ≤ e2) (h3 : j * A ≤ e2) :
    ComputableInTime (fun x : List Bool => x) ec (fun x => g (G x))
      (fun n => (C + 2 * K + 2 + A * (K + 1) ^ A) * (n + 2) ^ e2) := by
  have h := comp_time (fun x : List Bool => x) (fun x : List Bool => x) ec G g
    (fun n => C * (n + 2) ^ e1) (fun n => p.eval n) (fun n => K * (n + 2) ^ j) hG hg
    (fun a b hab => poly_mono p hab) hlen
  refine time_mono h (fun n => ?_)
  have hb : 1 ≤ n + 2 := by omega
  have hQ : 1 ≤ (n + 2) ^ e2 := Nat.one_le_pow _ _ (by omega)
  have q1 : C * (n + 2) ^ e1 ≤ C * (n + 2) ^ e2 :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_right hb h1)
  have q2 : K * (n + 2) ^ j ≤ K * (n + 2) ^ e2 :=
    Nat.mul_le_mul_left K (Nat.pow_le_pow_right hb h2)
  have q3 : 2 ≤ 2 * (n + 2) ^ e2 := by omega
  have hP : 1 ≤ (n + 2) ^ j := Nat.one_le_pow _ _ (by omega)
  have q4 : p.eval (K * (n + 2) ^ j) ≤ A * (K + 1) ^ A * (n + 2) ^ e2 := by
    refine (hA _).trans ?_
    rw [mul_assoc]
    refine Nat.mul_le_mul_left A ?_
    have e : K * (n + 2) ^ j + 1 ≤ (K + 1) * (n + 2) ^ j := by rw [Nat.add_mul]; omega
    calc (K * (n + 2) ^ j + 1) ^ A ≤ ((K + 1) * (n + 2) ^ j) ^ A := Nat.pow_le_pow_left e A
      _ = (K + 1) ^ A * (n + 2) ^ (j * A) := by rw [mul_pow, ← pow_mul]
      _ ≤ (K + 1) ^ A * (n + 2) ^ e2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb h3)
  show C * (n + 2) ^ e1 + (2 * (K * (n + 2) ^ j) + 2) + p.eval (K * (n + 2) ^ j) ≤ _
  calc C * (n + 2) ^ e1 + (2 * (K * (n + 2) ^ j) + 2) + p.eval (K * (n + 2) ^ j)
      ≤ C * (n + 2) ^ e2 + (2 * (K * (n + 2) ^ e2) + 2 * (n + 2) ^ e2)
          + A * (K + 1) ^ A * (n + 2) ^ e2 :=
        Nat.add_le_add (Nat.add_le_add q1 (Nat.add_le_add (Nat.mul_le_mul_left 2 q2) q3)) q4
    _ = (C + 2 * K + 2 + A * (K + 1) ^ A) * (n + 2) ^ e2 := by ring

/-! ## The front end: rule data, then `r` multiplications by `n` -/

/-- One multiplication of the unary table size by the number of vertices. -/
noncomputable def Smul (z : Word) : Word :=
  mk (un ((pc z).length * nOf (pu z).length)) (pn z) (pa z) (pu z)

theorem Smul_time : WordTime Smul :=
  realize (wEq (wPair (nMul (wLen (wFst wId)) (nOfN (wLen (wSnd (wSnd (wSnd wId))))))
    (wPair (wFst (wSnd wId)) (wPair (wFst (wSnd (wSnd wId))) (wSnd (wSnd (wSnd wId))))))
    (fun _ => rfl))

theorem Smul_iter (T : List Rule) (x : Word) : ∀ i : ℕ,
    Smul^[i] (zIn 1 T x) = zIn (nOf x.length ^ i) T x := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold Smul zIn
    rw [pc_mk, pn_mk, pa_mk, pu_mk, un_length, pow_succ]

theorem zIn_length (M : ℕ) (T : List Rule) (x : Word) :
    (zIn M T x).length
      = 2 * M + 2 * T.length + 2 * (encList id (T.map ruleCode)).length + x.length + 3 := by
  unfold zIn mk
  rw [pairB_length, pairB_length, pairB_length, un_length, un_length]
  omega

theorem zIn_prefix (T : List Rule) : ∃ w0 : Word, ∀ x : Word, zIn 1 T x = true :: (w0 ++ x) :=
  ⟨[false, true] ++ ((un T.length ++ false :: un T.length)
    ++ (un (encList id (T.map ruleCode)).length ++ false :: encList id (T.map ruleCode))),
    fun x => by simp [zIn, mk, pairBits]⟩

theorem front_len (T : List Rule) (i : ℕ) (x : Word) :
    (Smul^[i] (zIn 1 T x)).length
      ≤ (2 * T.length + 2 * (encList id (T.map ruleCode)).length + 6) * (x.length + 2) ^ (i + 1) := by
  rw [Smul_iter, zIn_length]
  have h1 : nOf x.length ^ i ≤ (x.length + 2) ^ (i + 1) :=
    (Nat.pow_le_pow_left (by have := nOf_le x.length; omega) i).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : x.length + 2 ≤ (x.length + 2) ^ (i + 1) := by
    calc x.length + 2 = (x.length + 2) ^ 1 := (pow_one _).symm
      _ ≤ (x.length + 2) ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  generalize (x.length + 2) ^ (i + 1) = P at h1 h2 ⊢
  generalize nOf x.length ^ i = M at h1 ⊢
  generalize (encList id (T.map ruleCode)).length = tc
  have h3 : (2 * T.length + 2 * tc + 6) * P = 2 * T.length * P + 2 * tc * P + 6 * P := by ring
  have h4 : 2 * T.length ≤ 2 * T.length * P := Nat.le_mul_of_pos_right _ (by omega)
  have h5 : 2 * tc ≤ 2 * tc * P := Nat.le_mul_of_pos_right _ (by omega)
  rw [h3]
  generalize 2 * T.length * P = a1 at h4 ⊢
  generalize 2 * tc * P = a2 at h5 ⊢
  omega

/-- The front end runs in time `C (n+2)^((D+1)(i+1))`, where `D` bounds the polynomial of the
multiplication step. -/
theorem front_time (pS : Polynomial ℕ) (D : ℕ) (hD : ∀ m, pS.eval m ≤ D * (m + 1) ^ D)
    (hS : ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x) Smul
      (fun n => pS.eval n)) (T : List Rule) : ∀ i : ℕ, ∃ C : ℕ,
    ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x => Smul^[i] (zIn 1 T x)) (fun n => C * (n + 2) ^ ((D + 1) * (i + 1))) := by
  intro i
  induction i with
  | zero =>
    obtain ⟨w0, hw0⟩ := zIn_prefix T
    obtain ⟨c, hc⟩ := prepend_time w0 true
    have e : (fun x => Smul^[0] (zIn 1 T x)) = fun x : List Bool => true :: (w0 ++ x) :=
      funext (fun x => hw0 x)
    rw [e]
    refine ⟨c, time_mono hc (fun n => ?_)⟩
    have h1 : n + 2 ≤ (n + 2) ^ ((D + 1) * (0 + 1)) := by
      calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
        _ ≤ (n + 2) ^ ((D + 1) * (0 + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : c * n + c ≤ c * (n + 2) := by rw [Nat.mul_add]; omega
    exact h2.trans (Nat.mul_le_mul_left c h1)
  | succ i ih =>
    obtain ⟨C, hC⟩ := ih
    have e : (fun x => Smul^[i + 1] (zIn 1 T x)) = fun x => Smul (Smul^[i] (zIn 1 T x)) :=
      funext (fun x => Function.iterate_succ_apply' _ _ _)
    rw [e]
    exact ⟨_, comp_bound (fun x : List Bool => x) _ Smul pS D hD hS C
      (2 * T.length + 2 * (encList id (T.map ruleCode)).length + 6)
      ((D + 1) * (i + 1)) (i + 1) ((D + 1) * (i + 1 + 1)) hC (front_len T i)
      (Nat.mul_le_mul_left _ (by omega))
      ((by omega : i + 1 ≤ i + 1 + 1).trans (Nat.le_mul_of_pos_left _ (by omega)))
      (by rw [Nat.mul_comm (i + 1) D]; exact Nat.mul_le_mul (by omega) (by omega))⟩

/-! ## The statement -/

theorem V_poly : ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool V := by
  obtain ⟨g, ⟨c⟩, hc⟩ := V_B
  have e (x : Word) : g x = [V x] := hc x
  refine ⟨⟨c.toTM2ComputableAux, c.time, fun x => ?_⟩⟩
  have := c.outputsFun x
  rw [e x] at this
  exact this

end SP73

open SP73
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library
open PEqualNP.UniformTemplate
open PEqualNP.Library.Machines (comp_time time_of_polyTime time_mono)

theorem X : ∃ a b : ℕ, ∀ (r : ℕ) (ordered : Bool) (T : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r ordered T = true → ∃ c : ℕ, ∃ L : Language Bool, L ∈ PEqualNP.Library.DTIME (fun len => c * (len + 2) ^ (a * r + b) + c) ∧ L ∈ PEqualNP.Library.P ∧ ∀ (n m : ℕ), 1 ≤ n → m < 2 ^ (n * (n - 1) / 2) → ((List.range (n * (n - 1) / 2)).map (fun i => Nat.testBit m i) ∈ L ↔ PEqualNP.UniformTemplate.answer n r m T = true) := by
  obtain ⟨pS, hS⟩ := time_of_polyTime Smul_time
  obtain ⟨pV, hV⟩ := time_of_polyTime V_poly
  obtain ⟨A1, hA1⟩ := poly_bound pS
  obtain ⟨A2, hA2⟩ := poly_bound pV
  have up : ∀ (A : ℕ) (p : Polynomial ℕ), (∀ m, p.eval m ≤ A * (m + 1) ^ A) → A ≤ A1 + A2 →
      ∀ m, p.eval m ≤ (A1 + A2) * (m + 1) ^ (A1 + A2) := fun A p h hle m =>
    (h m).trans (Nat.mul_le_mul hle (Nat.pow_le_pow_right (by omega) hle))
  have hD1 := up A1 pS hA1 (by omega)
  have hD2 := up A2 pV hA2 (by omega)
  refine ⟨A1 + A2 + 1, 2 * (A1 + A2 + 1), fun r ordered T hwf => ?_⟩
  obtain ⟨C, hC⟩ := front_time pS (A1 + A2) hD1 hS T r
  have hfin := comp_bound Computability.encodeBool _ V pV (A1 + A2) hD2 hV C
    (2 * T.length + 2 * (encList id (T.map ruleCode)).length + 6)
    ((A1 + A2 + 1) * (r + 1)) (r + 1) ((A1 + A2 + 1) * r + 2 * (A1 + A2 + 1)) hC (front_len T r)
    (by rw [Nat.mul_add]; omega)
    (by
      have : r + 1 ≤ (A1 + A2 + 1) * (r + 1) := Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.mul_add] at this; omega)
    (by
      generalize A1 + A2 = D
      have e1 : (r + 1) * D = D * r + D := by ring
      have e2 : (D + 1) * r = D * r + r := by ring
      rw [e1, e2]
      omega)
  refine ⟨_, ({x | V (Smul^[r] (zIn 1 T x)) = true} : Language Bool),
    ⟨fun x => V (Smul^[r] (zIn 1 T x)), fun _ => Iff.rfl,
      time_mono hfin (fun n => Nat.le_add_right _ _)⟩,
    ⟨fun x => V (Smul^[r] (zIn 1 T x)), fun _ => Iff.rfl,
      polyTime_of_time (Polynomial.C _ * (Polynomial.X + Polynomial.C 2) ^ _)
        (time_mono hfin (fun n => by
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X]
          exact Nat.le_refl _))⟩,
    fun n m hn hm => ?_⟩
  show V (Smul^[r] (zIn 1 T ((List.range (n * (n - 1) / 2)).map (fun i => Nat.testBit m i))))
    = true ↔ _
  rw [Smul_iter, List.length_map, List.length_range, nOf_tri n hn,
    V_correct n r m hn hm T (wf_ex r ordered T hwf)]


#print axioms SP73.X

-- End of template-in-p/TemplateInP.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_56c4f491
