import Mathlib
import PEqualNP.Defs.UniformTemplate

/-
  template-rules/lean/complement_at_double_width.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_c90bc2c1.
-/

/-!
# The complement inside the template model (work in progress)

D1: the run of a rule list, bit by bit, with NOT. `maskOf_testBit` is pasted from the merged file
`Outside/L_lib_25496.lean` (there credited to hbdaniels, PR 214556).
-/

namespace Direct

open PEqualNP.UniformTemplate

lemma maskOf_testBit (N : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (maskOf N p).testBit i = (decide (i < N) && p i) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · rw [if_pos hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h : N = i
      · subst h; simp [hp]
      · have : (i < N + 1) ↔ (i < N) := by omega
        simp [h, this]
    · rw [if_neg hp, ih]
      by_cases h : N = i
      · subst h; simp [hp]
      · have : (i < N + 1) ↔ (i < N) := by omega
        simp [this]

abbrev Rel := ℕ → Bool

def getB (l : List Rel) (i : ℕ) : Rel := l.getD (i - 1) (fun _ => false)

/-- One rule, bit by bit; `A` is the adjacency of the graph. -/
def evalB (n r : ℕ) (A : ℕ → ℕ → Bool) (prv cur : List Rel) : Rule → Rel
  | .E a b => fun t => decide (t < n ^ r) && A (dig n t a) (dig n t b)
  | .eq a b => fun t => decide (t < n ^ r) && (dig n t a == dig n t b)
  | .lt a b => fun t => decide (t < n ^ r) && decide (dig n t a < dig n t b)
  | .and i k => fun t => getB cur i t && getB cur k t
  | .or i k => fun t => getB cur i t || getB cur k t
  | .not i => fun t => xor (decide (t < n ^ r)) (getB cur i t)
  | .ex a i => fun t => decide (t < n ^ r) && (List.range n).any fun v => getB cur i (setDig n t a v)
  | .prev i => getB prv i

def roundB (n r : ℕ) (A : ℕ → ℕ → Bool) (rules : List Rule) (prv : List Rel) : List Rel :=
  rules.foldl (fun cur rl => cur ++ [evalB n r A prv cur rl]) []

def iterB (n r : ℕ) (A : ℕ → ℕ → Bool) (rules : List Rule) : ℕ → List Rel → List Rel
  | 0, s => s
  | k + 1, s => iterB n r A rules k (roundB n r A rules s)

lemma getRel_bits (l : List ℕ) (i : ℕ) : (getRel l i).testBit = getB (l.map Nat.testBit) i := by
  unfold getRel getB
  have h0 : (fun _ => false : ℕ → Bool) = Nat.testBit 0 := by funext t; simp
  rw [h0, List.getD_map]

lemma evalRule_bits (n r m : ℕ) (prv cur : List ℕ) (rl : Rule) :
    (evalRule n r m prv cur rl).testBit =
      evalB n r (adj m) (prv.map Nat.testBit) (cur.map Nat.testBit) rl := by
  funext t
  cases rl with
  | E a b => simp [evalRule, evalB, maskOf_testBit]
  | eq a b => simp [evalRule, evalB, maskOf_testBit]
  | lt a b => simp [evalRule, evalB, maskOf_testBit]
  | and i k => simp [evalRule, evalB, Nat.testBit_and, getRel_bits]
  | or i k => simp [evalRule, evalB, Nat.testBit_or, getRel_bits]
  | not i => simp [evalRule, evalB, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, getRel_bits]
  | ex a i => simp [evalRule, evalB, maskOf_testBit, getRel_bits]
  | prev i => simp [evalRule, evalB, getRel_bits]

lemma round_bits (n r m : ℕ) (rules : List Rule) (prv : List ℕ) :
    (PEqualNP.UniformTemplate.round n r m rules prv).map Nat.testBit =
      roundB n r (adj m) rules (prv.map Nat.testBit) := by
  unfold PEqualNP.UniformTemplate.round roundB
  suffices H : ∀ (rs : List Rule) (cur : List ℕ),
      (rs.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).map Nat.testBit =
      rs.foldl (fun cur rl => cur ++ [evalB n r (adj m) (prv.map Nat.testBit) cur rl])
        (cur.map Nat.testBit) by
    simpa using H rules []
  intro rs
  induction rs with
  | nil => intro cur; rfl
  | cons rl rest ih =>
    intro cur
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    rw [List.map_append, List.map_singleton, evalRule_bits n r m prv cur rl]

lemma iter_bits (n r m : ℕ) (rules : List Rule) (k : ℕ) (s : List ℕ) :
    (iter n r m rules k s).map Nat.testBit = iterB n r (adj m) rules k (s.map Nat.testBit) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [iter, iterB]
    rw [ih, round_bits n r m rules]

/-! ### The shape of a round -/

/-- The fold of a round from a given start. -/
def foldB (n r : ℕ) (A : ℕ → ℕ → Bool) (prv : List Rel) (rs : List Rule) (cur : List Rel) : List Rel :=
  rs.foldl (fun cur rl => cur ++ [evalB n r A prv cur rl]) cur

lemma foldB_length (n r : ℕ) (A : ℕ → ℕ → Bool) (prv : List Rel) :
    ∀ (rs : List Rule) (cur : List Rel), (foldB n r A prv rs cur).length = cur.length + rs.length := by
  intro rs
  induction rs with
  | nil => intro cur; simp [foldB]
  | cons rl rest ih =>
    intro cur
    have := ih (cur ++ [evalB n r A prv cur rl])
    simp only [foldB, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

lemma foldB_prefix (n r : ℕ) (A : ℕ → ℕ → Bool) (prv : List Rel) :
    ∀ (rs : List Rule) (cur : List Rel), (foldB n r A prv rs cur).take cur.length = cur := by
  intro rs
  induction rs with
  | nil => intro cur; simp [foldB]
  | cons rl rest ih =>
    intro cur
    have h := ih (cur ++ [evalB n r A prv cur rl])
    simp only [foldB, List.foldl_cons] at h ⊢
    have h2 := congrArg (List.take cur.length) h
    rw [List.take_take] at h2
    simp only [List.length_append, List.length_singleton] at h2
    rw [min_eq_left (by omega)] at h2
    rw [h2]; simp

lemma foldB_append (n r : ℕ) (A : ℕ → ℕ → Bool) (prv : List Rel) (rs rs' : List Rule) (cur : List Rel) :
    foldB n r A prv (rs ++ rs') cur = foldB n r A prv rs' (foldB n r A prv rs cur) := by
  simp [foldB, List.foldl_append]

/-- Entry `k` of a round is rule `k` applied to the entries before it. -/
lemma roundB_get (n r : ℕ) (A : ℕ → ℕ → Bool) (prv : List Rel) (rules : List Rule) (k : ℕ)
    (hk : k < rules.length) :
    (roundB n r A rules prv).getD k (fun _ => false) =
      evalB n r A prv ((roundB n r A rules prv).take k) (rules.getD k (.prev 0)) := by
  obtain ⟨pre, rl, post, hsplit, hlen⟩ : ∃ pre rl post, rules = pre ++ rl :: post ∧ pre.length = k := by
    refine ⟨rules.take k, rules[k], rules.drop (k + 1), ?_, by simp; omega⟩
    simp
  have hfold : roundB n r A rules prv =
      foldB n r A prv post (foldB n r A prv pre [] ++ [evalB n r A prv (foldB n r A prv pre []) rl]) := by
    unfold roundB
    rw [hsplit]
    simp [foldB, List.foldl_append]
  have hl : (foldB n r A prv pre []).length = k := by rw [foldB_length]; simp [hlen]
  have hpre := foldB_prefix n r A prv post
    (foldB n r A prv pre [] ++ [evalB n r A prv (foldB n r A prv pre []) rl])
  rw [← hfold] at hpre
  have hlen2 : (foldB n r A prv pre [] ++ [evalB n r A prv (foldB n r A prv pre []) rl]).length = k + 1 := by
    simp [hl]
  rw [hlen2] at hpre
  have htk : (roundB n r A rules prv).take k = foldB n r A prv pre [] := by
    have := congrArg (List.take k) hpre
    rw [List.take_take, min_eq_left (by omega)] at this
    rw [this, List.take_append_of_le_length (by omega), ← hl, List.take_length]
  have hget : (roundB n r A rules prv).getD k (fun _ => false) =
      evalB n r A prv (foldB n r A prv pre []) rl := by
    have h1 : ((roundB n r A rules prv).take (k + 1)).getD k (fun _ => false) =
        (roundB n r A rules prv).getD k (fun _ => false) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [← h1, hpre, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
    simp
  have hrl : rules.getD k (.prev 0) = rl := by
    rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
    simp
  rw [hget, htk, hrl]

lemma roundB_length (n r : ℕ) (A : ℕ → ℕ → Bool) (prv : List Rel) (rules : List Rule) :
    (roundB n r A rules prv).length = rules.length := by
  have := foldB_length n r A prv rules []
  simpa [foldB, roundB] using this


/-! ### The list for the complement -/

/-- `hi < lo`, digit by digit: four rules a digit. -/
def tLT (r l k : ℕ) : Rule :=
  if k % 4 = 0 then Rule.lt (r + k / 4 + 1) (k / 4 + 1)
  else if k % 4 = 1 then Rule.eq (r + k / 4 + 1) (k / 4 + 1)
  else if k % 4 = 2 then Rule.and (l + 4 * (k / 4) + 2) (if k / 4 = 0 then l + 1 else l + 4 * (k / 4))
  else Rule.or (l + 4 * (k / 4) + 1) (l + 4 * (k / 4) + 3)

/-- `hi = lo`: two rules a digit. -/
def tEQ (r l k : ℕ) : Rule :=
  if k % 2 = 0 then Rule.eq (r + k / 2 + 1) (k / 2 + 1)
  else Rule.and (l + 4 * r + 2 * (k / 2) + 1) (if k / 2 = 0 then l + 4 * r + 1 else l + 4 * r + 2 * (k / 2))

/-- The clock. -/
def tCK (r l c : ℕ) : Rule :=
  if c = 0 then Rule.prev (l + 9 * r + 9)
  else if c = 1 then Rule.not (l + 6 * r + 1)
  else if c < r + 2 then Rule.ex (c - 1) (l + 6 * r + c)
  else if c = r + 2 then Rule.not (l + 7 * r + 2)
  else if c = r + 3 then Rule.not (l + 7 * r + 3)
  else if c = r + 4 then Rule.and (l + 6 * r + 1) (l + 7 * r + 4)
  else if c = r + 5 then Rule.and (l + 7 * r + 5) (l + 6 * r)
  else if c < 2 * r + 6 then Rule.ex (c - (r + 5)) (l + 6 * r + c)
  else if c = 2 * r + 6 then Rule.not (l + 8 * r + 6)
  else if c = 2 * r + 7 then Rule.and (l + 4 * r) (l + 8 * r + 7)
  else if c < 3 * r + 8 then Rule.ex (c - (r + 7)) (l + 6 * r + c)
  else Rule.not (l + 9 * r + 8)

/-- The relation that is always full, then the phases: four rules each. -/
def tPH (r l c : ℕ) : Rule :=
  if c = 0 then Rule.eq 1 1
  else if (c - 1) % 4 = 0 then Rule.prev (l + 9 * r + 10 + 4 * ((c - 1) / 4) + 4)
  else if (c - 1) % 4 = 1 then Rule.prev (l + 9 * r + 10 + 4 * ((c - 1) / 4))
  else if (c - 1) % 4 = 2 then Rule.and (l + 9 * r + 10 + 4 * ((c - 1) / 4) + 2) (l + 7 * r + 3)
  else Rule.or (l + 9 * r + 10 + 4 * ((c - 1) / 4) + 1) (l + 9 * r + 10 + 4 * ((c - 1) / 4) + 3)

/-- The latch and the output. -/
def tLA (r l c : ℕ) : Rule :=
  if c = 0 then Rule.prev (5 * l + 9 * r + 15)
  else if c = 1 then Rule.and (5 * l + 9 * r + 10) (5 * l + 9 * r + 11)
  else if c = 2 then Rule.not (5 * l + 9 * r + 10)
  else if c = 3 then Rule.and (5 * l + 9 * r + 13) l
  else if c = 4 then Rule.or (5 * l + 9 * r + 12) (5 * l + 9 * r + 14)
  else if c = 5 then Rule.not (5 * l + 9 * r + 15)
  else Rule.ex (c - 5) (5 * l + 9 * r + 10 + c)

/-- Rule number `l + k + 1` of the list (`l` rules of the given list come first). -/
def tail (r l k : ℕ) : Rule :=
  if k < 4 * r then tLT r l k
  else if k < 6 * r then tEQ r l (k - 4 * r)
  else if k < 9 * r + 9 then tCK r l (k - 6 * r)
  else if k < 9 * r + 10 + 4 * l then tPH r l (k - (9 * r + 9))
  else tLA r l (k - (9 * r + 10 + 4 * l))

/-- **The list for the complement**: `T`, then `4 |T| + 11 r + 16` rules; width `2 r`. -/
def compl (r : ℕ) (T : List Rule) : List Rule :=
  T ++ (List.range (4 * T.length + 11 * r + 16)).map (tail r T.length)


/-! ### The recurrence -/

lemma iterB_succ (n r : ℕ) (A : ℕ → ℕ → Bool) (T : List Rule) : ∀ (k : ℕ) (s : List Rel),
    iterB n r A T (k + 1) s = roundB n r A T (iterB n r A T k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    show iterB n r A T (k + 1) (roundB n r A T s) = _
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/complement_at_double_width.lean · wm__gh_jkivilin_c90bc2c1_1
    rw [ih]; rfl

/-- The state after `t` rounds, from the empty start. -/
def st (n R : ℕ) (A : ℕ → ℕ → Bool) (Tl : List Rule) (t : ℕ) : List Rel :=
  iterB n R A Tl t (Tl.map fun _ => (fun _ => false))

/-- Relation number `p` after `t` rounds. -/
def X (n R : ℕ) (A : ℕ → ℕ → Bool) (Tl : List Rule) (t p : ℕ) : Rel := getB (st n R A Tl t) p

private theorem wm__gh_jkivilin_c90bc2c1_1 : True := trivial

lemma X_zero (n R : ℕ) (A : ℕ → ℕ → Bool) (Tl : List Rule) (p : ℕ) :
    X n R A Tl 0 p = fun _ => false := by
  unfold X st iterB getB
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Tl[p - 1]? <;> rfl

lemma getB_take (l : List Rel) (k j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ k) : getB (l.take k) j = getB l j := by
  unfold getB
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega)]

/-- The rule reads, of this round, only relations with numbers in `1 .. i`. -/
def RefOK (i : ℕ) : Rule → Prop
  | .and a b => (1 ≤ a ∧ a ≤ i) ∧ (1 ≤ b ∧ b ≤ i)
  | .or a b => (1 ≤ a ∧ a ≤ i) ∧ (1 ≤ b ∧ b ≤ i)
  | .not a => 1 ≤ a ∧ a ≤ i
  | .ex _ a => 1 ≤ a ∧ a ≤ i
  | _ => True

lemma evalB_take (n r : ℕ) (A : ℕ → ℕ → Bool) (prv cur : List Rel) (k : ℕ) (rl : Rule)
    (h : RefOK k rl) : evalB n r A prv (cur.take k) rl = evalB n r A prv cur rl := by
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and a b =>
    funext t
    simp only [evalB]
    rw [getB_take cur k a h.1.1 h.1.2, getB_take cur k b h.2.1 h.2.2]
  | or a b =>
    funext t
    simp only [evalB]
    rw [getB_take cur k a h.1.1 h.1.2, getB_take cur k b h.2.1 h.2.2]
  | not a =>
    funext t
    simp only [evalB]
    rw [getB_take cur k a h.1 h.2]
  | ex v a =>
    funext t
    simp only [evalB]
    rw [getB_take cur k a h.1 h.2]
  | prev a => rfl

/-- **The recurrence.** Relation `p` after round `t + 1` is rule `p` applied to the state after round `t`
and the state after round `t + 1`. -/
theorem rec_eq (n R : ℕ) (A : ℕ → ℕ → Bool) (Tl : List Rule) (t p : ℕ) (hp1 : 1 ≤ p)
    (hp : p ≤ Tl.length) (hok : RefOK (p - 1) (Tl.getD (p - 1) (.prev 0))) :
    X n R A Tl (t + 1) p =
      evalB n R A (st n R A Tl t) (st n R A Tl (t + 1)) (Tl.getD (p - 1) (.prev 0)) := by
  have hs : st n R A Tl (t + 1) = roundB n R A Tl (st n R A Tl t) := iterB_succ n R A Tl t _
  unfold X getB
  rw [hs, roundB_get n R A _ Tl (p - 1) (by omega)]
  exact evalB_take n R A _ _ (p - 1) _ hok

lemma compl_length (r : ℕ) (T : List Rule) : (compl r T).length = 5 * T.length + 11 * r + 16 := by
  simp [compl]; omega

lemma compl_old (r : ℕ) (T : List Rule) (p : ℕ) (h1 : 1 ≤ p) (h : p ≤ T.length) :
    (compl r T).getD (p - 1) (.prev 0) = T.getD (p - 1) (.prev 0) := by
  unfold compl
  rw [List.getD_append _ _ _ _ (by omega)]

lemma compl_new (r : ℕ) (T : List Rule) (k : ℕ) (hk : k < 4 * T.length + 11 * r + 16) :
    (compl r T).getD (T.length + k) (.prev 0) = tail r T.length k := by
  unfold compl
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_range hk]
  rfl


/-! ### Digits -/

/-- Replacing digit `e + 1`. -/
lemma sd (n u e v : ℕ) (hn : 1 ≤ n) :
    setDig n u (e + 1) v = (u / n ^ (e + 1)) * n ^ (e + 1) + v * n ^ e + u % n ^ e := by
  unfold setDig dig
  rw [Nat.add_sub_cancel]
  obtain ⟨P, hP⟩ : ∃ P, P = n ^ e := ⟨_, rfl⟩
  have hPpos : 0 < P := by rw [hP]; exact Nat.pow_pos hn
  rw [pow_succ, ← hP]
  obtain ⟨q, hq⟩ : ∃ q, q = u / (P * n) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = u / P % n := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = u % P := ⟨_, rfl⟩
  have h1 : u = (u / P) * P + ρ := by rw [hρ]; exact (Nat.div_add_mod' u P).symm
  have h2 : u / P = q * n + d := by
    rw [hq, hd, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod' (u / P) n).symm
  rw [← hq, ← hd, ← hρ]
  have h3 : u = q * (P * n) + d * P + ρ := by
    calc u = (u / P) * P + ρ := h1
      _ = (q * n + d) * P + ρ := by rw [h2]
      _ = q * (P * n) + d * P + ρ := by ring
  omega

lemma sd_lt (n u e v R : ℕ) (hn : 1 ≤ n) (hu : u < n ^ R) (he : e + 1 ≤ R) (hv : v < n) :
    setDig n u (e + 1) v < n ^ R := by
  rw [sd n u e v hn]
  obtain ⟨c, hc⟩ : ∃ c, R = (e + 1) + c := ⟨R - (e + 1), by omega⟩
  have hq : u / n ^ (e + 1) < n ^ c := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hn)]
    calc u < n ^ R := hu
      _ = n ^ c * n ^ (e + 1) := by rw [hc, pow_add]; ring
  have hρ : u % n ^ e < n ^ e := Nat.mod_lt _ (Nat.pow_pos hn)
  have h1 : v * n ^ e + u % n ^ e < n ^ (e + 1) := by
    have : (v + 1) * n ^ e ≤ n * n ^ e := Nat.mul_le_mul_right _ hv
    rw [pow_succ]; nlinarith
  calc u / n ^ (e + 1) * n ^ (e + 1) + v * n ^ e + u % n ^ e
      < (u / n ^ (e + 1) + 1) * n ^ (e + 1) := by nlinarith
    _ ≤ n ^ c * n ^ (e + 1) := Nat.mul_le_mul_right _ hq
    _ = n ^ R := by rw [hc, pow_add]; ring

/-- The tuple `t` with its digits `s + 1 .. s + k` replaced by those of `w`. -/
def repl (n s k t w : ℕ) : ℕ := ((t / n ^ s / n ^ k) * n ^ k + w) * n ^ s + t % n ^ s

lemma repl_zero (n s t : ℕ) : repl n s 0 t 0 = t := by
  unfold repl
  simp only [pow_zero, Nat.div_one, Nat.mul_one, Nat.add_zero]
  exact Nat.div_add_mod' t (n ^ s)

lemma repl_step (n s k t v w : ℕ) (hn : 1 ≤ n) (hv : v < n) (hw : w < n ^ k) :
    repl n s k (setDig n t (s + k + 1) v) w = repl n s (k + 1) t (v * n ^ k + w) := by
  rw [sd n t (s + k) v hn]
  unfold repl
  obtain ⟨S, hS⟩ : ∃ S, S = n ^ s := ⟨_, rfl⟩
  obtain ⟨Kk, hK⟩ : ∃ Kk, Kk = n ^ k := ⟨_, rfl⟩
  have hSpos : 0 < S := by rw [hS]; exact Nat.pow_pos hn
  have hKpos : 0 < Kk := by rw [hK]; exact Nat.pow_pos hn
  have e1 : n ^ (s + k) = S * Kk := by rw [hS, hK, pow_add]
  have e2 : n ^ (s + k + 1) = S * Kk * n := by rw [pow_succ, e1]
  have e3 : n ^ (k + 1) = Kk * n := by rw [pow_succ, hK]
  rw [e1, e2, e3, ← hS, ← hK]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = t / (S * Kk * n) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = t % (S * Kk) := ⟨_, rfl⟩
  have hρlt : ρ < S * Kk := by rw [hρ]; exact Nat.mod_lt _ (Nat.mul_pos hSpos hKpos)
  rw [← hQ, ← hρ]
  have hmod : (Q * (S * Kk * n) + v * (S * Kk) + ρ) % S = t % S := by
    have h1 : Q * (S * Kk * n) + v * (S * Kk) + ρ = ρ + S * (Q * (Kk * n) + v * Kk) := by ring
    rw [h1, Nat.add_mul_mod_self_left, hρ, Nat.mod_mul_right_mod]
  have hdiv : (Q * (S * Kk * n) + v * (S * Kk) + ρ) / S / Kk = Q * n + v := by
    rw [Nat.div_div_eq_div_mul]
    have h1 : Q * (S * Kk * n) + v * (S * Kk) + ρ = ρ + (S * Kk) * (Q * n + v) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (Nat.mul_pos hSpos hKpos), Nat.div_eq_of_lt hρlt, Nat.zero_add]
  have hdiv2 : t / S / (Kk * n) = Q := by
    rw [hQ, Nat.div_div_eq_div_mul, Nat.mul_assoc]
  rw [hmod, hdiv, hdiv2]
  ring

lemma repl_lt (n s k t w R : ℕ) (hn : 1 ≤ n) (ht : t < n ^ R) (hsk : s + k ≤ R) (hw : w < n ^ k) :
    repl n s k t w < n ^ R := by
  unfold repl
  obtain ⟨c, hc⟩ : ∃ c, R = s + k + c := ⟨R - (s + k), by omega⟩
  have hS : 0 < n ^ s := Nat.pow_pos hn
  have hK : 0 < n ^ k := Nat.pow_pos hn
  have hq : t / n ^ s / n ^ k < n ^ c := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hS hK)]
    calc t < n ^ R := ht
      _ = n ^ c * (n ^ s * n ^ k) := by rw [hc, pow_add, pow_add]; ring
  have hm : t % n ^ s < n ^ s := Nat.mod_lt _ hS
  have h1 : (t / n ^ s / n ^ k) * n ^ k + w < n ^ c * n ^ k := by
    have : (t / n ^ s / n ^ k + 1) * n ^ k ≤ n ^ c * n ^ k := Nat.mul_le_mul_right _ hq
    nlinarith
  calc ((t / n ^ s / n ^ k) * n ^ k + w) * n ^ s + t % n ^ s
      < ((t / n ^ s / n ^ k) * n ^ k + w + 1) * n ^ s := by nlinarith
    _ ≤ (n ^ c * n ^ k) * n ^ s := Nat.mul_le_mul_right _ h1
    _ = n ^ R := by rw [hc, pow_add, pow_add]; ring


/-! ### Bounded relations, and the answer in bits -/

/-- Only tuples below `N` are in the relation. -/
def Bd (N : ℕ) (f : Rel) : Prop := ∀ t, f t = true → t < N

lemma Bd_getB {N : ℕ} {l : List Rel} (h : ∀ f ∈ l, Bd N f) (i : ℕ) : Bd N (getB l i) := by
  unfold getB
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i - 1]? with
  | none => intro t ht; simp at ht
  | some f => exact h f (List.mem_of_getElem? hi)

lemma Bd_evalB (n r : ℕ) (A : ℕ → ℕ → Bool) (prv cur : List Rel) (hp : ∀ f ∈ prv, Bd (n ^ r) f)
    (hc : ∀ f ∈ cur, Bd (n ^ r) f) (rl : Rule) : Bd (n ^ r) (evalB n r A prv cur rl) := by
  intro t ht
  cases rl with
  | E a b => simp only [evalB, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1
  | eq a b => simp only [evalB, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1
  | lt a b => simp only [evalB, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1
  | and i k =>
    simp only [evalB, Bool.and_eq_true] at ht
    exact Bd_getB hc i t ht.1
  | or i k =>
    simp only [evalB, Bool.or_eq_true] at ht
    rcases ht with h | h
    · exact Bd_getB hc i t h
    · exact Bd_getB hc k t h
  | not i =>
    simp only [evalB] at ht
    by_contra hlt
    have h1 : decide (t < n ^ r) = false := by simp [hlt]
    rw [h1, Bool.false_xor] at ht
    exact hlt (Bd_getB hc i t ht)
  | ex a i => simp only [evalB, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1
  | prev i => exact Bd_getB hp i t ht

lemma Bd_fold (n r : ℕ) (A : ℕ → ℕ → Bool) (prv : List Rel) (hp : ∀ f ∈ prv, Bd (n ^ r) f) :
    ∀ (rs : List Rule) (cur : List Rel), (∀ f ∈ cur, Bd (n ^ r) f) →
      ∀ f ∈ foldB n r A prv rs cur, Bd (n ^ r) f := by
  intro rs
  induction rs with
  | nil => intro cur hc; simpa [foldB] using hc
  | cons rl rest ih =>
    intro cur hc
    have := ih (cur ++ [evalB n r A prv cur rl]) (by
      intro f hf
      rcases List.mem_append.1 hf with h | h
      · exact hc f h
      · rw [List.mem_singleton.1 h]; exact Bd_evalB n r A prv cur hp hc rl)
    simpa [foldB] using this

lemma Bd_st (n R : ℕ) (A : ℕ → ℕ → Bool) (Tl : List Rule) : ∀ t, ∀ f ∈ st n R A Tl t, Bd (n ^ R) f := by
  intro t
  induction t with
  | zero =>
    intro f hf
    simp only [st, iterB, List.mem_map] at hf
    obtain ⟨_, _, rfl⟩ := hf
    intro u hu; simp at hu
  | succ t ih =>
    have hs : st n R A Tl (t + 1) = roundB n R A Tl (st n R A Tl t) := iterB_succ n R A Tl t _
    rw [hs]
    exact Bd_fold n R A _ ih Tl [] (by simp)

lemma X_bd (n R : ℕ) (A : ℕ → ℕ → Bool) (Tl : List Rule) (t p u : ℕ) (h : X n R A Tl t p u = true) :
    u < n ^ R :=
  Bd_getB (Bd_st n R A Tl t) p u h

lemma eq_full (w N : ℕ) (hb : ∀ t, w.testBit t = true → t < N) :
    (w == 2 ^ N - 1) = true ↔ ∀ t, t < N → w.testBit t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    rw [h, Nat.testBit_two_pow_sub_one]; simpa using ht
  · intro h
    apply Nat.eq_of_testBit_eq
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/complement_at_double_width.lean · wm__gh_jkivilin_c90bc2c1_2
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < N
    · rw [h i hi]; simp [hi]
    · have : w.testBit i = false := by
        by_contra hne
        exact hi (hb i (by simpa using hne))
      rw [this]; simp [hi]

/-- The answer of a list: its last relation holds of every tuple after the last round. -/
theorem answer_bits (n r m : ℕ) (T : List Rule) :
    answer n r m T = true ↔
      ∀ u, u < n ^ r → X n r (adj m) T (T.length * n ^ r) T.length u = true := by
  have hst : (iter n r m T (T.length * n ^ r) (T.map fun _ => 0)).map Nat.testBit =
      st n r (adj m) T (T.length * n ^ r) := by
    rw [iter_bits]
    unfold st
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro a _
    funext t; simp
  have hbits : (getRel (iter n r m T (T.length * n ^ r) (T.map fun _ => 0)) T.length).testBit =
      X n r (adj m) T (T.length * n ^ r) T.length := by
    rw [getRel_bits, hst]; rfl
  unfold answer
  simp only
  rw [eq_full _ _ (fun t ht => by rw [hbits] at ht; exact X_bd n r (adj m) T _ _ t ht), hbits]

/-! ### A chain of EXISTS rules -/

theorem chain (n R : ℕ) (A : ℕ → ℕ → Bool) (Tl : List Rule) (hn : 1 ≤ n) (t pos0 s cnt : ℕ)
    (hs : s + cnt ≤ R) (hpos : 1 ≤ pos0) (hlen : pos0 + cnt ≤ Tl.length)
    (hrules : ∀ k, k < cnt → Tl.getD (pos0 + k) (.prev 0) = Rule.ex (s + k + 1) (pos0 + k)) :
    ∀ k, k ≤ cnt → ∀ u, u < n ^ R →
      (X n R A Tl (t + 1) (pos0 + k) u = true ↔
        ∃ w, w < n ^ k ∧ X n R A Tl (t + 1) pos0 (repl n s k u w) = true) := by
  intro k
  induction k with
  | zero =>
    intro _ u _
    constructor
    · intro h; exact ⟨0, by simp, by rw [repl_zero]; exact h⟩
    · rintro ⟨w, hw, h⟩
      have : w = 0 := by simpa using hw
      rw [this, repl_zero] at h; exact h
  | succ k ih =>
    intro hk u hu
    have hrule := hrules k (by omega)
    have hrec := rec_eq n R A Tl t (pos0 + (k + 1)) (by omega) (by omega) (by
      rw [show pos0 + (k + 1) - 1 = pos0 + k by omega, hrule]
      exact ⟨by omega, by omega⟩)
    rw [show pos0 + (k + 1) - 1 = pos0 + k by omega, hrule] at hrec
    rw [hrec]
    simp only [evalB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨-, v, hv, h⟩
      have hlt := sd_lt n u (s + k) v R hn hu (by omega) hv
      obtain ⟨w, hw, hx⟩ := (ih (by omega) _ hlt).1 h
      refine ⟨v * n ^ k + w, ?_, ?_⟩
      · have : (v + 1) * n ^ k ≤ n * n ^ k := Nat.mul_le_mul_right _ hv
        rw [pow_succ]; nlinarith
      · rw [← repl_step n s k u v w hn hv hw]; exact hx
    · rintro ⟨w, hw, hx⟩
      have hK : 0 < n ^ k := Nat.pow_pos hn
      have hv : w / n ^ k < n := by
        rw [Nat.div_lt_iff_lt_mul hK]
        rw [pow_succ] at hw; rw [Nat.mul_comm]; exact hw
      have hw' : w % n ^ k < n ^ k := Nat.mod_lt _ hK
      have hdec : w = (w / n ^ k) * n ^ k + w % n ^ k := (Nat.div_add_mod' w (n ^ k)).symm
      refine ⟨hu, w / n ^ k, hv, ?_⟩
      have hlt := sd_lt n u (s + k) (w / n ^ k) R hn hu (by omega) hv
      refine (ih (by omega) _ hlt).2 ⟨w % n ^ k, hw', ?_⟩
      rw [repl_step n s k u _ _ hn hv hw', ← hdec]; exact hx


/-! ### Well-formedness, rule by rule -/

/-- The check `wfAux` makes on one rule, with `j` rules before it. -/
def chk (r d : ℕ) (ordered : Bool) (j : ℕ) : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .eq a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .lt a b => ordered && decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .and i k => decide (1 ≤ i ∧ i ≤ j) && decide (1 ≤ k ∧ k ≤ j)
  | .or i k => decide (1 ≤ i ∧ i ≤ j) && decide (1 ≤ k ∧ k ≤ j)
  | .not i => decide (1 ≤ i ∧ i ≤ j)
  | .ex a i => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ i ∧ i ≤ j)
  | .prev i => decide (1 ≤ i ∧ i ≤ d)

private theorem wm__gh_jkivilin_c90bc2c1_2 : True := trivial

lemma wfAux_cons (r d : ℕ) (o : Bool) (j : ℕ) (rl : Rule) (rest : List Rule) :
    wfAux r d o j (rl :: rest) = (chk r d o j rl && wfAux r d o (j + 1) rest) := by
  cases rl <;> rfl

lemma wfAux_iff (r d : ℕ) (o : Bool) : ∀ (rules : List Rule) (j : ℕ),
    wfAux r d o j rules = true ↔
      ∀ k, k < rules.length → chk r d o (j + k) (rules.getD k (.prev 0)) = true := by
  intro rules
  induction rules with
  | nil => intro j; simp [wfAux]
  | cons rl rest ih =>
    intro j
    rw [wfAux_cons, Bool.and_eq_true, ih (j + 1)]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      cases k with
      | zero => simpa using h1
      | succ k =>
        have := h2 k (by simpa using hk)
        rw [show j + (k + 1) = j + 1 + k by omega]
        simpa using this
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun k hk => ?_⟩
      have := h (k + 1) (by simpa using hk)
      rw [show j + (k + 1) = j + 1 + k by omega] at this
      simpa using this

lemma wf_chk (r : ℕ) (T : List Rule) (h : WellFormed r true T = true) (i : ℕ) (h1 : 1 ≤ i)
    (h2 : i ≤ T.length) : chk r T.length true (i - 1) (T.getD (i - 1) (.prev 0)) = true := by
  unfold WellFormed at h
  rw [Bool.and_eq_true] at h
  have := (wfAux_iff r T.length true T 0).1 h.2 (i - 1) (by omega)
  simpa using this

lemma chk_refok (r d : ℕ) (o : Bool) (j : ℕ) (rl : Rule) (h : chk r d o j rl = true) : RefOK j rl := by
  cases rl <;> simp_all [chk, RefOK]

/-! ### The low digits -/

lemma dig_lo (n r u a : ℕ) (hn : 1 ≤ n) (ha1 : 1 ≤ a) (ha : a ≤ r) : dig n u a = dig n (u % n ^ r) a := by
  unfold dig
  obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨c, hc⟩ : ∃ c, r = e + (c + 1) := ⟨r - e - 1, by omega⟩
  rw [hc, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self n (by omega))]

lemma sd_mod (n r u e v : ℕ) (hn : 1 ≤ n) (he : e + 1 ≤ r) (hv : v < n) :
    (setDig n u (e + 1) v) % n ^ r = setDig n (u % n ^ r) (e + 1) v := by
  rw [sd n u e v hn, sd n (u % n ^ r) e v hn]
  obtain ⟨c, hc⟩ : ∃ c, r = (e + 1) + c := ⟨r - (e + 1), by omega⟩
  have hE : 0 < n ^ (e + 1) := Nat.pow_pos hn
  have hC : 0 < n ^ c := Nat.pow_pos hn
  have h1 : u % n ^ r / n ^ (e + 1) = u / n ^ (e + 1) % n ^ c := by
    rw [hc, pow_add, Nat.mod_mul_right_div_self]
  have h2 : u % n ^ r % n ^ e = u % n ^ e := by
    apply Nat.mod_mod_of_dvd
    exact pow_dvd_pow n (by omega)
  rw [h1, h2]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = u / n ^ (e + 1) := ⟨_, rfl⟩
  rw [← hQ]
  have hρ : u % n ^ e < n ^ e := Nat.mod_lt _ (Nat.pow_pos hn)
  have hsmall : v * n ^ e + u % n ^ e < n ^ (e + 1) := by
    have : (v + 1) * n ^ e ≤ n * n ^ e := Nat.mul_le_mul_right _ hv
    rw [pow_succ]; nlinarith
  have hlt : Q % n ^ c * n ^ (e + 1) + v * n ^ e + u % n ^ e < n ^ r := by
    have h3 : Q % n ^ c < n ^ c := Nat.mod_lt _ hC
    have h4 : (Q % n ^ c + 1) * n ^ (e + 1) ≤ n ^ c * n ^ (e + 1) := Nat.mul_le_mul_right _ h3
    have h5 : (Q % n ^ c + 1) * n ^ (e + 1) = Q % n ^ c * n ^ (e + 1) + n ^ (e + 1) := by ring
    have e2 : n ^ r = n ^ c * n ^ (e + 1) := by rw [hc, pow_add]; ring
    rw [e2]
    omega
  have hdec : Q * n ^ (e + 1) + v * n ^ e + u % n ^ e =
      (Q % n ^ c * n ^ (e + 1) + v * n ^ e + u % n ^ e) + n ^ r * (Q / n ^ c) := by
    have hq := Nat.div_add_mod' Q (n ^ c)
    have e2 : n ^ r = n ^ c * n ^ (e + 1) := by rw [hc, pow_add]; ring
    rw [e2]
    conv_lhs => rw [← hq]
    ring
  rw [hdec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ### The given list inside the longer one: cylinders -/

theorem cyl (n r : ℕ) (hn : 1 ≤ n) (A : ℕ → ℕ → Bool) (T : List Rule)
    (hwf : WellFormed r true T = true) : ∀ t i, 1 ≤ i → i ≤ T.length → ∀ u,
      X n (2 * r) A (compl r T) t i u = (decide (u < n ^ (2 * r)) && X n r A T t i (u % n ^ r)) := by
  have hN : 0 < n ^ r := Nat.pow_pos hn
  intro t
  induction t with
  | zero => intro i _ _ u; rw [X_zero, X_zero]; simp
  | succ t iht =>
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ihi =>
      intro hi1 hi u
      have hchk := wf_chk r T hwf i hi1 hi
      have hrefok := chk_refok _ _ _ _ _ hchk
      have hrecC := rec_eq n (2 * r) A (compl r T) t i hi1 (by rw [compl_length]; omega)
        (by rw [compl_old r T i hi1 hi]; exact hrefok)
      rw [compl_old r T i hi1 hi] at hrecC
      have hrecT := rec_eq n r A T t i hi1 hi hrefok
      rw [hrecC, hrecT]
      have hlo : u % n ^ r < n ^ r := Nat.mod_lt _ hN
      cases hrl : T.getD (i - 1) (.prev 0) with
      | E a b =>
        rw [hrl] at hchk
        simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hchk
        simp only [evalB]
        rw [dig_lo n r u a hn hchk.1.1 hchk.1.2, dig_lo n r u b hn hchk.2.1 hchk.2.2]
        simp [hlo]
      | eq a b =>
        rw [hrl] at hchk
        simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hchk
        simp only [evalB]
        rw [dig_lo n r u a hn hchk.1.1 hchk.1.2, dig_lo n r u b hn hchk.2.1 hchk.2.2]
        simp [hlo]
      | lt a b =>
        rw [hrl] at hchk
        simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and] at hchk
        simp only [evalB]
        rw [dig_lo n r u a hn hchk.1.1 hchk.1.2, dig_lo n r u b hn hchk.2.1 hchk.2.2]
        simp [hlo]
      | and a b =>
        rw [hrl] at hchk
        simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hchk
        have h1 := ihi a (by omega) hchk.1.1 (by omega) u
        have h2 := ihi b (by omega) hchk.2.1 (by omega) u
        unfold X at h1 h2
        simp only [evalB]
        rw [h1, h2]
        cases decide (u < n ^ (2 * r)) <;> simp
      | or a b =>
        rw [hrl] at hchk
        simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hchk
        have h1 := ihi a (by omega) hchk.1.1 (by omega) u
        have h2 := ihi b (by omega) hchk.2.1 (by omega) u
        unfold X at h1 h2
        simp only [evalB]
        rw [h1, h2]
        cases decide (u < n ^ (2 * r)) <;> simp
      | not a =>
        rw [hrl] at hchk
        simp only [chk, decide_eq_true_eq] at hchk
        have h1 := ihi a (by omega) hchk.1 (by omega) u
        unfold X at h1
        simp only [evalB]
        rw [h1]
        cases decide (u < n ^ (2 * r)) <;> simp [hlo]
      | ex v a =>
        rw [hrl] at hchk
        simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hchk
        simp only [evalB]
        by_cases hbd : u < n ^ (2 * r)
        · obtain ⟨e, rfl⟩ : ∃ e, v = e + 1 := ⟨v - 1, by omega⟩
          have hany : ((List.range n).any fun w => getB (st n (2 * r) A (compl r T) (t + 1)) a
                (setDig n u (e + 1) w)) =
              ((List.range n).any fun w => getB (st n r A T (t + 1)) a
                (setDig n (u % n ^ r) (e + 1) w)) := by
            rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
            constructor
            · rintro ⟨w, hw, h⟩
              have hw' := List.mem_range.1 hw
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/complement_at_double_width.lean · wm__gh_jkivilin_c90bc2c1_3
              have h1 := ihi a (by omega) hchk.2.1 (by omega) (setDig n u (e + 1) w)
              unfold X at h1
              rw [h1, Bool.and_eq_true, sd_mod n r u e w hn (by omega) hw'] at h
              exact ⟨w, hw, h.2⟩
            · rintro ⟨w, hw, h⟩
              have hw' := List.mem_range.1 hw
              have h1 := ihi a (by omega) hchk.2.1 (by omega) (setDig n u (e + 1) w)
              unfold X at h1
              refine ⟨w, hw, ?_⟩
              rw [h1, Bool.and_eq_true, sd_mod n r u e w hn (by omega) hw']
              exact ⟨by simpa using sd_lt n u e w (2 * r) hn hbd (by omega) hw', h⟩
          rw [hany]
          simp [hbd, hlo]
        · simp [hbd]
      | prev a =>
        rw [hrl] at hchk
        simp only [chk, decide_eq_true_eq] at hchk
        simp only [evalB]
        exact iht a hchk.1 hchk.2 u


/-! ### The rules of the tail, one by one -/

lemma tail_blk1 (r l k : ℕ) (h : k < 4 * r) : tail r l k = tLT r l k := by
  simp only [tail]; rw [if_pos h]

private theorem wm__gh_jkivilin_c90bc2c1_3 : True := trivial

lemma tail_blk2 (r l k : ℕ) (h : k < 2 * r) : tail r l (4 * r + k) = tEQ r l k := by
  simp only [tail]
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

lemma tail_blk3 (r l c : ℕ) (h : c < 3 * r + 9) : tail r l (6 * r + c) = tCK r l c := by
  simp only [tail]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

lemma tail_blk4 (r l c : ℕ) (h : c < 1 + 4 * l) : tail r l (9 * r + 9 + c) = tPH r l c := by
  simp only [tail]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

lemma tail_blk5 (r l c : ℕ) : tail r l (9 * r + 10 + 4 * l + c) = tLA r l c := by
  simp only [tail]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

section tailfacts
variable (r l : ℕ)

lemma tail_lt (d : ℕ) (hd : d < r) : tail r l (4 * d) = Rule.lt (r + d + 1) (d + 1) := by
  rw [tail_blk1 r l _ (by omega)]
  simp only [tLT]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_lteq (d : ℕ) (hd : d < r) : tail r l (4 * d + 1) = Rule.eq (r + d + 1) (d + 1) := by
  rw [tail_blk1 r l _ (by omega)]
  simp only [tLT]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_ltand0 (hr : 0 < r) : tail r l 2 = Rule.and (l + 2) (l + 1) := by
  rw [tail_blk1 r l _ (by omega)]
  simp only [tLT]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_ltand (d : ℕ) (hd : d + 1 < r) :
    tail r l (4 * (d + 1) + 2) = Rule.and (l + 4 * (d + 1) + 2) (l + 4 * (d + 1)) := by
  rw [tail_blk1 r l _ (by omega)]
  simp only [tLT]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_ltor (d : ℕ) (hd : d < r) :
    tail r l (4 * d + 3) = Rule.or (l + 4 * d + 1) (l + 4 * d + 3) := by
  rw [tail_blk1 r l _ (by omega)]
  simp only [tLT]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_eq (d : ℕ) (hd : d < r) : tail r l (4 * r + 2 * d) = Rule.eq (r + d + 1) (d + 1) := by
  rw [show 4 * r + 2 * d = 4 * r + (2 * d) from by omega, tail_blk2 r l (2 * d) (by omega)]
  simp only [tEQ]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_eqand0 (hr : 0 < r) : tail r l (4 * r + 1) = Rule.and (l + 4 * r + 1) (l + 4 * r + 1) := by
  rw [show 4 * r + 1 = 4 * r + (1) from by omega, tail_blk2 r l (1) (by omega)]
  simp only [tEQ]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_eqand (d : ℕ) (hd : d + 1 < r) :
    tail r l (4 * r + 2 * (d + 1) + 1) =
      Rule.and (l + 4 * r + 2 * (d + 1) + 1) (l + 4 * r + 2 * (d + 1)) := by
  rw [show 4 * r + 2 * (d + 1) + 1 = 4 * r + (2 * (d + 1) + 1) from by omega, tail_blk2 r l (2 * (d + 1) + 1) (by omega)]
  simp only [tEQ]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))

lemma tail_c0 : tail r l (6 * r) = Rule.prev (l + 9 * r + 9) := by
  rw [show 6 * r = 6 * r + (0) from by omega, tail_blk3 r l (0) (by omega)]
  simp only [tCK]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_c1 : tail r l (6 * r + 1) = Rule.not (l + 6 * r + 1) := by
  rw [show 6 * r + 1 = 6 * r + (1) from by omega, tail_blk3 r l (1) (by omega)]
  simp only [tCK]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_cx1 (a : ℕ) (ha : a < r) : tail r l (6 * r + 2 + a) = Rule.ex (a + 1) (l + 6 * r + 2 + a) := by
  rw [show 6 * r + 2 + a = 6 * r + (2 + a) from by omega, tail_blk3 r l (2 + a) (by omega)]
  simp only [tCK]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  try (first | rfl | (congr 1 <;> omega))
lemma tail_c3 : tail r l (7 * r + 2) = Rule.not (l + 7 * r + 2) := by
  rw [show 7 * r + 2 = 6 * r + (r + 2) from by omega, tail_blk3 r l (r + 2) (by omega)]
  simp only [tCK]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_c4 : tail r l (7 * r + 3) = Rule.not (l + 7 * r + 3) := by
  rw [show 7 * r + 3 = 6 * r + (r + 3) from by omega, tail_blk3 r l (r + 3) (by omega)]
  simp only [tCK]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_c5 : tail r l (7 * r + 4) = Rule.and (l + 6 * r + 1) (l + 7 * r + 4) := by
  rw [show 7 * r + 4 = 6 * r + (r + 4) from by omega, tail_blk3 r l (r + 4) (by omega)]
  simp only [tCK]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_c6 : tail r l (7 * r + 5) = Rule.and (l + 7 * r + 5) (l + 6 * r) := by
  rw [show 7 * r + 5 = 6 * r + (r + 5) from by omega, tail_blk3 r l (r + 5) (by omega)]
  simp only [tCK]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_cx2 (a : ℕ) (ha : a < r) : tail r l (7 * r + 6 + a) = Rule.ex (a + 1) (l + 7 * r + 6 + a) := by
  rw [show 7 * r + 6 + a = 6 * r + (r + 6 + a) from by omega, tail_blk3 r l (r + 6 + a) (by omega)]
  simp only [tCK]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  try (first | rfl | (congr 1 <;> omega))
lemma tail_c7 : tail r l (8 * r + 6) = Rule.not (l + 8 * r + 6) := by
  rw [show 8 * r + 6 = 6 * r + (2 * r + 6) from by omega, tail_blk3 r l (2 * r + 6) (by omega)]
  simp only [tCK]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_c8 : tail r l (8 * r + 7) = Rule.and (l + 4 * r) (l + 8 * r + 7) := by
  rw [show 8 * r + 7 = 6 * r + (2 * r + 7) from by omega, tail_blk3 r l (2 * r + 7) (by omega)]
  simp only [tCK]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_cx3 (a : ℕ) (ha : a < r) :
    tail r l (8 * r + 8 + a) = Rule.ex (r + a + 1) (l + 8 * r + 8 + a) := by
  rw [show 8 * r + 8 + a = 6 * r + (2 * r + 8 + a) from by omega, tail_blk3 r l (2 * r + 8 + a) (by omega)]
  simp only [tCK]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  try (first | rfl | (congr 1 <;> omega))
lemma tail_c9 : tail r l (9 * r + 8) = Rule.not (l + 9 * r + 8) := by
  rw [show 9 * r + 8 = 6 * r + (3 * r + 8) from by omega, tail_blk3 r l (3 * r + 8) (by omega)]
  simp only [tCK]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  try (first | rfl | (congr 1 <;> omega))

lemma tail_true : tail r l (9 * r + 9) = Rule.eq 1 1 := by
  rw [show 9 * r + 9 = 9 * r + 9 + (0) from by omega, tail_blk4 r l (0) (by omega)]
  simp only [tPH]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_p1 (j : ℕ) (hj : j < l) :
    tail r l (9 * r + 10 + 4 * j) = Rule.prev (l + 9 * r + 10 + 4 * j + 4) := by
  rw [show 9 * r + 10 + 4 * j = 9 * r + 9 + (1 + 4 * j) from by omega, tail_blk4 r l (1 + 4 * j) (by omega)]
  simp only [tPH]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_p2 (j : ℕ) (hj : j < l) :
    tail r l (9 * r + 10 + 4 * j + 1) = Rule.prev (l + 9 * r + 10 + 4 * j) := by
  rw [show 9 * r + 10 + 4 * j + 1 = 9 * r + 9 + (1 + 4 * j + 1) from by omega, tail_blk4 r l (1 + 4 * j + 1) (by omega)]
  simp only [tPH]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_p3 (j : ℕ) (hj : j < l) :
    tail r l (9 * r + 10 + 4 * j + 2) = Rule.and (l + 9 * r + 10 + 4 * j + 2) (l + 7 * r + 3) := by
  rw [show 9 * r + 10 + 4 * j + 2 = 9 * r + 9 + (1 + 4 * j + 2) from by omega, tail_blk4 r l (1 + 4 * j + 2) (by omega)]
  simp only [tPH]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_p4 (j : ℕ) (hj : j < l) :
    tail r l (9 * r + 10 + 4 * j + 3) =
      Rule.or (l + 9 * r + 10 + 4 * j + 1) (l + 9 * r + 10 + 4 * j + 3) := by
  rw [show 9 * r + 10 + 4 * j + 3 = 9 * r + 9 + (1 + 4 * j + 3) from by omega, tail_blk4 r l (1 + 4 * j + 3) (by omega)]
  simp only [tPH]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))

lemma tail_l0 : tail r l (9 * r + 10 + 4 * l) = Rule.prev (5 * l + 9 * r + 15) := by
  rw [show 9 * r + 10 + 4 * l = 9 * r + 10 + 4 * l + (0) from by omega, tail_blk5 r l (0)]
  simp only [tLA]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_l1 : tail r l (9 * r + 10 + 4 * l + 1) = Rule.and (5 * l + 9 * r + 10) (5 * l + 9 * r + 11) := by
  rw [show 9 * r + 10 + 4 * l + 1 = 9 * r + 10 + 4 * l + (1) from by omega, tail_blk5 r l (1)]
  simp only [tLA]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_l2 : tail r l (9 * r + 10 + 4 * l + 2) = Rule.not (5 * l + 9 * r + 10) := by
  rw [show 9 * r + 10 + 4 * l + 2 = 9 * r + 10 + 4 * l + (2) from by omega, tail_blk5 r l (2)]
  simp only [tLA]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_l3 : tail r l (9 * r + 10 + 4 * l + 3) = Rule.and (5 * l + 9 * r + 13) l := by
  rw [show 9 * r + 10 + 4 * l + 3 = 9 * r + 10 + 4 * l + (3) from by omega, tail_blk5 r l (3)]
  simp only [tLA]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_l4 : tail r l (9 * r + 10 + 4 * l + 4) = Rule.or (5 * l + 9 * r + 12) (5 * l + 9 * r + 14) := by
  rw [show 9 * r + 10 + 4 * l + 4 = 9 * r + 10 + 4 * l + (4) from by omega, tail_blk5 r l (4)]
  simp only [tLA]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_l5 : tail r l (9 * r + 10 + 4 * l + 5) = Rule.not (5 * l + 9 * r + 15) := by
  rw [show 9 * r + 10 + 4 * l + 5 = 9 * r + 10 + 4 * l + (5) from by omega, tail_blk5 r l (5)]
  simp only [tLA]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))
lemma tail_lx (a : ℕ) (ha : a < 2 * r) :
    tail r l (9 * r + 10 + 4 * l + 6 + a) = Rule.ex (a + 1) (5 * l + 9 * r + 16 + a) := by
  rw [show 9 * r + 10 + 4 * l + 6 + a = 9 * r + 10 + 4 * l + (6 + a) from by omega, tail_blk5 r l (6 + a)]
  simp only [tLA]; (split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))

end tailfacts


/-! ### The rules of the tail at work -/

section work
variable (n r : ℕ) (A : ℕ → ℕ → Bool) (T : List Rule)

lemma rec_tail (t k : ℕ) (hk : k < 4 * T.length + 11 * r + 16) (rl : Rule)
    (hrl : tail r T.length k = rl) (hok : RefOK (T.length + k) rl) :
    X n (2 * r) A (compl r T) (t + 1) (T.length + k + 1) =
      evalB n (2 * r) A (st n (2 * r) A (compl r T) t) (st n (2 * r) A (compl r T) (t + 1)) rl := by
  have h := rec_eq n (2 * r) A (compl r T) t (T.length + k + 1) (by omega)
    (by rw [compl_length]; omega)
    (by rw [show T.length + k + 1 - 1 = T.length + k by omega, compl_new r T k hk, hrl]; exact hok)
  rw [show T.length + k + 1 - 1 = T.length + k by omega, compl_new r T k hk, hrl] at h
  exact h

lemma z_not (t k a : ℕ) (hk : k < 4 * T.length + 11 * r + 16) (h : tail r T.length k = Rule.not a)
    (ha : 1 ≤ a ∧ a ≤ T.length + k) (u : ℕ) :
    X n (2 * r) A (compl r T) (t + 1) (T.length + k + 1) u =
      xor (decide (u < n ^ (2 * r))) (X n (2 * r) A (compl r T) (t + 1) a u) := by
  rw [rec_tail n r A T t k hk _ h ha]; rfl

lemma z_and (t k a b : ℕ) (hk : k < 4 * T.length + 11 * r + 16) (h : tail r T.length k = Rule.and a b)
    (ha : (1 ≤ a ∧ a ≤ T.length + k) ∧ (1 ≤ b ∧ b ≤ T.length + k)) (u : ℕ) :
    X n (2 * r) A (compl r T) (t + 1) (T.length + k + 1) u =
      (X n (2 * r) A (compl r T) (t + 1) a u && X n (2 * r) A (compl r T) (t + 1) b u) := by
  rw [rec_tail n r A T t k hk _ h ha]; rfl

lemma z_or (t k a b : ℕ) (hk : k < 4 * T.length + 11 * r + 16) (h : tail r T.length k = Rule.or a b)
    (ha : (1 ≤ a ∧ a ≤ T.length + k) ∧ (1 ≤ b ∧ b ≤ T.length + k)) (u : ℕ) :
    X n (2 * r) A (compl r T) (t + 1) (T.length + k + 1) u =
      (X n (2 * r) A (compl r T) (t + 1) a u || X n (2 * r) A (compl r T) (t + 1) b u) := by
  rw [rec_tail n r A T t k hk _ h ha]; rfl

lemma z_prev (t k a : ℕ) (hk : k < 4 * T.length + 11 * r + 16) (h : tail r T.length k = Rule.prev a) :
    X n (2 * r) A (compl r T) (t + 1) (T.length + k + 1) = X n (2 * r) A (compl r T) t a := by
  rw [rec_tail n r A T t k hk _ h trivial]; rfl

lemma z_eq (t k a b : ℕ) (hk : k < 4 * T.length + 11 * r + 16) (h : tail r T.length k = Rule.eq a b)
    (u : ℕ) :
    X n (2 * r) A (compl r T) (t + 1) (T.length + k + 1) u =
      (decide (u < n ^ (2 * r)) && (dig n u a == dig n u b)) := by
  rw [rec_tail n r A T t k hk _ h trivial]; rfl

lemma z_lt (t k a b : ℕ) (hk : k < 4 * T.length + 11 * r + 16) (h : tail r T.length k = Rule.lt a b)
    (u : ℕ) :
    X n (2 * r) A (compl r T) (t + 1) (T.length + k + 1) u =
      (decide (u < n ^ (2 * r)) && decide (dig n u a < dig n u b)) := by
  rw [rec_tail n r A T t k hk _ h trivial]; rfl

end work

/-! ### Comparing the two halves of a tuple -/

lemma dig_low (n r u d : ℕ) (hn : 1 ≤ n) (hd : d < r) : dig n u (d + 1) = (u % n ^ r) / n ^ d % n := by
  rw [dig_lo n r u (d + 1) hn (by omega) (by omega)]
  simp [dig]

lemma dig_high (n r u d : ℕ) : dig n u (r + d + 1) = (u / n ^ r) / n ^ d % n := by
  unfold dig
  rw [Nat.add_sub_cancel, pow_add, Nat.div_div_eq_div_mul]

lemma cmp_lt (P a b x y : ℕ) (hx : x < P) (hy : y < P) :
    x + P * a < y + P * b ↔ a < b ∨ (a = b ∧ x < y) := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact Or.inl hab
    · right
      have hba : b ≤ a := by omega
      have : P * b ≤ P * a := Nat.mul_le_mul_left _ hba
      have hab' : a = b := by
        by_contra hne
        have : b + 1 ≤ a := by omega
        have : P * (b + 1) ≤ P * a := Nat.mul_le_mul_left _ this
        rw [Nat.mul_succ] at this
        omega
      subst hab'
      exact ⟨rfl, by omega⟩
  · rintro (h | ⟨rfl, h⟩)
    · have : P * (a + 1) ≤ P * b := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this
      omega
    · omega
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/complement_at_double_width.lean · wm__gh_jkivilin_c90bc2c1_4

private theorem wm__gh_jkivilin_c90bc2c1_4 : True := trivial

lemma cmp_eq (P a b x y : ℕ) (hx : x < P) (hy : y < P) :
    x + P * a = y + P * b ↔ a = b ∧ x = y := by
  constructor
  · intro h
    have hab : a = b := by
      rcases Nat.lt_trichotomy a b with h1 | h1 | h1
      · have : P * (a + 1) ≤ P * b := Nat.mul_le_mul_left _ h1
        rw [Nat.mul_succ] at this
        omega
      · exact h1
      · have : P * (b + 1) ≤ P * a := Nat.mul_le_mul_left _ h1
        rw [Nat.mul_succ] at this
        omega
    subst hab
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

section cmpblocks
variable (n r : ℕ) (hn : 1 ≤ n) (A : ℕ → ℕ → Bool) (T : List Rule)
include hn

/-- The block LT: `hi < lo` on the lowest `d + 1` digits. -/
theorem lt_inv (t : ℕ) : ∀ d, d < r → ∀ u, u < n ^ (2 * r) →
    X n (2 * r) A (compl r T) (t + 1) (T.length + 4 * d + 4) u =
      decide ((u / n ^ r) % n ^ (d + 1) < (u % n ^ r) % n ^ (d + 1)) := by
  intro d
  induction d with
  | zero =>
    intro hd u hu
    have h1 := z_lt n r A T t 0 (r + 1) 1 (by omega) (by simpa using tail_lt r T.length 0 hd) u
    have h2 := z_eq n r A T t 1 (r + 1) 1 (by omega) (by simpa using tail_lteq r T.length 0 hd) u
    have h3 := z_and n r A T t 2 (T.length + 2) (T.length + 1) (by omega) (tail_ltand0 r T.length hd)
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
    have h4 := z_or n r A T t 3 (T.length + 1) (T.length + 3) (by omega)
      (by simpa using tail_ltor r T.length 0 hd) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
    simp only [Nat.add_zero, Nat.mul_zero] at h1 h2 h3 h4 ⊢
    rw [h4, h3, h2, h1]
    have e1 := dig_high n r u 0
    have e2 := dig_low n r u 0 hn hd
    simp only [Nat.add_zero, pow_zero, Nat.div_one] at e1 e2
    rw [e1, e2]
    simp only [zero_add, pow_one, hu, decide_true, Bool.true_and]
    cases decide ((u / n ^ r) % n < (u % n ^ r) % n) <;> simp
  | succ d ih =>
    intro hd u hu
    have hprev := ih (by omega) u hu
    have h1 := z_lt n r A T t (4 * (d + 1)) (r + (d + 1) + 1) (d + 1 + 1) (by omega)
      (tail_lt r T.length (d + 1) hd) u
    have h2 := z_eq n r A T t (4 * (d + 1) + 1) (r + (d + 1) + 1) (d + 1 + 1) (by omega)
      (tail_lteq r T.length (d + 1) hd) u
    have h3 := z_and n r A T t (4 * (d + 1) + 2) (T.length + 4 * (d + 1) + 2) (T.length + 4 * (d + 1))
      (by omega) (tail_ltand r T.length d hd) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
    have h4 := z_or n r A T t (4 * (d + 1) + 3) (T.length + 4 * (d + 1) + 1) (T.length + 4 * (d + 1) + 3)
      (by omega) (tail_ltor r T.length (d + 1) hd) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
    rw [show T.length + 4 * (d + 1) + 4 = T.length + (4 * (d + 1) + 3) + 1 by omega, h4,
      show T.length + 4 * (d + 1) + 3 = T.length + (4 * (d + 1) + 2) + 1 by omega, h3,
      show T.length + 4 * (d + 1) + 2 = T.length + (4 * (d + 1) + 1) + 1 by omega, h2,
      show T.length + 4 * (d + 1) + 1 = T.length + (4 * (d + 1)) + 1 by omega, h1,
      show T.length + 4 * (d + 1) = T.length + 4 * d + 4 by omega, hprev,
      dig_high n r u (d + 1), dig_low n r u (d + 1) hn hd]
    have hP : 0 < n ^ (d + 1) := Nat.pow_pos hn
    rw [Nat.mod_pow_succ (b := n) (k := d + 1), Nat.mod_pow_succ (b := n) (k := d + 1) (x := u % n ^ r)]
    have hc := cmp_lt (n ^ (d + 1)) ((u / n ^ r) / n ^ (d + 1) % n) ((u % n ^ r) / n ^ (d + 1) % n)
      ((u / n ^ r) % n ^ (d + 1)) ((u % n ^ r) % n ^ (d + 1)) (Nat.mod_lt _ hP) (Nat.mod_lt _ hP)
    rw [Bool.eq_iff_iff]
    simp only [hu, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq]
    rw [hc]

/-- The block EQ: `hi = lo` on the lowest `d + 1` digits. -/
theorem eq_inv (t : ℕ) : ∀ d, d < r → ∀ u, u < n ^ (2 * r) →
    X n (2 * r) A (compl r T) (t + 1) (T.length + 4 * r + 2 * d + 2) u =
      decide ((u / n ^ r) % n ^ (d + 1) = (u % n ^ r) % n ^ (d + 1)) := by
  intro d
  induction d with
  | zero =>
    intro hd u hu
    have h1 := z_eq n r A T t (4 * r) (r + 1) 1 (by omega) (by simpa using tail_eq r T.length 0 hd) u
    have h2 := z_and n r A T t (4 * r + 1) (T.length + 4 * r + 1) (T.length + 4 * r + 1) (by omega)
      (tail_eqand0 r T.length hd) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
    rw [show T.length + 4 * r + 2 * 0 + 2 = T.length + (4 * r + 1) + 1 by omega, h2,
      show T.length + 4 * r + 1 = T.length + 4 * r + 1 from rfl]
    rw [show T.length + 4 * r + 1 = T.length + (4 * r) + 1 by omega, h1]
    have e1 := dig_high n r u 0
    have e2 := dig_low n r u 0 hn hd
    simp only [Nat.add_zero, pow_zero, Nat.div_one] at e1 e2
    rw [e1, e2]
    simp only [zero_add, pow_one, hu, decide_true, Bool.true_and, Bool.and_self]
    rw [Bool.eq_iff_iff]; simp
  | succ d ih =>
    intro hd u hu
    have hprev := ih (by omega) u hu
    have h1 := z_eq n r A T t (4 * r + 2 * (d + 1)) (r + (d + 1) + 1) (d + 1 + 1) (by omega)
      (tail_eq r T.length (d + 1) hd) u
    have h2 := z_and n r A T t (4 * r + 2 * (d + 1) + 1) (T.length + 4 * r + 2 * (d + 1) + 1)
      (T.length + 4 * r + 2 * (d + 1)) (by omega) (tail_eqand r T.length d hd)
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
    rw [show T.length + 4 * r + 2 * (d + 1) + 2 = T.length + (4 * r + 2 * (d + 1) + 1) + 1 by omega, h2,
      show T.length + 4 * r + 2 * (d + 1) + 1 = T.length + (4 * r + 2 * (d + 1)) + 1 by omega, h1,
      show T.length + 4 * r + 2 * (d + 1) = T.length + 4 * r + 2 * d + 2 by omega, hprev,
      dig_high n r u (d + 1), dig_low n r u (d + 1) hn hd]
    have hP : 0 < n ^ (d + 1) := Nat.pow_pos hn
    rw [Nat.mod_pow_succ (b := n) (k := d + 1), Nat.mod_pow_succ (b := n) (k := d + 1) (x := u % n ^ r)]
    have hc := cmp_eq (n ^ (d + 1)) ((u / n ^ r) / n ^ (d + 1) % n) ((u % n ^ r) / n ^ (d + 1) % n)
      ((u / n ^ r) % n ^ (d + 1)) ((u % n ^ r) % n ^ (d + 1)) (Nat.mod_lt _ hP) (Nat.mod_lt _ hP)
    rw [Bool.eq_iff_iff]
    simp only [hu, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rw [hc]

end cmpblocks


/-! ### Tuples as two halves -/

lemma pow_two_mul (n r : ℕ) : n ^ (2 * r) = n ^ r * n ^ r := by rw [two_mul, pow_add]

lemma tup (N h w : ℕ) (hh : h < N) (hw : w < N) :
    h * N + w < N * N ∧ (h * N + w) / N = h ∧ (h * N + w) % N = w := by
  have hN : 0 < N := by omega
  refine ⟨?_, ?_, ?_⟩
  · have : (h + 1) * N ≤ N * N := Nat.mul_le_mul_right _ hh
    nlinarith
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hw, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]

lemma repl_lo (n r u w : ℕ) : repl n 0 r u w = (u / n ^ r) * n ^ r + w := by
  simp [repl, Nat.mod_one]

lemma repl_hi (n r u w : ℕ) (hu : u < n ^ r * n ^ r) : repl n r r u w = w * n ^ r + u % n ^ r := by
  unfold repl
  rw [Nat.div_div_eq_div_mul, Nat.div_eq_of_lt hu]
  simp

lemma repl_all (n r u w : ℕ) (hu : u < n ^ (2 * r)) : repl n 0 (2 * r) u w = w := by
  unfold repl
  simp [Nat.div_eq_of_lt hu, Nat.mod_one]

/-! ### The clock -/

section clock
variable (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (A : ℕ → ℕ → Bool) (T : List Rule)
include hn hr

lemma zn (t k a : ℕ) (hk : k < 4 * T.length + 11 * r + 16) (h : tail r T.length k = Rule.not a)
    (ha : 1 ≤ a ∧ a ≤ T.length + k) (u : ℕ) (hu : u < n ^ (2 * r)) :
    X n (2 * r) A (compl r T) (t + 1) (T.length + k + 1) u = true ↔
      ¬ X n (2 * r) A (compl r T) (t + 1) a u = true := by
  rw [z_not n r A T t k a hk h ha u]
  simp [hu]

lemma za (t k a b : ℕ) (hk : k < 4 * T.length + 11 * r + 16) (h : tail r T.length k = Rule.and a b)
    (ha : (1 ≤ a ∧ a ≤ T.length + k) ∧ (1 ≤ b ∧ b ≤ T.length + k)) (u : ℕ) :
    X n (2 * r) A (compl r T) (t + 1) (T.length + k + 1) u = true ↔
      X n (2 * r) A (compl r T) (t + 1) a u = true ∧ X n (2 * r) A (compl r T) (t + 1) b u = true := by
  rw [z_and n r A T t k a b hk h ha u, Bool.and_eq_true]

/-- The relation LT. -/
lemma lt_full (t u : ℕ) (hu : u < n ^ (2 * r)) :
    X n (2 * r) A (compl r T) (t + 1) (T.length + 4 * r) u = true ↔ u / n ^ r < u % n ^ r := by
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  have h := lt_inv n (d + 1) hn A T t d (by omega) u hu
  rw [show T.length + 4 * (d + 1) = T.length + 4 * d + 4 by omega, h, decide_eq_true_eq]
  have hN : 0 < n ^ (d + 1) := Nat.pow_pos hn
  have hhi : u / n ^ (d + 1) < n ^ (d + 1) := by
    rw [Nat.div_lt_iff_lt_mul hN, ← pow_two_mul]; exact hu
  rw [Nat.mod_eq_of_lt hhi, Nat.mod_mod]

/-- The relation EQ. -/
lemma eq_full' (t u : ℕ) (hu : u < n ^ (2 * r)) :
    X n (2 * r) A (compl r T) (t + 1) (T.length + 6 * r) u = true ↔ u / n ^ r = u % n ^ r := by
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  have h := eq_inv n (d + 1) hn A T t d (by omega) u hu
  rw [show T.length + 6 * (d + 1) = T.length + 4 * (d + 1) + 2 * d + 2 by omega, h, decide_eq_true_eq]
  have hN : 0 < n ^ (d + 1) := Nat.pow_pos hn
  have hhi : u / n ^ (d + 1) < n ^ (d + 1) := by
    rw [Nat.div_lt_iff_lt_mul hN, ← pow_two_mul]; exact hu
  rw [Nat.mod_eq_of_lt hhi, Nat.mod_mod]

/-- One round of the clock: from (the clock holds the `lo` below `c`) to the same with the next value, and
the relation FP says whether `c` was `n^r`. -/
theorem clock_step (t c : ℕ) (hc : c ≤ n ^ r)
    (hC : ∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) t (T.length + 9 * r + 9) u = true ↔ u % n ^ r < c)) :
    (∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (T.length + 7 * r + 3) u = true ↔ c = n ^ r)) ∧
    (∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (T.length + 9 * r + 9) u = true ↔
        u % n ^ r < (if c = n ^ r then 0 else c) + 1)) := by
  have hN : 0 < n ^ r := Nat.pow_pos hn
  have hb : n ^ (2 * r) = n ^ r * n ^ r := pow_two_mul n r
  have hlen : (compl r T).length = 5 * T.length + 11 * r + 16 := compl_length r T
  have hhi : ∀ u, u < n ^ (2 * r) → u / n ^ r < n ^ r := by
    intro u hu
    rw [Nat.div_lt_iff_lt_mul hN, ← hb]; exact hu
  have hlo : ∀ u, u % n ^ r < n ^ r := fun u => Nat.mod_lt _ hN
  -- the previous clock, and its negation
  have pA : ∀ u, X n (2 * r) A (compl r T) (t + 1) (T.length + 6 * r + 1) u =
      X n (2 * r) A (compl r T) t (T.length + 9 * r + 9) u := by
    intro u
    have := z_prev n r A T t (6 * r) (T.length + 9 * r + 9) (by omega) (tail_c0 r T.length)
    rw [show T.length + 6 * r + 1 = T.length + 6 * r + 1 from rfl, this]
  have pB : ∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (T.length + 6 * r + 2) u = true ↔ ¬ u % n ^ r < c) := by
    intro u hu
    have := zn n r hn hr A T t (6 * r + 1) (T.length + 6 * r + 1) (by omega) (tail_c1 r T.length)
      ⟨by omega, by omega⟩ u hu
    rw [show T.length + 6 * r + 2 = T.length + (6 * r + 1) + 1 by omega, this, pA u, hC u hu]
  -- the first chain: some lo is outside the previous clock
  have pX1 : ∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (T.length + 7 * r + 2) u = true ↔ c < n ^ r) := by
    intro u hu
    have hch := chain n (2 * r) A (compl r T) hn t (T.length + 6 * r + 2) 0 r (by omega) (by omega)
      (by rw [hlen]; omega) (by
        intro a ha
        rw [show T.length + 6 * r + 2 + a = T.length + (6 * r + 2 + a) by omega,
          compl_new r T _ (by omega), tail_cx1 r T.length a ha]
        congr 1 <;> omega) r le_rfl u hu
    rw [show T.length + 7 * r + 2 = T.length + 6 * r + 2 + r by omega, hch]
    constructor
    · rintro ⟨w, hw, h⟩
      rw [repl_lo] at h
      obtain ⟨h1, -, h3⟩ := tup (n ^ r) (u / n ^ r) w (hhi u hu) hw
      rw [pB _ (by rw [hb]; exact h1), h3] at h
      omega
    · intro h
      refine ⟨c, h, ?_⟩
      rw [repl_lo]
      obtain ⟨h1, -, h3⟩ := tup (n ^ r) (u / n ^ r) c (hhi u hu) h
      rw [pB _ (by rw [hb]; exact h1), h3]
      omega
  have pFP : ∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (T.length + 7 * r + 3) u = true ↔ c = n ^ r) := by
    intro u hu
    have := zn n r hn hr A T t (7 * r + 2) (T.length + 7 * r + 2) (by omega) (tail_c3 r T.length)
      ⟨by omega, by omega⟩ u hu
    rw [show T.length + 7 * r + 3 = T.length + (7 * r + 2) + 1 by omega, this, pX1 u hu]
    omega
  have pNF : ∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (T.length + 7 * r + 4) u = true ↔ c ≠ n ^ r) := by
    intro u hu
    have := zn n r hn hr A T t (7 * r + 3) (T.length + 7 * r + 3) (by omega) (tail_c4 r T.length)
      ⟨by omega, by omega⟩ u hu
    rw [show T.length + 7 * r + 4 = T.length + (7 * r + 3) + 1 by omega, this, pFP u hu]
  have pCP : ∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (T.length + 7 * r + 5) u = true ↔
        u % n ^ r < c ∧ c ≠ n ^ r) := by
    intro u hu
    have := za n r hn hr A T t (7 * r + 4) (T.length + 6 * r + 1) (T.length + 7 * r + 4) (by omega)
      (tail_c5 r T.length) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/complement_at_double_width.lean · wm__gh_jkivilin_c90bc2c1_5
    rw [show T.length + 7 * r + 5 = T.length + (7 * r + 4) + 1 by omega, this, pA u, hC u hu, pNF u hu]
  have pCE : ∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (T.length + 7 * r + 6) u = true ↔
        (u % n ^ r < c ∧ c ≠ n ^ r) ∧ u / n ^ r = u % n ^ r) := by
    intro u hu
    have := za n r hn hr A T t (7 * r + 5) (T.length + 7 * r + 5) (T.length + 6 * r) (by omega)
      (tail_c6 r T.length) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
    rw [show T.length + 7 * r + 6 = T.length + (7 * r + 5) + 1 by omega, this, pCP u hu,
      eq_full' n r hn hr A T t u hu]
  -- the second chain: the previous clock (after the reset) read at hi
  have pX2 : ∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (T.length + 8 * r + 6) u = true ↔
        u / n ^ r < c ∧ c ≠ n ^ r) := by
    intro u hu
    have hch := chain n (2 * r) A (compl r T) hn t (T.length + 7 * r + 6) 0 r (by omega) (by omega)
      (by rw [hlen]; omega) (by
        intro a ha
        rw [show T.length + 7 * r + 6 + a = T.length + (7 * r + 6 + a) by omega,
          compl_new r T _ (by omega), tail_cx2 r T.length a ha]
        congr 1 <;> omega) r le_rfl u hu
    rw [show T.length + 8 * r + 6 = T.length + 7 * r + 6 + r by omega, hch]
    constructor
    · rintro ⟨w, hw, h⟩
      rw [repl_lo] at h
      obtain ⟨h1, h2, h3⟩ := tup (n ^ r) (u / n ^ r) w (hhi u hu) hw
      rw [pCE _ (by rw [hb]; exact h1), h2, h3] at h
      obtain ⟨⟨h4, h5⟩, h6⟩ := h
      exact ⟨by omega, h5⟩
    · rintro ⟨h4, h5⟩
      refine ⟨u / n ^ r, hhi u hu, ?_⟩
      rw [repl_lo]
      obtain ⟨h1, h2, h3⟩ := tup (n ^ r) (u / n ^ r) (u / n ^ r) (hhi u hu) (hhi u hu)
      rw [pCE _ (by rw [hb]; exact h1), h2, h3]
      exact ⟨⟨h4, h5⟩, rfl⟩
  have pNY : ∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (T.length + 8 * r + 7) u = true ↔
        ¬ (u / n ^ r < c ∧ c ≠ n ^ r)) := by
    intro u hu
    have := zn n r hn hr A T t (8 * r + 6) (T.length + 8 * r + 6) (by omega) (tail_c7 r T.length)
      ⟨by omega, by omega⟩ u hu
    rw [show T.length + 8 * r + 7 = T.length + (8 * r + 6) + 1 by omega, this, pX2 u hu]
  have pLN : ∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (T.length + 8 * r + 8) u = true ↔
        u / n ^ r < u % n ^ r ∧ ¬ (u / n ^ r < c ∧ c ≠ n ^ r)) := by
    intro u hu
    have := za n r hn hr A T t (8 * r + 7) (T.length + 4 * r) (T.length + 8 * r + 7) (by omega)
      (tail_c8 r T.length) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
    rw [show T.length + 8 * r + 8 = T.length + (8 * r + 7) + 1 by omega, this,
      lt_full n r hn hr A T t u hu, pNY u hu]
  -- the third chain: some hi below lo is outside
  have pX3 : ∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (T.length + 9 * r + 8) u = true ↔
        (if c = n ^ r then 0 else c) < u % n ^ r) := by
    intro u hu
    have hch := chain n (2 * r) A (compl r T) hn t (T.length + 8 * r + 8) r r (by omega) (by omega)
      (by rw [hlen]; omega) (by
        intro a ha
        rw [show T.length + 8 * r + 8 + a = T.length + (8 * r + 8 + a) by omega,
          compl_new r T _ (by omega), tail_cx3 r T.length a ha]
        congr 1 <;> omega) r le_rfl u hu
    rw [show T.length + 9 * r + 8 = T.length + 8 * r + 8 + r by omega, hch]
    constructor
    · rintro ⟨w, hw, h⟩
      rw [repl_hi n r u w (by rw [← hb]; exact hu)] at h
      obtain ⟨h1, h2, h3⟩ := tup (n ^ r) w (u % n ^ r) hw (hlo u)
      rw [pLN _ (by rw [hb]; exact h1), h2, h3] at h
      obtain ⟨h4, h5⟩ := h
      by_cases hcN : c = n ^ r
      · rw [if_pos hcN]; omega
      · rw [if_neg hcN]
        by_contra hle
        exact h5 ⟨by omega, hcN⟩
    · intro h
      refine ⟨if c = n ^ r then 0 else c, ?_, ?_⟩
      · have := hlo u; omega
      · rw [repl_hi n r u _ (by rw [← hb]; exact hu)]
        obtain ⟨h1, h2, h3⟩ := tup (n ^ r) (if c = n ^ r then 0 else c) (u % n ^ r)
          (by have := hlo u; omega) (hlo u)
        rw [pLN _ (by rw [hb]; exact h1), h2, h3]
        refine ⟨h, ?_⟩
        rintro ⟨h4, h5⟩
        rw [if_neg h5] at h4
        omega
  refine ⟨pFP, ?_⟩
  intro u hu
  have := zn n r hn hr A T t (9 * r + 8) (T.length + 9 * r + 8) (by omega) (tail_c9 r T.length)
    ⟨by omega, by omega⟩ u hu
  rw [show T.length + 9 * r + 9 = T.length + (9 * r + 8) + 1 by omega, this, pX3 u hu]
  omega

end clock


/-! ### The value of the clock -/

/-- The number of `lo` in the clock after `t` rounds, with `N` tuples in all. -/
def cl (N t : ℕ) : ℕ := if t = 0 then 0 else if t % N = 0 then N else t % N

private theorem wm__gh_jkivilin_c90bc2c1_5 : True := trivial

lemma cl_le (N t : ℕ) (hN : 0 < N) : cl N t ≤ N := by
  unfold cl
  split_ifs
  · omega
  · exact le_rfl
  · exact (Nat.mod_lt _ hN).le

lemma cl_eq (N t : ℕ) (hN : 0 < N) : cl N t = N ↔ t ≠ 0 ∧ t % N = 0 := by
  unfold cl
  split_ifs with h1 h2
  · constructor
    · intro h; omega
    · rintro ⟨h, -⟩; exact absurd h1 h
  · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩
  · have := Nat.mod_lt t hN
    constructor
    · intro h; omega
    · rintro ⟨-, h⟩; exact absurd h h2

lemma cl_succ (N t : ℕ) (hN : 0 < N) : cl N (t + 1) = (if cl N t = N then 0 else cl N t) + 1 := by
  have hmod : (t + 1) % N = (t % N + 1) % N := by
    rw [Nat.add_mod]
    by_cases h1 : N = 1
    · subst h1; simp
    · rw [Nat.mod_eq_of_lt (show 1 < N by omega)]
  have hlt := Nat.mod_lt t hN
  by_cases ht : t = 0
  · subst ht
    have h0 : cl N 0 = 0 := by simp [cl]
    rw [h0, if_neg (by omega)]
    unfold cl
    rw [if_neg (by omega)]
    by_cases h1 : N = 1
    · subst h1; simp
    · rw [Nat.mod_eq_of_lt (show 1 < N by omega), if_neg (by omega)]
  · by_cases hz : t % N = 0
    · have hc : cl N t = N := (cl_eq N t hN).2 ⟨ht, hz⟩
      rw [hc, if_pos rfl]
      unfold cl
      rw [if_neg (by omega), hmod, hz]
      by_cases h1 : N = 1
      · subst h1; simp
      · rw [Nat.mod_eq_of_lt (show 0 + 1 < N by omega), if_neg (by omega)]
    · have hc : cl N t = t % N := by unfold cl; rw [if_neg ht, if_neg hz]
      rw [hc, if_neg (by omega)]
      unfold cl
      rw [if_neg (by omega), hmod]
      by_cases h2 : t % N + 1 = N
      · rw [h2, Nat.mod_self, if_pos rfl]
      · rw [Nat.mod_eq_of_lt (show t % N + 1 < N by omega), if_neg (by omega)]

lemma phase_arith (N j t : ℕ) (hN : 0 < N) :
    (j + 1) * N + 1 ≤ t + 1 ↔ (j + 1) * N + 1 ≤ t ∨ (j * N + 1 ≤ t ∧ (t ≠ 0 ∧ t % N = 0)) := by
  have e : (j + 1) * N = j * N + N := Nat.succ_mul j N
  constructor
  · intro h
    by_cases h1 : (j + 1) * N + 1 ≤ t
    · exact Or.inl h1
    · right
      have ht : t = (j + 1) * N := by omega
      refine ⟨by omega, by omega, ?_⟩
      rw [ht, Nat.mul_mod_left]
  · rintro (h | ⟨h1, -, h3⟩)
    · omega
    · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h3
      have hq' : j + 1 ≤ q := by
        by_contra hlt
        have : q ≤ j := by omega
        have : N * q ≤ N * j := Nat.mul_le_mul_left _ this
        rw [Nat.mul_comm N j] at this
        omega
      have : N * (j + 1) ≤ N * q := Nat.mul_le_mul_left _ hq'
      rw [Nat.mul_comm N (j + 1)] at this
      omega

/-! ### The invariants -/

section invariants
variable (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (A : ℕ → ℕ → Bool) (T : List Rule)
  (hwf : WellFormed r true T = true)
include hn hr hwf

lemma len_pos : 1 ≤ T.length := by
  unfold WellFormed at hwf
  rw [Bool.and_eq_true] at hwf
  have h := hwf.1
  cases T with
  | nil => simp at h
  | cons a l => simp

/-- After every round: the clock, the phases, the latch. -/
theorem inv : ∀ t,
    (∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) t (T.length + 9 * r + 9) u = true ↔ u % n ^ r < cl (n ^ r) t)) ∧
    (∀ j, j ≤ T.length → ∀ u, u < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) t (T.length + 9 * r + 10 + 4 * j) u = true ↔ j * n ^ r + 1 ≤ t)) ∧
    (∀ u, u < n ^ (2 * r) →
      X n (2 * r) A (compl r T) t (5 * T.length + 9 * r + 15) u =
        X n r A T (min t (T.length * n ^ r)) T.length (u % n ^ r)) := by
  have hN : 0 < n ^ r := Nat.pow_pos hn
  have hL := len_pos n r hn hr T hwf
  intro t
  induction t with
  | zero =>
    refine ⟨fun u _ => ?_, fun j _ u _ => ?_, fun u _ => ?_⟩
    · rw [X_zero]; simp [cl]
    · rw [X_zero]; simp
    · rw [X_zero, Nat.zero_min, X_zero]
  | succ t ih =>
    obtain ⟨hC, hP, hS⟩ := ih
    obtain ⟨hFP, hC'⟩ := clock_step n r hn hr A T t (cl (n ^ r) t) (cl_le _ _ hN) hC
    have hP' : ∀ j, j ≤ T.length → ∀ u, u < n ^ (2 * r) →
        (X n (2 * r) A (compl r T) (t + 1) (T.length + 9 * r + 10 + 4 * j) u = true ↔
          j * n ^ r + 1 ≤ t + 1) := by
      intro j hj u hu
      cases j with
      | zero =>
        have h := z_eq n r A T t (9 * r + 9) 1 1 (by omega) (tail_true r T.length) u
        rw [show T.length + 9 * r + 10 + 4 * 0 = T.length + (9 * r + 9) + 1 by omega, h]
        simp [hu]
      | succ j =>
        have hj' : j < T.length := by omega
        have f1 := z_prev n r A T t (9 * r + 10 + 4 * j) _ (by omega) (tail_p1 r T.length j hj')
        have f2 := z_prev n r A T t (9 * r + 10 + 4 * j + 1) _ (by omega) (tail_p2 r T.length j hj')
        have f3 := za n r hn hr A T t (9 * r + 10 + 4 * j + 2) _ _ (by omega) (tail_p3 r T.length j hj')
          ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
        have f4 := z_or n r A T t (9 * r + 10 + 4 * j + 3) _ _ (by omega) (tail_p4 r T.length j hj')
          ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
        rw [show T.length + 9 * r + 10 + 4 * (j + 1) = T.length + (9 * r + 10 + 4 * j + 3) + 1 by omega,
          f4, Bool.or_eq_true,
          show T.length + 9 * r + 10 + 4 * j + 1 = T.length + (9 * r + 10 + 4 * j) + 1 by omega, f1,
          show T.length + 9 * r + 10 + 4 * j + 3 = T.length + (9 * r + 10 + 4 * j + 2) + 1 by omega, f3,
          show T.length + 9 * r + 10 + 4 * j + 2 = T.length + (9 * r + 10 + 4 * j + 1) + 1 by omega, f2,
          hFP u hu, cl_eq _ _ hN,
          show T.length + 9 * r + 10 + 4 * j + 4 = T.length + 9 * r + 10 + 4 * (j + 1) by omega,
          hP (j + 1) hj u hu, hP j (by omega) u hu]
        exact (phase_arith (n ^ r) j t hN).symm
    refine ⟨fun u hu => ?_, hP', fun u hu => ?_⟩
    · rw [hC' u hu, cl_succ _ _ hN]
    · have l0 := z_prev n r A T t (9 * r + 10 + 4 * T.length) _ (by omega) (tail_l0 r T.length)
      have l1 := z_and n r A T t (9 * r + 10 + 4 * T.length + 1) _ _ (by omega) (tail_l1 r T.length)
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
      have l2 := z_not n r A T t (9 * r + 10 + 4 * T.length + 2) _ (by omega) (tail_l2 r T.length)
        ⟨by omega, by omega⟩ u
      have l3 := z_and n r A T t (9 * r + 10 + 4 * T.length + 3) _ _ (by omega) (tail_l3 r T.length)
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
      have l4 := z_or n r A T t (9 * r + 10 + 4 * T.length + 4) _ _ (by omega) (tail_l4 r T.length)
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ u
      have hD : X n (2 * r) A (compl r T) (t + 1) (5 * T.length + 9 * r + 10) u =
          decide (T.length * n ^ r + 1 ≤ t + 1) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        have := hP' T.length le_rfl u hu
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/complement_at_double_width.lean · wm__gh_jkivilin_c90bc2c1_6
        rw [show T.length + 9 * r + 10 + 4 * T.length = 5 * T.length + 9 * r + 10 by omega] at this
        exact this
      have hLr := cyl n r hn A T hwf (t + 1) T.length hL le_rfl u
      rw [show 5 * T.length + 9 * r + 15 = T.length + (9 * r + 10 + 4 * T.length + 4) + 1 by omega, l4,
        show 5 * T.length + 9 * r + 12 = T.length + (9 * r + 10 + 4 * T.length + 1) + 1 by omega, l1,
        show 5 * T.length + 9 * r + 14 = T.length + (9 * r + 10 + 4 * T.length + 3) + 1 by omega, l3,
        show 5 * T.length + 9 * r + 13 = T.length + (9 * r + 10 + 4 * T.length + 2) + 1 by omega, l2,
        show 5 * T.length + 9 * r + 11 = T.length + (9 * r + 10 + 4 * T.length) + 1 by omega, l0,
        hD, hLr, hS u hu]
      by_cases hK : T.length * n ^ r ≤ t
      · rw [Nat.min_eq_right hK, Nat.min_eq_right (by omega)]
        simp [hu, show T.length * n ^ r + 1 ≤ t + 1 by omega]
      · have e1 : min t (T.length * n ^ r) = t := Nat.min_eq_left (by omega)
        have e2 : min (t + 1) (T.length * n ^ r) = t + 1 := Nat.min_eq_left (by omega)
        rw [e1, e2]
        simp [hu, show ¬ T.length * n ^ r + 1 ≤ t + 1 by omega]

/-- The last relation of the list: some tuple is missing from the latched relation. -/
theorem final_rel (t : ℕ) (u : ℕ) (hu : u < n ^ (2 * r)) :
    X n (2 * r) A (compl r T) (t + 1) (5 * T.length + 11 * r + 16) u = true ↔
      ∃ lo, lo < n ^ r ∧
        X n r A T (min (t + 1) (T.length * n ^ r)) T.length lo = false := by
  have hN : 0 < n ^ r := Nat.pow_pos hn
  have hb : n ^ (2 * r) = n ^ r * n ^ r := pow_two_mul n r
  obtain ⟨-, -, hS⟩ := inv n r hn hr A T hwf (t + 1)
  have l5 : ∀ w, w < n ^ (2 * r) →
      (X n (2 * r) A (compl r T) (t + 1) (5 * T.length + 9 * r + 16) w = true ↔
        ¬ X n (2 * r) A (compl r T) (t + 1) (5 * T.length + 9 * r + 15) w = true) := by
    intro w hw
    have := zn n r hn hr A T t (9 * r + 10 + 4 * T.length + 5) _ (by omega) (tail_l5 r T.length)
      ⟨by omega, by omega⟩ w hw
    rw [show 5 * T.length + 9 * r + 16 = T.length + (9 * r + 10 + 4 * T.length + 5) + 1 by omega, this]
  have hch := chain n (2 * r) A (compl r T) hn t (5 * T.length + 9 * r + 16) 0 (2 * r) (by omega)
    (by omega) (by rw [compl_length]; omega) (by
      intro a ha
      rw [show 5 * T.length + 9 * r + 16 + a = T.length + (9 * r + 10 + 4 * T.length + 6 + a) by omega,
        compl_new r T _ (by omega), tail_lx r T.length a ha]
      congr 1 <;> omega) (2 * r) le_rfl u hu
  rw [show 5 * T.length + 11 * r + 16 = 5 * T.length + 9 * r + 16 + 2 * r by omega, hch]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [repl_all n r u w hu, l5 w hw, hS w hw] at h
    exact ⟨w % n ^ r, Nat.mod_lt _ hN, by simpa using h⟩
  · rintro ⟨lo, hlo, h⟩
    have hlo' : lo < n ^ (2 * r) := by
      rw [hb]
      calc lo < n ^ r := hlo
        _ = n ^ r * 1 := (Nat.mul_one _).symm
        _ ≤ n ^ r * n ^ r := Nat.mul_le_mul_left _ hN
    refine ⟨lo, hlo', ?_⟩
    rw [repl_all n r u lo hu, l5 lo hlo', hS lo hlo', Nat.mod_eq_of_lt hlo, h]
    simp

end invariants


/-! ### The new list is well formed -/

lemma chk_mono (r r' d d' : ℕ) (o : Bool) (j : ℕ) (rl : Rule) (h : chk r d o j rl = true)
    (hr : r ≤ r') (hd : d ≤ d') : chk r' d' o j rl = true := by
  cases rl <;> simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h ⊢ <;>
    first | (refine ⟨⟨?_, ?_⟩, ?_⟩ <;> first | exact h.1.1 | omega) | omega

private theorem wm__gh_jkivilin_c90bc2c1_6 : True := trivial

lemma chk_tail (r l k : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) (hk : k < 4 * l + 11 * r + 16) :
    chk (2 * r) (5 * l + 11 * r + 16) true (l + k) (tail r l k) = true := by
  by_cases h1 : k < 4 * r
  · obtain ⟨d, ρ, hk', hρ⟩ : ∃ d ρ, k = 4 * d + ρ ∧ ρ < 4 := ⟨k / 4, k % 4, by omega, by omega⟩
    have hd : d < r := by omega
    interval_cases ρ
    · rw [hk']; simp only [Nat.add_zero]; rw [tail_lt r l d hd]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [hk', tail_lteq r l d hd]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · cases d with
      | zero => rw [hk', tail_ltand0 r l hr]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
      | succ d => rw [hk', tail_ltand r l d hd]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [hk', tail_ltor r l d hd]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
  by_cases h2 : k < 6 * r
  · obtain ⟨d, ρ, hk', hρ⟩ : ∃ d ρ, k = 4 * r + 2 * d + ρ ∧ ρ < 2 :=
      ⟨(k - 4 * r) / 2, (k - 4 * r) % 2, by omega, by omega⟩
    have hd : d < r := by omega
    interval_cases ρ
    · rw [hk']; simp only [Nat.add_zero]; rw [tail_eq r l d hd]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · cases d with
      | zero => rw [hk', tail_eqand0 r l hr]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
      | succ d => rw [hk', tail_eqand r l d hd]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
  by_cases h3 : k < 9 * r + 9
  · have hc : k = 6 * r ∨ k = 6 * r + 1 ∨ (∃ a, a < r ∧ k = 6 * r + 2 + a) ∨ k = 7 * r + 2 ∨
        k = 7 * r + 3 ∨ k = 7 * r + 4 ∨ k = 7 * r + 5 ∨ (∃ a, a < r ∧ k = 7 * r + 6 + a) ∨
        k = 8 * r + 6 ∨ k = 8 * r + 7 ∨ (∃ a, a < r ∧ k = 8 * r + 8 + a) ∨ k = 9 * r + 8 := by
      by_cases a1 : k < 6 * r + 2
      · omega
      by_cases a2 : k < 7 * r + 2
      · exact Or.inr (Or.inr (Or.inl ⟨k - (6 * r + 2), by omega, by omega⟩))
      by_cases a3 : k < 7 * r + 6
      · omega
      by_cases a4 : k < 8 * r + 6
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k - (7 * r + 6), by omega, by omega⟩)))))))
      by_cases a5 : k < 8 * r + 8
      · omega
      by_cases a6 : k < 9 * r + 8
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k - (8 * r + 8), by omega, by omega⟩))))))))))
      omega
    rcases hc with h | h | ⟨a, ha, h⟩ | h | h | h | h | ⟨a, ha, h⟩ | h | h | ⟨a, ha, h⟩ | h
    · rw [h, tail_c0]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_c1]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_cx1 r l a ha]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_c3]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_c4]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_c5]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_c6]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_cx2 r l a ha]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_c7]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_c8]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_cx3 r l a ha]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_c9]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
  by_cases h4 : k < 9 * r + 10 + 4 * l
  · by_cases h0 : k = 9 * r + 9
    · rw [h0, tail_true]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · obtain ⟨j, ρ, hk', hρ⟩ : ∃ j ρ, k = 9 * r + 10 + 4 * j + ρ ∧ ρ < 4 :=
        ⟨(k - (9 * r + 10)) / 4, (k - (9 * r + 10)) % 4, by omega, by omega⟩
      have hj : j < l := by omega
      interval_cases ρ
      · rw [hk']; simp only [Nat.add_zero]; rw [tail_p1 r l j hj]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
      · rw [hk', tail_p2 r l j hj]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
      · rw [hk', tail_p3 r l j hj]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
      · rw [hk', tail_p4 r l j hj]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
  · have hc : k = 9 * r + 10 + 4 * l ∨ k = 9 * r + 10 + 4 * l + 1 ∨ k = 9 * r + 10 + 4 * l + 2 ∨
        k = 9 * r + 10 + 4 * l + 3 ∨ k = 9 * r + 10 + 4 * l + 4 ∨ k = 9 * r + 10 + 4 * l + 5 ∨
        ∃ a, a < 2 * r ∧ k = 9 * r + 10 + 4 * l + 6 + a := by
      by_cases a1 : k < 9 * r + 10 + 4 * l + 6
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨k - (9 * r + 10 + 4 * l + 6), by omega, by omega⟩)))))
    rcases hc with h | h | h | h | h | h | ⟨a, ha, h⟩
    · rw [h, tail_l0]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_l1]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_l2]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_l3]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_l4]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_l5]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
    · rw [h, tail_lx r l a ha]; (simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)

theorem wf_compl (r : ℕ) (hr : 1 ≤ r) (T : List Rule) (hwf : WellFormed r true T = true) :
    WellFormed (2 * r) true (compl r T) = true := by
  have hL : 1 ≤ T.length := by
    unfold WellFormed at hwf
    rw [Bool.and_eq_true] at hwf
    have h := hwf.1
    cases T with
    | nil => simp at h
    | cons a l => simp
  unfold WellFormed
  rw [Bool.and_eq_true]
  constructor
  · have : (compl r T) ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [compl_length] at this
      simp at this
    cases hc : compl r T with
    | nil => exact absurd hc this
    | cons a l => rfl
  · rw [wfAux_iff]
    intro k hk
    rw [compl_length] at hk ⊢
    rw [Nat.zero_add]
    by_cases hkT : k < T.length
    · have h1 := wf_chk r T hwf (k + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h1
      have h2 := compl_old r T (k + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h2
      rw [h2]
      exact chk_mono r (2 * r) T.length _ true k _ h1 (by omega) (by omega)
    · obtain ⟨k', rfl⟩ : ∃ k', k = T.length + k' := ⟨k - T.length, by omega⟩
      rw [compl_new r T k' (by omega)]
      exact chk_tail r T.length k' hr hL (by omega)

/-! ### The theorem -/

/-- **The complement, inside the template model.** For a well formed ordered list `T` of width `r ≥ 1`,
the list `compl r T` is well formed and ordered, has width `2 r` and `5 |T| + 11 r + 16` rules, and its
answer is the negation of the answer of `T` on every graph. -/
theorem complement_inside (r : ℕ) (hr : 1 ≤ r) (T : List Rule) (hwf : WellFormed r true T = true) :
    WellFormed (2 * r) true (compl r T) = true ∧
    (compl r T).length = 5 * T.length + 11 * r + 16 ∧
    ∀ n, 1 ≤ n → ∀ m, answer n (2 * r) m (compl r T) = !(answer n r m T) := by
  refine ⟨wf_compl r hr T hwf, compl_length r T, fun n hn m => ?_⟩
  have hN : 0 < n ^ r := Nat.pow_pos hn
  have hb : 0 < n ^ (2 * r) := Nat.pow_pos hn
  have hL := len_pos n r hn hr T hwf
  rw [Bool.eq_iff_iff, answer_bits, Bool.not_eq_true', ← Bool.not_eq_true, answer_bits, compl_length]
  obtain ⟨K', hK'⟩ : ∃ K', (5 * T.length + 11 * r + 16) * n ^ (2 * r) = K' + 1 :=
    ⟨(5 * T.length + 11 * r + 16) * n ^ (2 * r) - 1, by
      have : 1 ≤ (5 * T.length + 11 * r + 16) * n ^ (2 * r) := Nat.mul_pos (by omega) hb
      omega⟩
  have hKle : T.length * n ^ r ≤ K' + 1 := by
    rw [← hK']
    have h1 : n ^ r ≤ n ^ (2 * r) := Nat.pow_le_pow_right hn (by omega)
    exact Nat.mul_le_mul (by omega) h1
  rw [hK']
  have hfin := fun u hu => final_rel n r hn hr (adj m) T hwf K' u hu
  rw [Nat.min_eq_right hKle] at hfin
  constructor
  · intro h hall
    obtain ⟨lo, hlo, hf⟩ := (hfin 0 hb).1 (h 0 hb)
    rw [hall lo hlo] at hf
    exact absurd hf (by simp)
  · intro h u hu
    rw [hfin u hu]
    by_contra hne
    apply h
    intro lo hlo
    by_contra hx
    exact hne ⟨lo, hlo, by simpa using hx⟩


end Direct

theorem complement_at_double_width : ∀ (r : ℕ) (T : List PEqualNP.UniformTemplate.Rule), 1 ≤ r → PEqualNP.UniformTemplate.WellFormed r true T = true → ∃ T' : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed (2 * r) true T' = true ∧ T'.length = 5 * T.length + 11 * r + 16 ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, PEqualNP.UniformTemplate.answer n (2 * r) m T' = !(PEqualNP.UniformTemplate.answer n r m T) := by
  intro r T hr hw
  exact ⟨_, Direct.complement_inside r hr T hw⟩

#print axioms complement_at_double_width

-- End of template-rules/lean/complement_at_double_width.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_c90bc2c1
