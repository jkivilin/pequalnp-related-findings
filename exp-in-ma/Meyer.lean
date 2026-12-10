import Mathlib
import PEqualNP.Library.Universal.IM

/-!
# The local form of a run of the micro-instruction machine (the core of Meyer's collapse)

For the merged micro-instruction machine (`Library/Universal/IM`): a run of `T` steps that
ends halted with output `[1]` exists exactly when there is a certificate, a table indexed by
time giving the program counter, the state, and for every stack its height and the index of
its top symbol, that satisfies conditions each of which looks at a bounded number of table
entries, except one: after a pop, the new top is justified by a pointer to an earlier time
with the same height and top, together with the statement that the stack was never lower in
between. That statement is a universal quantifier over times, which a universal block can
carry. `meyer_core` is the equivalence.
-/

namespace SP83

open PEqualNP.Library.Universal

theorem ifp {c : Prop} [Decidable c] {β : Sort _} (a b : β) (h : c) : (if c then a else b) = a := by
  simp [h]
theorem ifn {c : Prop} [Decidable c] {β : Sort _} (a b : β) (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-- What an instruction does, read from the state and the top indices of the stacks: the next
program counter, the next state, and the stack action (`some (k, some s)`: push `s` on `k`;
`some (k, none)`: pop `k`). -/
def aex : Instr → ℕ → (ℕ → ℕ) → Option ℕ × ℕ × Option (ℕ × Option ℕ)
  | .push k tbl next, v, _ => (some next, v, some (k, some (tbl.getD v 0)))
  | .pop k tbl w next, v, ti => (some next, tbl.getD (v * w + ti k) 0, some (k, none))
  | .peek k tbl w next, v, ti => (some next, tbl.getD (v * w + ti k) 0, none)
  | .load tbl next, v, _ => (some next, tbl.getD v 0, none)
  | .branch tbl n1 n2, v, _ => (some (if tbl.getD v 0 ≠ 0 then n1 else n2), v, none)
  | .goto tbl, v, _ => (some (tbl.getD v 0), v, none)
  | .halt, v, _ => (none, v, none)

def astep (P : List Instr) (pc : Option ℕ) (v : ℕ) (ti : ℕ → ℕ) :
    Option ℕ × ℕ × Option (ℕ × Option ℕ) :=
  match pc with
  | none => (none, v, none)
  | some n =>
    match P[n]? with
    | none => (none, v, none)
    | some i => aex i v ti

def applyAct (act : Option (ℕ × Option ℕ)) (S : List (List ℕ)) : List (List ℕ) :=
  match act with
  | none => S
  | some (k, some s) => S.set k (s :: S.getD k [])
  | some (k, none) => S.set k (S.getD k []).tail

theorem exec_eq (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    exec i v S = ⟨(aex i v (fun k => topIndex (S.getD k []))).1,
      (aex i v (fun k => topIndex (S.getD k []))).2.1,
      applyAct (aex i v (fun k => topIndex (S.getD k []))).2.2 S⟩ := by
  cases i <;> rfl

theorem step_eq (P : List Instr) (c : Cfg) :
    step P c = ⟨(astep P c.pc c.state (fun k => topIndex (c.stk.getD k []))).1,
      (astep P c.pc c.state (fun k => topIndex (c.stk.getD k []))).2.1,
      applyAct (astep P c.pc c.state (fun k => topIndex (c.stk.getD k []))).2.2 c.stk⟩ := by
  obtain ⟨pc, v, S⟩ := c
  cases pc with
  | none => rfl
  | some n =>
    unfold step astep
    dsimp only
    cases P[n]? with
    | none => rfl
    | some i => exact exec_eq i v S

theorem getD_set (l : List (List ℕ)) (a : List ℕ) : ∀ (i j : ℕ),
    (l.set i a).getD j [] = if i = j ∧ i < l.length then a else l.getD j [] := by
  induction l with
  | nil => intro i j; simp
  | cons b l ih =>
    intro i j
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j => simp
    | succ i =>
      cases j with
      | zero => simp
      | succ j =>
        have := ih i j
        simp only [List.set_cons_succ, List.getD_cons_succ, List.length_cons,
          Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
        exact this

theorem act_len (act : Option (ℕ × Option ℕ)) (S : List (List ℕ)) :
    (applyAct act S).length = S.length := by
  unfold applyAct
  split <;> simp

/-- The real run. -/
def R (c : Code) (input : List ℕ) (t : ℕ) : Cfg := c.run input t
def stk (c : Code) (input : List ℕ) (k t : ℕ) : List ℕ := (R c input t).stk.getD k []
def actR (c : Code) (input : List ℕ) (t : ℕ) : Option ℕ × ℕ × Option (ℕ × Option ℕ) :=
  astep c.prog (R c input t).pc (R c input t).state (fun k => topIndex (stk c input k t))

theorem R_succ (c : Code) (input : List ℕ) (t : ℕ) :
    R c input (t + 1) = ⟨(actR c input t).1, (actR c input t).2.1,
      applyAct (actR c input t).2.2 (R c input t).stk⟩ := by
  unfold R Code.run
  rw [Function.iterate_succ_apply']
  exact step_eq _ _

theorem R_len (c : Code) (input : List ℕ) (t : ℕ) : (R c input t).stk.length = c.nstk := by
  induction t with
  | zero => simp [R, Code.run, Code.init]
  | succ t ih => rw [R_succ]; simp only [act_len]; exact ih

/-- The stack `k` after one step, by the action. -/
theorem stk_succ (c : Code) (input : List ℕ) (k t : ℕ) :
    stk c input k (t + 1) =
      match (actR c input t).2.2 with
      | none => stk c input k t
      | some (k0, some s) => if k0 = k ∧ k0 < c.nstk then s :: stk c input k t else stk c input k t
      | some (k0, none) =>
        if k0 = k ∧ k0 < c.nstk then (stk c input k t).tail else stk c input k t := by
  unfold stk
  rw [R_succ]
  simp only []
  unfold applyAct
  have hl := R_len c input t
  split
  · rfl
  · rename_i k0 s _
    rw [getD_set, hl]
    by_cases h : k0 = k ∧ k0 < c.nstk
    · obtain ⟨rfl, h2⟩ := h
      simp [h2]
    · simp [h]
  · rename_i k0 _
    rw [getD_set, hl]
    by_cases h : k0 = k ∧ k0 < c.nstk
    · obtain ⟨rfl, h2⟩ := h
      simp [h2]
    · simp [h]

theorem one_step (c : Code) (input : List ℕ) (k t : ℕ) :
    stk c input k (t + 1) = stk c input k t ∨
      stk c input k (t + 1) = (stk c input k t).tail ∨
      ∃ x, stk c input k (t + 1) = x :: stk c input k t := by
  rw [stk_succ]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

/-- The lowest `H` entries of a stack. -/
def bot (H : ℕ) (l : List ℕ) : List ℕ := l.drop (l.length - H)

theorem bot_full (l : List ℕ) : bot l.length l = l := by simp [bot]

theorem bot_step (H : ℕ) (S S' : List ℕ)
    (h : S' = S ∨ S' = S.tail ∨ ∃ x, S' = x :: S) (h1 : H ≤ S.length) (h2 : H ≤ S'.length) :
    bot H S' = bot H S := by
  rcases h with rfl | rfl | ⟨x, rfl⟩
  · rfl
  · cases S with
    | nil => rfl
    | cons y S =>
      unfold bot
      simp only [List.tail_cons, List.length_cons] at h2 ⊢
      rw [show S.length + 1 - H = (S.length - H) + 1 by omega, List.drop_succ_cons]
  · unfold bot
    rw [List.length_cons, show S.length + 1 - H = (S.length - H) + 1 by omega,
      List.drop_succ_cons]

theorem persist (c : Code) (input : List ℕ) (k H a : ℕ) : ∀ b, a ≤ b →
    (∀ u, a ≤ u → u ≤ b → H ≤ (stk c input k u).length) →
    bot H (stk c input k b) = bot H (stk c input k a) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; rfl
  | succ b hab ih =>
    intro h
    rw [bot_step H _ _ (one_step c input k b) (h b hab (Nat.le_succ b))
      (h (b + 1) (by omega) (Nat.le_refl _))]
    exact ih (fun u h1 h2 => h u h1 (by omega))

theorem height_succ_le (c : Code) (input : List ℕ) (k t : ℕ) :
    (stk c input k (t + 1)).length ≤ (stk c input k t).length + 1 := by
  rcases one_step c input k t with h | h | ⟨x, h⟩
  · rw [h]; omega
  · rw [h, List.length_tail]; omega
  · rw [h, List.length_cons]

/-- Where the top of a stack after a pop comes from: an earlier time with the same stack,
or the initial contents. -/
theorem origin (c : Code) (input : List ℕ) (k t : ℕ)
    (hpop : (stk c input k (t + 1)).length + 1 = (stk c input k t).length) :
    (∃ q, q ≤ t ∧ (stk c input k q).length = (stk c input k (t + 1)).length ∧
        stk c input k (t + 1) = stk c input k q ∧
        ∀ u, q ≤ u → u ≤ t → (stk c input k (t + 1)).length ≤ (stk c input k u).length) ∨
      ((∀ u, u ≤ t → (stk c input k (t + 1)).length ≤ (stk c input k u).length) ∧
        stk c input k (t + 1) = bot (stk c input k (t + 1)).length (stk c input k 0)) := by
  classical
  generalize hH : (stk c input k (t + 1)).length = H at hpop ⊢
  by_cases hex : ∃ u, u ≤ t ∧ (stk c input k u).length < H
  · left
    obtain ⟨u0, hu0, hlt0⟩ := hex
    have hP := Nat.findGreatest_spec (P := fun u => (stk c input k u).length < H) hu0 hlt0
    have hle := Nat.findGreatest_le (P := fun u => (stk c input k u).length < H) t
    have hgr : ∀ u, Nat.findGreatest (fun u => (stk c input k u).length < H) t < u → u ≤ t →
        ¬ (stk c input k u).length < H := fun u h1 h2 =>
      Nat.findGreatest_is_greatest (P := fun u => (stk c input k u).length < H) h1 h2
    generalize Nat.findGreatest (fun u => (stk c input k u).length < H) t = m at hP hle hgr
    have hmt : m < t := by
      rcases Nat.lt_or_ge m t with h | h
      · exact h
      · have : m = t := by omega
        rw [this] at hP
        omega
    have hq1 := hgr (m + 1) (by omega) (by omega)
    have hq2 := height_succ_le c input k m
    have hall : ∀ u, m + 1 ≤ u → u ≤ t + 1 → H ≤ (stk c input k u).length := by
      intro u h1 h2
      rcases Nat.lt_or_ge t u with h | h
      · have : u = t + 1 := by omega
        rw [this, hH]
      · have := hgr u (by omega) h
        omega
    have hp := persist c input k H (m + 1) (t + 1) (by omega) hall
    refine ⟨m + 1, by omega, by omega, ?_, fun u h1 h2 => hall u h1 (by omega)⟩
    have e1 : bot H (stk c input k (t + 1)) = stk c input k (t + 1) := by
      rw [← hH]; exact bot_full _
    have e2 : bot H (stk c input k (m + 1)) = stk c input k (m + 1) := by
      have : (stk c input k (m + 1)).length = H := by omega
      rw [← this]; exact bot_full _
    rw [e1, e2] at hp
    exact hp
  · right
    have hall : ∀ u, u ≤ t + 1 → H ≤ (stk c input k u).length := by
      intro u h2
      rcases Nat.lt_or_ge t u with h | h
      · have : u = t + 1 := by omega
        rw [this, hH]
      · by_contra hc
        exact hex ⟨u, h, by omega⟩
    refine ⟨fun u h => hall u (by omega), ?_⟩
    have hp := persist c input k H 0 (t + 1) (Nat.zero_le _) (fun u _ h2 => hall u h2)
    have e1 : bot H (stk c input k (t + 1)) = stk c input k (t + 1) := by
      rw [← hH]; exact bot_full _
    rw [e1] at hp
    exact hp

/-! ## Certificates -/

/-- A table over time: program counter, state, stack heights, top indices, and the pointer that
justifies the top after a pop (`none`: the initial contents). -/
structure Cert where
  pcF : ℕ → Option ℕ
  stF : ℕ → ℕ
  hF : ℕ → ℕ → ℕ
  tiF : ℕ → ℕ → ℕ
  qF : ℕ → Option ℕ

/-- The stack `k` of the initial configuration. -/
def stk0 (c : Code) (input : List ℕ) (k : ℕ) : List ℕ := (c.init input).stk.getD k []

/-- The top after the pop at time `t` on stack `k`. -/
def PopOK (c : Code) (input : List ℕ) (C : Cert) (t k : ℕ) : Prop :=
  (C.hF (t + 1) k = 0 ∧ C.tiF (t + 1) k = 0) ∨
    (0 < C.hF (t + 1) k ∧
      match C.qF t with
      | some q => q ≤ t ∧ C.hF q k = C.hF (t + 1) k ∧ C.tiF (t + 1) k = C.tiF q k ∧
          ∀ u, q ≤ u → u ≤ t → C.hF (t + 1) k ≤ C.hF u k
      | none => (∀ u, u ≤ t → C.hF (t + 1) k ≤ C.hF u k) ∧
          C.tiF (t + 1) k = topIndex (bot (C.hF (t + 1) k) (stk0 c input k)))

def Same (C : Cert) (t k : ℕ) : Prop :=
  C.hF (t + 1) k = C.hF t k ∧ C.tiF (t + 1) k = C.tiF t k

/-- Stack `k` at time `t + 1`, given the action of step `t`. -/
def StackOK (c : Code) (input : List ℕ) (C : Cert) (t k : ℕ) (act : Option (ℕ × Option ℕ)) :
    Prop :=
  match act with
  | none => Same C t k
  | some (k0, some s) =>
    if k0 = k ∧ k0 < c.nstk then C.hF (t + 1) k = C.hF t k + 1 ∧ C.tiF (t + 1) k = s + 1
    else Same C t k
  | some (k0, none) =>
    if k0 = k ∧ k0 < c.nstk then C.hF (t + 1) k = C.hF t k - 1 ∧ PopOK c input C t k
    else Same C t k

/-- The certificate describes an accepting run of `T` steps. -/
def Valid (c : Code) (input : List ℕ) (T : ℕ) (C : Cert) : Prop :=
  C.pcF 0 = some c.pc₀ ∧ C.stF 0 = c.state₀ ∧
  (∀ k, C.hF 0 k = (stk0 c input k).length ∧ C.tiF 0 k = topIndex (stk0 c input k)) ∧
  (∀ t, t < T →
    C.pcF (t + 1) = (astep c.prog (C.pcF t) (C.stF t) (C.tiF t)).1 ∧
    C.stF (t + 1) = (astep c.prog (C.pcF t) (C.stF t) (C.tiF t)).2.1 ∧
    ∀ k, StackOK c input C t k (astep c.prog (C.pcF t) (C.stF t) (C.tiF t)).2.2) ∧
  C.pcF T = none ∧ C.hF T c.kout = 1 ∧ C.tiF T c.kout = 2

/-- The certificate agrees with the real run at time `t`. -/
def Inv (c : Code) (input : List ℕ) (C : Cert) (t : ℕ) : Prop :=
  C.pcF t = (R c input t).pc ∧ C.stF t = (R c input t).state ∧
    ∀ k, C.hF t k = (stk c input k t).length ∧ C.tiF t k = topIndex (stk c input k t)

theorem stk_zero (c : Code) (input : List ℕ) (k : ℕ) : stk c input k 0 = stk0 c input k := rfl

theorem topIndex_eq_two (l : List ℕ) (h1 : l.length = 1) (h2 : topIndex l = 2) : l = [1] := by
  match l, h1 with
  | [a], _ =>
    have : a + 1 = 2 := h2
    have : a = 1 := by omega
    rw [this]

theorem valid_inv (c : Code) (input : List ℕ) (T : ℕ) (C : Cert) (hV : Valid c input T C) :
    ∀ t, t ≤ T → ∀ u, u ≤ t → Inv c input C u := by
  obtain ⟨h0pc, h0st, h0k, hstep, _⟩ := hV
  intro t
  induction t with
  | zero =>
    intro _ u hu
    have : u = 0 := by omega
    rw [this]
    exact ⟨h0pc, h0st, fun k => h0k k⟩
  | succ t ih =>
    intro ht u hu
    have ihh := ih (by omega)
    rcases Nat.lt_or_ge u (t + 1) with hlt | hge
    · exact ihh u (by omega)
    have hu' : u = t + 1 := by omega
    rw [hu']
    obtain ⟨ipc, ist, ik⟩ := ihh t (Nat.le_refl t)
    obtain ⟨s1, s2, s3⟩ := hstep t (by omega)
    have hti : C.tiF t = fun k => topIndex (stk c input k t) := funext (fun k => (ik k).2)
    have hact : astep c.prog (C.pcF t) (C.stF t) (C.tiF t) = actR c input t := by
      unfold actR
      rw [ipc, ist, hti]
    rw [hact] at s1 s2 s3
    have hR := R_succ c input t
    refine ⟨by rw [s1, hR], by rw [s2, hR], fun k => ?_⟩
    have hs := stk_succ c input k t
    have hk := s3 k
    unfold StackOK at hk
    generalize (actR c input t).2.2 = act at hs hk
    match act, hs, hk with
    | none, hs, hk =>
      simp only [] at hs
      rw [hs, hk.1, hk.2]
      exact ik k
    | some (k0, some s), hs, hk =>
      simp only [] at hs hk
      by_cases hc : k0 = k ∧ k0 < c.nstk
      · rw [ifp _ _ hc] at hs hk
        rw [hs, hk.1, hk.2, (ik k).1]
        exact ⟨rfl, rfl⟩
      · rw [ifn _ _ hc] at hs hk
        rw [hs, hk.1, hk.2]
        exact ik k
    | some (k0, none), hs, hk =>
      simp only [] at hs hk
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs hk
        rw [hs, hk.1, hk.2]
        exact ik k
      rw [ifp _ _ hc] at hs hk
      obtain ⟨hh, hpop⟩ := hk
      have hlen : C.hF (t + 1) k = (stk c input k (t + 1)).length := by
        rw [hh, hs, List.length_tail, (ik k).1]
      refine ⟨hlen, ?_⟩
      rcases hpop with ⟨hz, htz⟩ | ⟨hpos, hq⟩
      · rw [htz]
        have : stk c input k (t + 1) = [] := List.length_eq_zero_iff.mp (by omega)
        rw [this]
        rfl
      · have hreal : ∀ u, u ≤ t → C.hF u k = (stk c input k u).length :=
          fun u hu => ((ihh u hu).2.2 k).1
        have e1 : bot (C.hF (t + 1) k) (stk c input k (t + 1)) = stk c input k (t + 1) := by
          rw [hlen]; exact bot_full _
        cases hqv : C.qF t with
        | some q =>
          rw [hqv] at hq
          obtain ⟨hqt, hqh, hqti, hqall⟩ := hq
          have hp := persist c input k (C.hF (t + 1) k) q (t + 1) (by omega) (fun u h1 h2 => by
            rcases Nat.lt_or_ge t u with h | h
            · have : u = t + 1 := by omega
              rw [this, hlen]
            · rw [← hreal u h]
              exact hqall u h1 h)
          have e2 : bot (C.hF (t + 1) k) (stk c input k q) = stk c input k q := by
            rw [← hqh, hreal q hqt]; exact bot_full _
          rw [e1, e2] at hp
          rw [hqti, hp]
          exact ((ihh q hqt).2.2 k).2
        | none =>
          rw [hqv] at hq
          obtain ⟨hqall, hqti⟩ := hq
          have hp := persist c input k (C.hF (t + 1) k) 0 (t + 1) (Nat.zero_le _)
            (fun u _ h2 => by
              rcases Nat.lt_or_ge t u with h | h
              · have : u = t + 1 := by omega
                rw [this, hlen]
              · rw [← hreal u h]
                exact hqall u h)
          rw [e1, stk_zero] at hp
          rw [hqti, hp]

/-- `q` is a pointer for the pop at time `t`. -/
def PQ (c : Code) (input : List ℕ) (t q : ℕ) : Prop :=
  ∃ k, (actR c input t).2.2 = some (k, none) ∧ q ≤ t ∧
    (stk c input k q).length = (stk c input k (t + 1)).length ∧
    stk c input k (t + 1) = stk c input k q ∧
    ∀ u, q ≤ u → u ≤ t → (stk c input k (t + 1)).length ≤ (stk c input k u).length

open Classical in
/-- The pointer of the real run at a pop. -/
noncomputable def realQ (c : Code) (input : List ℕ) (t : ℕ) : Option ℕ :=
  if h : ∃ q, PQ c input t q then some (Classical.choose h) else none

/-- The certificate of the real run. -/
noncomputable def realC (c : Code) (input : List ℕ) : Cert where
  pcF t := (R c input t).pc
  stF t := (R c input t).state
  hF t k := (stk c input k t).length
  tiF t k := topIndex (stk c input k t)
  qF t := realQ c input t

theorem real_valid (c : Code) (input : List ℕ) (T : ℕ) (h : c.outputsWithin input T [1]) :
    Valid c input T (realC c input) := by
  refine ⟨rfl, rfl, fun k => ⟨rfl, rfl⟩, fun t _ => ?_, h.1, ?_, ?_⟩
  · have hR := R_succ c input t
    refine ⟨by show (R c input (t + 1)).pc = _; rw [hR]; rfl,
      by show (R c input (t + 1)).state = _; rw [hR]; rfl, fun k => ?_⟩
    show StackOK c input (realC c input) t k (actR c input t).2.2
    have hs := stk_succ c input k t
    unfold StackOK
    generalize hact : (actR c input t).2.2 = act at hs
    match act, hs, hact with
    | none, hs, _ =>
      simp only [] at hs
      exact ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl,
        by show topIndex (stk c input k (t + 1)) = _; rw [hs]; rfl⟩
    | some (k0, some s), hs, _ =>
      simp only [] at hs ⊢
      by_cases hc : k0 = k ∧ k0 < c.nstk
      · rw [ifp _ _ hc] at hs ⊢
        exact ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl,
          by show topIndex (stk c input k (t + 1)) = _; rw [hs]; rfl⟩
      · rw [ifn _ _ hc] at hs ⊢
        exact ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl,
          by show topIndex (stk c input k (t + 1)) = _; rw [hs]; rfl⟩
    | some (k0, none), hs, hact =>
      simp only [] at hs ⊢
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs ⊢
        exact ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl,
          by show topIndex (stk c input k (t + 1)) = _; rw [hs]; rfl⟩
      rw [ifp _ _ hc] at hs ⊢
      obtain ⟨rfl, _⟩ := hc
      refine ⟨by show (stk c input k0 (t + 1)).length = _; rw [hs, List.length_tail]; rfl, ?_⟩
      show (_ ∧ _) ∨ (0 < (stk c input k0 (t + 1)).length ∧ _)
      rcases Nat.eq_zero_or_pos (stk c input k0 (t + 1)).length with hz | hpos
      · left
        refine ⟨hz, ?_⟩
        show topIndex (stk c input k0 (t + 1)) = 0
        rw [List.length_eq_zero_iff.mp hz]
        rfl
      · right
        refine ⟨hpos, ?_⟩
        have hpl : (stk c input k0 (t + 1)).length + 1 = (stk c input k0 t).length := by
          rw [hs, List.length_tail] at hpos ⊢
          omega
        show match realQ c input t with
          | some q => q ≤ t ∧ (stk c input k0 q).length = (stk c input k0 (t + 1)).length ∧
              topIndex (stk c input k0 (t + 1)) = topIndex (stk c input k0 q) ∧
              ∀ u, q ≤ u → u ≤ t → (stk c input k0 (t + 1)).length ≤ (stk c input k0 u).length
          | none => (∀ u, u ≤ t → (stk c input k0 (t + 1)).length ≤ (stk c input k0 u).length) ∧
              topIndex (stk c input k0 (t + 1))
                = topIndex (bot (stk c input k0 (t + 1)).length (stk0 c input k0))
        by_cases hex : ∃ q, PQ c input t q
        · have hq : realQ c input t = some (Classical.choose hex) := by
            simp [realQ, hex]
          rw [hq]
          obtain ⟨k', hk', h1, h2, h3, h4⟩ := Classical.choose_spec hex
          have hkk : k' = k0 := by
            rw [hact] at hk'
            injection hk' with hk'
            injection hk' with hk'
            exact hk'.symm
          subst hkk
          exact ⟨h1, h2, by rw [h3], h4⟩
        · have hq : realQ c input t = none := by
            simp [realQ, hex]
          rw [hq]
          rcases origin c input k0 t hpl with ⟨q, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
          · exact absurd ⟨q, k0, hact, h1, h2, h3, h4⟩ hex
          · exact ⟨h1, by rw [← stk_zero, ← h2]⟩
  · show (stk c input c.kout T).length = 1
    have : stk c input c.kout T = [1] := h.2
    rw [this]; rfl
  · show topIndex (stk c input c.kout T) = 2
    have : stk c input c.kout T = [1] := h.2
    rw [this]; rfl

/-- The core of Meyer's collapse on the micro-instruction machine: an accepting run of `T`
steps exists exactly when a valid certificate does. -/
theorem meyer_core (c : Code) (input : List ℕ) (T : ℕ) :
    (∃ C : Cert, Valid c input T C) ↔ c.outputsWithin input T [1] := by
  constructor
  · rintro ⟨C, hV⟩
    obtain ⟨ipc, _, ik⟩ := valid_inv c input T C hV T (Nat.le_refl T) T (Nat.le_refl T)
    obtain ⟨_, _, _, _, f1, f2, f3⟩ := hV
    refine ⟨by show (R c input T).pc = none; rw [← ipc]; exact f1, ?_⟩
    show stk c input c.kout T = [1]
    exact topIndex_eq_two _ (by rw [← (ik c.kout).1]; exact f2) (by rw [← (ik c.kout).2]; exact f3)
  · intro h
    exact ⟨realC c input, real_valid c input T h⟩

/-! ## A certificate without pointers: the whole stack contents

The second form gives every entry of every stack at every time. All conditions are then
between times `t` and `t + 1` at one position, under a universal quantifier over the position.
This is the form meant for the second-level verifier: the certificate functions are read
directly off the configuration at time `t`. -/

/-- Entry `j` of a stack, counted from the bottom. -/
def el (S : List ℕ) (j : ℕ) : ℕ := S.reverse.getD j 0

theorem el_cons_lt (x : ℕ) (S : List ℕ) (j : ℕ) (h : j < S.length) : el (x :: S) j = el S j := by
  unfold el
  rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_reverse]; exact h)]

theorem el_cons_top (x : ℕ) (S : List ℕ) : el (x :: S) S.length = x := by
  unfold el
  rw [List.reverse_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_reverse]), List.length_reverse, Nat.sub_self]
  rfl

theorem el_tail (S : List ℕ) (j : ℕ) (h : j < S.length - 1) : el S.tail j = el S j := by
  cases S with
  | nil => rfl
  | cons y S =>
    rw [List.tail_cons]
    exact (el_cons_lt y S j (by simpa using h)).symm

theorem topIndex_el (S : List ℕ) :
    topIndex S = if S.length = 0 then 0 else el S (S.length - 1) + 1 := by
  cases S with
  | nil => rfl
  | cons a S =>
    rw [ifn _ _ (by simp)]
    show a + 1 = el (a :: S) (S.length + 1 - 1) + 1
    rw [Nat.add_sub_cancel, el_cons_top]

structure Cert2 where
  pcF : ℕ → Option ℕ
  stF : ℕ → ℕ
  hF : ℕ → ℕ → ℕ
  symF : ℕ → ℕ → ℕ → ℕ

/-- The top index of stack `k` at time `t`, read off the certificate. -/
def tiOf (C : Cert2) (t k : ℕ) : ℕ :=
  if C.hF t k = 0 then 0 else C.symF t k (C.hF t k - 1) + 1

/-- The entries below `m` of stack `k` do not change from `t` to `t + 1`. -/
def Keep (C : Cert2) (t k m : ℕ) : Prop := ∀ j, j < m → C.symF (t + 1) k j = C.symF t k j

def StackOK2 (c : Code) (C : Cert2) (t k : ℕ) (act : Option (ℕ × Option ℕ)) : Prop :=
  match act with
  | none => C.hF (t + 1) k = C.hF t k ∧ Keep C t k (C.hF t k)
  | some (k0, some s) =>
    if k0 = k ∧ k0 < c.nstk then
      C.hF (t + 1) k = C.hF t k + 1 ∧ C.symF (t + 1) k (C.hF t k) = s ∧ Keep C t k (C.hF t k)
    else C.hF (t + 1) k = C.hF t k ∧ Keep C t k (C.hF t k)
  | some (k0, none) =>
    if k0 = k ∧ k0 < c.nstk then C.hF (t + 1) k = C.hF t k - 1 ∧ Keep C t k (C.hF t k - 1)
    else C.hF (t + 1) k = C.hF t k ∧ Keep C t k (C.hF t k)

def Valid2 (c : Code) (input : List ℕ) (T : ℕ) (C : Cert2) : Prop :=
  C.pcF 0 = some c.pc₀ ∧ C.stF 0 = c.state₀ ∧
  (∀ k, C.hF 0 k = (stk0 c input k).length ∧
    ∀ j, j < (stk0 c input k).length → C.symF 0 k j = el (stk0 c input k) j) ∧
  (∀ t, t < T →
    C.pcF (t + 1) = (astep c.prog (C.pcF t) (C.stF t) (tiOf C t)).1 ∧
    C.stF (t + 1) = (astep c.prog (C.pcF t) (C.stF t) (tiOf C t)).2.1 ∧
    ∀ k, StackOK2 c C t k (astep c.prog (C.pcF t) (C.stF t) (tiOf C t)).2.2) ∧
  C.pcF T = none ∧ C.hF T c.kout = 1 ∧ C.symF T c.kout 0 = 1

def Inv2 (c : Code) (input : List ℕ) (C : Cert2) (t : ℕ) : Prop :=
  C.pcF t = (R c input t).pc ∧ C.stF t = (R c input t).state ∧
    ∀ k, C.hF t k = (stk c input k t).length ∧
      ∀ j, j < (stk c input k t).length → C.symF t k j = el (stk c input k t) j

theorem inv2_ti (c : Code) (input : List ℕ) (C : Cert2) (t : ℕ) (h : Inv2 c input C t) :
    tiOf C t = fun k => topIndex (stk c input k t) := by
  funext k
  obtain ⟨_, _, hk⟩ := h
  unfold tiOf
  rw [topIndex_el, (hk k).1]
  by_cases hz : (stk c input k t).length = 0
  · rw [ifp _ _ hz, ifp _ _ hz]
  · rw [ifn _ _ hz, ifn _ _ hz, (hk k).2 _ (by omega)]

theorem valid2_inv (c : Code) (input : List ℕ) (T : ℕ) (C : Cert2) (hV : Valid2 c input T C) :
    ∀ t, t ≤ T → Inv2 c input C t := by
  obtain ⟨h0pc, h0st, h0k, hstep, _⟩ := hV
  intro t
  induction t with
  | zero => intro _; exact ⟨h0pc, h0st, fun k => h0k k⟩
  | succ t ih =>
    intro ht
    have hI := ih (by omega)
    obtain ⟨ipc, ist, ik⟩ := hI
    obtain ⟨s1, s2, s3⟩ := hstep t (by omega)
    have hact : astep c.prog (C.pcF t) (C.stF t) (tiOf C t) = actR c input t := by
      unfold actR
      rw [ipc, ist, inv2_ti c input C t ⟨ipc, ist, ik⟩]
    rw [hact] at s1 s2 s3
    have hR := R_succ c input t
    refine ⟨by rw [s1, hR], by rw [s2, hR], fun k => ?_⟩
    have hs := stk_succ c input k t
    have hk := s3 k
    unfold StackOK2 at hk
    generalize (actR c input t).2.2 = act at hs hk
    have same : stk c input k (t + 1) = stk c input k t →
        C.hF (t + 1) k = C.hF t k ∧ Keep C t k (C.hF t k) →
        C.hF (t + 1) k = (stk c input k (t + 1)).length ∧
          ∀ j, j < (stk c input k (t + 1)).length →
            C.symF (t + 1) k j = el (stk c input k (t + 1)) j := by
      intro hs hk
      rw [hs, hk.1]
      refine ⟨(ik k).1, fun j hj => ?_⟩
      rw [hk.2 j (by rw [(ik k).1]; exact hj)]
      exact (ik k).2 j hj
    match act, hs, hk with
    | none, hs, hk => exact same hs hk
    | some (k0, some s), hs, hk =>
      simp only [] at hs hk
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs hk
        exact same hs hk
      rw [ifp _ _ hc] at hs hk
      obtain ⟨hh, hsym, hkeep⟩ := hk
      rw [hs, hh, (ik k).1]
      refine ⟨rfl, fun j hj => ?_⟩
      rw [List.length_cons] at hj
      rcases Nat.lt_or_ge j (stk c input k t).length with hlt | hge
      · rw [el_cons_lt s _ j hlt, hkeep j (by rw [(ik k).1]; exact hlt)]
        exact (ik k).2 j hlt
      · have : j = (stk c input k t).length := by omega
        rw [this, el_cons_top, ← (ik k).1]
        exact hsym
    | some (k0, none), hs, hk =>
      simp only [] at hs hk
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs hk
        exact same hs hk
      rw [ifp _ _ hc] at hs hk
      obtain ⟨hh, hkeep⟩ := hk
      rw [hs, hh, (ik k).1, List.length_tail]
      refine ⟨rfl, fun j hj => ?_⟩
      rw [el_tail _ j hj, hkeep j (by rw [(ik k).1]; exact hj)]
      exact (ik k).2 j (by omega)

/-- The certificate of the real run. -/
def realC2 (c : Code) (input : List ℕ) : Cert2 where
  pcF t := (R c input t).pc
  stF t := (R c input t).state
  hF t k := (stk c input k t).length
  symF t k j := el (stk c input k t) j

theorem real_inv2 (c : Code) (input : List ℕ) (t : ℕ) : Inv2 c input (realC2 c input) t :=
  ⟨rfl, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

theorem real_valid2 (c : Code) (input : List ℕ) (T : ℕ) (h : c.outputsWithin input T [1]) :
    Valid2 c input T (realC2 c input) := by
  have hout : stk c input c.kout T = [1] := h.2
  refine ⟨rfl, rfl, fun k => ⟨rfl, fun _ _ => rfl⟩, fun t _ => ?_, h.1, ?_, ?_⟩
  · have hact : astep c.prog ((realC2 c input).pcF t) ((realC2 c input).stF t)
        (tiOf (realC2 c input) t) = actR c input t := by
      unfold actR
      rw [inv2_ti c input _ t (real_inv2 c input t)]
      rfl
    rw [hact]
    have hR := R_succ c input t
    refine ⟨by show (R c input (t + 1)).pc = _; rw [hR],
      by show (R c input (t + 1)).state = _; rw [hR], fun k => ?_⟩
    have hs := stk_succ c input k t
    unfold StackOK2
    generalize (actR c input t).2.2 = act at hs
    have same : stk c input k (t + 1) = stk c input k t →
        (realC2 c input).hF (t + 1) k = (realC2 c input).hF t k ∧
          Keep (realC2 c input) t k ((realC2 c input).hF t k) := by
      intro hs
      refine ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl, fun j _ => ?_⟩
      show el (stk c input k (t + 1)) j = _
      rw [hs]; rfl
    match act, hs with
    | none, hs => exact same hs
    | some (k0, some s), hs =>
      simp only [] at hs ⊢
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs ⊢
        exact same hs
      rw [ifp _ _ hc] at hs ⊢
      refine ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl, ?_, fun j hj => ?_⟩
      · show el (stk c input k (t + 1)) (stk c input k t).length = s
        rw [hs, el_cons_top]
      · show el (stk c input k (t + 1)) j = el (stk c input k t) j
        rw [hs, el_cons_lt s _ j hj]
    | some (k0, none), hs =>
      simp only [] at hs ⊢
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs ⊢
        exact same hs
      rw [ifp _ _ hc] at hs ⊢
      refine ⟨by show (stk c input k (t + 1)).length = _; rw [hs, List.length_tail]; rfl,
        fun j hj => ?_⟩
      show el (stk c input k (t + 1)) j = el (stk c input k t) j
      rw [hs, el_tail _ j hj]
  · show (stk c input c.kout T).length = 1
    rw [hout]; rfl
  · show el (stk c input c.kout T) 0 = 1
    rw [hout]; rfl

/-- The pointer-free core: an accepting run of `T` steps exists exactly when a valid
certificate of the second form does. -/
theorem meyer_core2 (c : Code) (input : List ℕ) (T : ℕ) :
    (∃ C : Cert2, Valid2 c input T C) ↔ c.outputsWithin input T [1] := by
  constructor
  · rintro ⟨C, hV⟩
    obtain ⟨ipc, _, ik⟩ := valid2_inv c input T C hV T (Nat.le_refl T)
    obtain ⟨_, _, _, _, f1, f2, f3⟩ := hV
    refine ⟨by show (R c input T).pc = none; rw [← ipc]; exact f1, ?_⟩
    show stk c input c.kout T = [1]
    have hl : (stk c input c.kout T).length = 1 := by rw [← (ik c.kout).1]; exact f2
    have he := (ik c.kout).2 0 (by omega)
    rw [f3] at he
    match hS : stk c input c.kout T, hl with
    | [a], _ =>
      rw [hS] at he
      have : a = 1 := he.symm
      rw [this]
  · intro h
    exact ⟨realC2 c input, real_valid2 c input T h⟩

/-! ## Binary words -/

/-- The number of a word, least significant bit first. -/
def num : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * num w

/-- The `W` low bits of a number. -/
def binW : ℕ → ℕ → List Bool
  | 0, _ => []
  | W + 1, n => decide (n % 2 = 1) :: binW W (n / 2)

theorem binW_length : ∀ (W n : ℕ), (binW W n).length = W
  | 0, _ => rfl
  | W + 1, n => by rw [binW, List.length_cons, binW_length W]

theorem num_lt : ∀ w : List Bool, num w < 2 ^ w.length
  | [] => by simp [num]
  | b :: w => by
    have := num_lt w
    rw [num, List.length_cons, pow_succ]
    split <;> omega

theorem num_binW : ∀ (W n : ℕ), n < 2 ^ W → num (binW W n) = n
  | 0, n, h => by
    rw [pow_zero] at h
    show 0 = n
    omega
  | W + 1, n, h => by
    rw [pow_succ] at h
    rw [binW, num, num_binW W (n / 2) (by omega)]
    by_cases hp : n % 2 = 1
    · simp only [hp, decide_true, ite_true]; omega
    · simp only [hp, decide_false]; simp; omega

theorem binW_num : ∀ w : List Bool, binW w.length (num w) = w
  | [] => rfl
  | b :: w => by
    rw [List.length_cons, binW, num]
    cases b
    · have h1 : (0 + 2 * num w) % 2 = 0 := by omega
      have h2 : (0 + 2 * num w) / 2 = num w := by omega
      simp only [Bool.false_eq_true, ite_false, h1, h2, binW_num w]
      simp
    · have h1 : (1 + 2 * num w) % 2 = 1 := by omega
      have h2 : (1 + 2 * num w) / 2 = num w := by omega
      simp only [ite_true, h1, h2, binW_num w]
      simp

theorem num_inj (a b : List Bool) (hl : a.length = b.length) (h : num a = num b) : a = b := by
  rw [← binW_num a, ← binW_num b, hl, h]

def succW : List Bool → List Bool
  | [] => []
  | false :: w => true :: w
  | true :: w => false :: succW w

def predW : List Bool → List Bool
  | [] => []
  | true :: w => false :: w
  | false :: w => true :: predW w

theorem succW_length : ∀ w : List Bool, (succW w).length = w.length
  | [] => rfl
  | false :: w => rfl
  | true :: w => by rw [succW, List.length_cons, List.length_cons, succW_length w]

theorem predW_length : ∀ w : List Bool, (predW w).length = w.length
  | [] => rfl
  | true :: w => rfl
  | false :: w => by rw [predW, List.length_cons, List.length_cons, predW_length w]

theorem num_succW : ∀ w : List Bool, num (succW w) ≠ 0 → num (succW w) = num w + 1
  | [], h => absurd rfl h
  | false :: w, _ => by simp [succW, num]; omega
  | true :: w, h => by
    have h' : num (succW w) ≠ 0 := by
      intro h0
      apply h
      simp [succW, num, h0]
    have := num_succW w h'
    simp only [succW, num, Bool.false_eq_true, ite_false, ite_true, this]
    omega

theorem num_predW : ∀ w : List Bool, num w ≠ 0 → num (predW w) + 1 = num w
  | [], h => absurd rfl h
  | true :: w, _ => by simp [predW, num]; omega
  | false :: w, h => by
    have h' : num w ≠ 0 := by
      intro h0
      apply h
      simp [num, h0]
    have := num_predW w h'
    simp only [predW, num, Bool.false_eq_true, ite_false, ite_true]
    omega

/-- The predecessor, zero staying zero. -/
def pred0 (w : List Bool) : List Bool := if num w = 0 then w else predW w

theorem pred0_length (w : List Bool) : (pred0 w).length = w.length := by
  unfold pred0
  split
  · rfl
  · exact predW_length w

theorem num_pred0 (w : List Bool) : num (pred0 w) = num w - 1 := by
  unfold pred0
  split
  · rename_i h; rw [h]
  · rename_i h
    have := num_predW w h
    omega

/-! ## A certificate read off a bit oracle

`β f t k j i` is bit `i` of field `f` at the time word `t`, stack `k`, position word `j`.
Fields: 0 the program counter plus one (0 for halted), 1 the state, 2 the height of the stack
(a word of `W2` bits), 3 the stack entry. Fields 0, 1, 3 are small: their value is the number
of true bits among the first `Bc`. -/

def sv (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Bc f : ℕ) (t : List Bool) (k : ℕ)
    (j : List Bool) : ℕ :=
  ((List.range Bc).filter (fun i => β f t k j i)).length

def wv (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 f : ℕ) (t : List Bool) (k : ℕ) :
    List Bool :=
  (List.range W2).map (fun i => β f t k [] i)

def decPc : ℕ → Option ℕ
  | 0 => none
  | m + 1 => some m

def encPc : Option ℕ → ℕ
  | none => 0
  | some m => m + 1

theorem decPc_encPc (p : Option ℕ) : decPc (encPc p) = p := by cases p <;> rfl

/-- The certificate the oracle stands for. -/
def certOf (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W W2 Bc nstk : ℕ) : Cert2 where
  pcF t := decPc (sv β Bc 0 (binW W t) 0 [])
  stF t := sv β Bc 1 (binW W t) 0 []
  hF t k := if k < nstk then num (wv β W2 2 (binW W t) k) else 0
  symF t k j := if k < nstk then sv β Bc 3 (binW W t) k (binW W2 j) else 0

/-- The top index of stack `k` at the time word `t`, read off the oracle. -/
def tiW (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc nstk : ℕ) (t : List Bool)
    (k : ℕ) : ℕ :=
  if k < nstk then
    (if num (wv β W2 2 t k) = 0 then 0 else sv β Bc 3 t k (pred0 (wv β W2 2 t k)) + 1)
  else 0

/-- The check at time zero, with one position `u` of the input stack. -/
def ChkInit (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (W W2 Bc : ℕ) (u : ℕ) : Prop :=
  sv β Bc 0 (binW W 0) 0 [] = c.pc₀ + 1 ∧ sv β Bc 1 (binW W 0) 0 [] = c.state₀ ∧
    ∀ k, k < c.nstk →
      if k = c.kin then wv β W2 2 (binW W 0) k = binW W2 input.length ∧
        (u < input.length → sv β Bc 3 (binW W 0) k (binW W2 u) = el input u)
      else wv β W2 2 (binW W 0) k = binW W2 0

/-- The check of the step from the time word `t`, at one position word `j`. -/
def ChkStep (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool) : Prop :=
  num (succW t) ≠ 0 →
    sv β Bc 0 (succW t) 0 [] = encPc (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
      (tiW β W2 Bc c.nstk t)).1 ∧
    sv β Bc 1 (succW t) 0 [] = (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
      (tiW β W2 Bc c.nstk t)).2.1 ∧
    ∀ k, k < c.nstk →
      match (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
        (tiW β W2 Bc c.nstk t)).2.2 with
      | none => wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j
      | some (k0, some s) =>
        if k0 = k then
          wv β W2 2 (succW t) k = succW (wv β W2 2 t k) ∧ num (wv β W2 2 (succW t) k) ≠ 0 ∧
            (j = wv β W2 2 t k → sv β Bc 3 (succW t) k j = s) ∧
            (j ≠ wv β W2 2 t k → sv β Bc 3 (succW t) k j = sv β Bc 3 t k j)
        else wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j
      | some (k0, none) =>
        if k0 = k then
          wv β W2 2 (succW t) k = pred0 (wv β W2 2 t k) ∧
            (j ≠ pred0 (wv β W2 2 t k) → sv β Bc 3 (succW t) k j = sv β Bc 3 t k j)
        else wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j

/-- The check at the last time. -/
def ChkFinal (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W W2 Bc : ℕ) : Prop :=
  sv β Bc 0 (binW W (2 ^ W - 1)) 0 [] = 0 ∧ c.kout < c.nstk ∧
    wv β W2 2 (binW W (2 ^ W - 1)) c.kout = binW W2 1 ∧
    sv β Bc 3 (binW W (2 ^ W - 1)) c.kout (binW W2 0) = 1

theorem wv_length (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 f : ℕ) (t : List Bool)
    (k : ℕ) : (wv β W2 f t k).length = W2 := by
  unfold wv; rw [List.length_map, List.length_range]

theorem stk0_eq (c : Code) (input : List ℕ) (k : ℕ) :
    stk0 c input k = if c.kin = k ∧ c.kin < c.nstk then input else [] := by
  unfold stk0 Code.init
  simp only []
  rw [getD_set, List.length_replicate]
  split
  · rfl
  · rw [List.getD_eq_getElem?_getD]
    by_cases h : k < c.nstk
    · simp [h]
    · simp [h]

/-- Soundness of the check: if all checks pass, the oracle's certificate is valid. -/
theorem chk_sound (c : Code) (input : List ℕ)
    (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W W2 Bc : ℕ) (hW2 : 1 ≤ W2)
    (hin : input.length < 2 ^ W2)
    (hall : ∀ (t j : List Bool) (u : ℕ), t.length = W → j.length = W2 →
      ChkInit c input β W W2 Bc u ∧ ChkStep c β W2 Bc t j ∧ ChkFinal c β W W2 Bc) :
    Valid2 c input (2 ^ W - 1) (certOf β W W2 Bc c.nstk) := by
  have hI : ∀ u, ChkInit c input β W W2 Bc u := fun u =>
    (hall (binW W 0) (binW W2 0) u (binW_length _ _) (binW_length _ _)).1
  have hF : ChkFinal c β W W2 Bc :=
    (hall (binW W 0) (binW W2 0) 0 (binW_length _ _) (binW_length _ _)).2.2
  have hpos : 0 < 2 ^ W := Nat.pow_pos (by norm_num)
  have h2pos : 1 < 2 ^ W2 := Nat.one_lt_two_pow (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show decPc (sv β Bc 0 (binW W 0) 0 []) = _
    rw [(hI 0).1]; rfl
  · exact (hI 0).2.1
  · intro k
    rw [stk0_eq]
    show (if k < c.nstk then num (wv β W2 2 (binW W 0) k) else 0) = _ ∧ ∀ j, _ →
      (if k < c.nstk then sv β Bc 3 (binW W 0) k (binW W2 j) else 0) = _
    by_cases hk : k < c.nstk
    · rw [ifp _ _ hk]
      have h3 := (hI 0).2.2 k hk
      by_cases hkin : k = c.kin
      · rw [ifp _ _ hkin] at h3
        rw [ifp _ _ (show c.kin = k ∧ c.kin < c.nstk from ⟨hkin.symm, hkin ▸ hk⟩), h3.1,
          num_binW _ _ hin]
        refine ⟨rfl, fun j hj => ?_⟩
        rw [ifp _ _ hk]
        have h4 := (hI j).2.2 k hk
        rw [ifp _ _ hkin] at h4
        exact h4.2 hj
      · rw [ifn _ _ hkin] at h3
        rw [ifn _ _ (show ¬ (c.kin = k ∧ c.kin < c.nstk) from fun h => hkin h.1.symm), h3,
          num_binW _ _ (by omega)]
        exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · rw [ifn _ _ hk, ifn _ _ (show ¬ (c.kin = k ∧ c.kin < c.nstk) from fun h => hk (h.1 ▸ h.2))]
      exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · intro t ht
    have hnt : num (binW W t) = t := num_binW W t (by omega)
    have hsn : num (succW (binW W t)) ≠ 0 := by
      intro h0
      have e : succW (binW W t) = binW W 0 :=
        num_inj _ _ (by rw [succW_length, binW_length, binW_length])
          (by rw [h0, num_binW W 0 hpos])
      -- the successor of a word that is not all ones is not zero
      have key : ∀ w : List Bool, num (succW w) = 0 → num w + 1 = 2 ^ w.length := by
        intro w
        induction w with
        | nil => intro _; rfl
        | cons b w ih =>
          cases b
          · intro h; simp [succW, num] at h
          · intro h
            have h' : num (succW w) = 0 := by
              simp only [succW, num, Bool.false_eq_true, ite_false] at h; omega
            have := ih h'
            simp only [num, ite_true, List.length_cons, pow_succ]
            omega
      have := key (binW W t) h0
      rw [hnt, binW_length] at this
      omega
    have hst : succW (binW W t) = binW W (t + 1) := by
      have h1 := num_succW _ hsn
      rw [hnt] at h1
      have h2 := binW_num (succW (binW W t))
      rw [succW_length, binW_length, h1] at h2
      exact h2.symm
    have hti : tiOf (certOf β W W2 Bc c.nstk) t = tiW β W2 Bc c.nstk (binW W t) := by
      funext k
      unfold tiOf tiW
      show (if (if k < c.nstk then num (wv β W2 2 (binW W t) k) else 0) = 0 then 0
        else (if k < c.nstk then sv β Bc 3 (binW W t) k
          (binW W2 ((if k < c.nstk then num (wv β W2 2 (binW W t) k) else 0) - 1)) else 0) + 1) = _
      by_cases hk : k < c.nstk
      · rw [ifp _ _ hk, ifp _ _ hk, ifp _ _ hk]
        have e : binW W2 (num (wv β W2 2 (binW W t) k) - 1) = pred0 (wv β W2 2 (binW W t) k) := by
          have h2 := binW_num (pred0 (wv β W2 2 (binW W t) k))
          rw [pred0_length, wv_length, num_pred0] at h2
          exact h2
        rw [e]
      · simp [hk]
    have hstep : ∀ j : List Bool, j.length = W2 → ChkStep c β W2 Bc (binW W t) j := fun j hj =>
      (hall (binW W t) j 0 (binW_length _ _) hj).2.1
    have h0 := hstep (binW W2 0) (binW_length _ _) hsn
    rw [hst] at h0
    refine ⟨?_, ?_, fun k => ?_⟩
    · show decPc (sv β Bc 0 (binW W (t + 1)) 0 []) = _
      rw [h0.1, decPc_encPc, hti]
      rfl
    · show sv β Bc 1 (binW W (t + 1)) 0 [] = _
      rw [h0.2.1, hti]
      rfl
    · rw [hti]
      show StackOK2 c (certOf β W W2 Bc c.nstk) t k
        (astep c.prog (decPc (sv β Bc 0 (binW W t) 0 [])) (sv β Bc 1 (binW W t) 0 [])
          (tiW β W2 Bc c.nstk (binW W t))).2.2
      have hk3 : ∀ j : List Bool, j.length = W2 → k < c.nstk → _ := fun j hj hk => by
        have := (hstep j hj hsn).2.2 k hk
        rw [hst] at this
        exact this
      generalize (astep c.prog (decPc (sv β Bc 0 (binW W t) 0 [])) (sv β Bc 1 (binW W t) 0 [])
        (tiW β W2 Bc c.nstk (binW W t))).2.2 = act at hk3
      unfold StackOK2
      by_cases hk : k < c.nstk
      swap
      · have hh : ∀ t', (certOf β W W2 Bc c.nstk).hF t' k = 0 := fun t' => by
          show (if k < c.nstk then _ else 0) = 0
          rw [ifn _ _ hk]
        have hs' : ∀ t' j, (certOf β W W2 Bc c.nstk).symF t' k j = 0 := fun t' j => by
          show (if k < c.nstk then _ else 0) = 0
          rw [ifn _ _ hk]
        have same : (certOf β W W2 Bc c.nstk).hF (t + 1) k = (certOf β W W2 Bc c.nstk).hF t k ∧
            Keep (certOf β W W2 Bc c.nstk) t k ((certOf β W W2 Bc c.nstk).hF t k) :=
          ⟨by rw [hh, hh], fun j _ => by rw [hs', hs']⟩
        match act with
        | none => exact same
        | some (k0, some s) =>
          simp only []
          rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hk (h.1 ▸ h.2))]
          exact same
        | some (k0, none) =>
          simp only []
          rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hk (h.1 ▸ h.2))]
          exact same
      have eh : ∀ t', (certOf β W W2 Bc c.nstk).hF t' k = num (wv β W2 2 (binW W t') k) :=
        fun t' => by
          show (if k < c.nstk then _ else 0) = _
          rw [ifp _ _ hk]
      have es : ∀ t' j, (certOf β W W2 Bc c.nstk).symF t' k j
          = sv β Bc 3 (binW W t') k (binW W2 j) := fun t' j => by
        show (if k < c.nstk then _ else 0) = _
        rw [ifp _ _ hk]
      have hlt : num (wv β W2 2 (binW W t) k) < 2 ^ W2 := by
        have := num_lt (wv β W2 2 (binW W t) k)
        rw [wv_length] at this
        exact this
      have same : (∀ j : List Bool, j.length = W2 →
          wv β W2 2 (binW W (t + 1)) k = wv β W2 2 (binW W t) k ∧
            sv β Bc 3 (binW W (t + 1)) k j = sv β Bc 3 (binW W t) k j) →
          (certOf β W W2 Bc c.nstk).hF (t + 1) k = (certOf β W W2 Bc c.nstk).hF t k ∧
            Keep (certOf β W W2 Bc c.nstk) t k ((certOf β W W2 Bc c.nstk).hF t k) := by
        intro h
        refine ⟨by rw [eh, eh, (h (binW W2 0) (binW_length _ _)).1], fun j _ => ?_⟩
        rw [es, es]
        exact (h _ (binW_length _ _)).2
      match act, hk3 with
      | none, hk3 => exact same (fun j hj => hk3 j hj hk)
      | some (k0, some s), hk3 =>
        simp only [] at hk3 ⊢
        by_cases hkk : k0 = k
        swap
        · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)]
          exact same (fun j hj => by
            have := hk3 j hj hk
            rw [ifn _ _ hkk] at this
            exact this)
        rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)]
        have hc : ∀ j : List Bool, j.length = W2 → _ := fun j hj => by
          have := hk3 j hj hk
          rw [ifp _ _ hkk] at this
          exact this
        have h1 := hc (binW W2 0) (binW_length _ _)
        have hnum : num (wv β W2 2 (binW W (t + 1)) k) = num (wv β W2 2 (binW W t) k) + 1 := by
          have := num_succW (wv β W2 2 (binW W t) k) (by rw [← h1.1]; exact h1.2.1)
          rw [h1.1]
          exact this
        refine ⟨by rw [eh, eh, hnum], ?_, fun j hj => ?_⟩
        · rw [es, eh]
          have hw := binW_num (wv β W2 2 (binW W t) k)
          rw [wv_length] at hw
          rw [hw]
          exact (hc _ (wv_length _ _ _ _ _)).2.2.1 rfl
        · rw [es, es]
          rw [eh] at hj
          refine (hc _ (binW_length _ _)).2.2.2 (fun he => ?_)
          have := congrArg num he
          rw [num_binW _ _ (by omega)] at this
          omega
      | some (k0, none), hk3 =>
        simp only [] at hk3 ⊢
        by_cases hkk : k0 = k
        swap
        · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)]
          exact same (fun j hj => by
            have := hk3 j hj hk
            rw [ifn _ _ hkk] at this
            exact this)
        rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)]
        have hc : ∀ j : List Bool, j.length = W2 → _ := fun j hj => by
          have := hk3 j hj hk
          rw [ifp _ _ hkk] at this
          exact this
        have h1 := hc (binW W2 0) (binW_length _ _)
        refine ⟨by rw [eh, eh, h1.1, num_pred0], fun j hj => ?_⟩
        rw [es, es]
        rw [eh] at hj
        refine (hc _ (binW_length _ _)).2 (fun he => ?_)
        have := congrArg num he
        rw [num_binW _ _ (by omega), num_pred0] at this
        omega
  · show decPc (sv β Bc 0 (binW W (2 ^ W - 1)) 0 []) = none
    rw [hF.1]; rfl
  · show (if c.kout < c.nstk then num (wv β W2 2 (binW W (2 ^ W - 1)) c.kout) else 0) = 1
    rw [ifp _ _ hF.2.1, hF.2.2.1, num_binW _ _ h2pos]
  · show (if c.kout < c.nstk then sv β Bc 3 (binW W (2 ^ W - 1)) c.kout (binW W2 0) else 0) = 1
    rw [ifp _ _ hF.2.1]
    exact hF.2.2.2

/-! ## Completeness of the check: the oracle of the real run -/

/-- The oracle of a certificate. -/
def βof (C : Cert2) (W2 : ℕ) : ℕ → List Bool → ℕ → List Bool → ℕ → Bool
  | 0, t, _, _, i => decide (i < encPc (C.pcF (num t)))
  | 1, t, _, _, i => decide (i < C.stF (num t))
  | 2, t, k, _, i => (binW W2 (C.hF (num t) k)).getD i false
  | _ + 3, t, k, j, i => decide (i < C.symF (num t) k (num j))

theorem count_lt (v : ℕ) : ∀ B : ℕ,
    ((List.range B).filter (fun i => decide (i < v))).length = min v B := by
  intro B
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : B < v
    · simp [h]; omega
    · simp [h]; omega

theorem map_getD_range (w : List Bool) :
    (List.range w.length).map (fun i => w.getD i false) = w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2

theorem sv_pc (C : Cert2) (W2 Bc : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) :
    sv (βof C W2) Bc 0 t k j = min (encPc (C.pcF (num t))) Bc := count_lt _ _
theorem sv_st (C : Cert2) (W2 Bc : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) :
    sv (βof C W2) Bc 1 t k j = min (C.stF (num t)) Bc := count_lt _ _
theorem sv_sym (C : Cert2) (W2 Bc : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) :
    sv (βof C W2) Bc 3 t k j = min (C.symF (num t) k (num j)) Bc := count_lt _ _
theorem wv_h (C : Cert2) (W2 : ℕ) (t : List Bool) (k : ℕ) :
    wv (βof C W2) W2 2 t k = binW W2 (C.hF (num t) k) := by
  have := map_getD_range (binW W2 (C.hF (num t) k))
  rw [binW_length] at this
  exact this

theorem num_succW' : ∀ w : List Bool, num w + 1 < 2 ^ w.length → num (succW w) = num w + 1
  | [], h => by simp [num] at h
  | false :: w, _ => by simp [succW, num]; omega
  | true :: w, h => by
    have h' : num w + 1 < 2 ^ w.length := by
      simp only [num, ite_true, List.length_cons, pow_succ] at h
      omega
    have := num_succW' w h'
    simp only [succW, num, Bool.false_eq_true, ite_false, ite_true, this]
    omega

theorem succW_binW (W2 h : ℕ) (hh : h + 1 < 2 ^ W2) : succW (binW W2 h) = binW W2 (h + 1) := by
  apply num_inj
  · rw [succW_length, binW_length, binW_length]
  · have h1 : num (binW W2 h) = h := num_binW _ _ (by omega)
    rw [num_succW' _ (by rw [h1, binW_length]; exact hh), h1, num_binW _ _ hh]

theorem pred0_binW (W2 h : ℕ) (hh : h < 2 ^ W2) : pred0 (binW W2 h) = binW W2 (h - 1) := by
  apply num_inj
  · rw [pred0_length, binW_length, binW_length]
  · rw [num_pred0, num_binW _ _ hh, num_binW _ _ (by omega)]

theorem el_ge (S : List ℕ) (j : ℕ) (h : S.length ≤ j) : el S j = 0 := by
  unfold el
  exact List.getD_eq_default _ _ (by rw [List.length_reverse]; exact h)

theorem stk_out (c : Code) (input : List ℕ) (k t : ℕ) (hk : ¬ k < c.nstk) : stk c input k t = [] := by
  unfold stk
  exact List.getD_eq_default _ _ (by rw [R_len]; omega)

/-- Completeness of the check: the oracle of the real run passes every check, when the small
values are at most `Bc` and the heights fit `W2` bits. -/
theorem chk_complete (c : Code) (input : List ℕ) (W W2 Bc : ℕ)
    (hpc : ∀ t, encPc (R c input t).pc ≤ Bc) (hst : ∀ t, (R c input t).state ≤ Bc)
    (hsy : ∀ t k j, el (stk c input k t) j ≤ Bc)
    (hh : ∀ t k, t < 2 ^ W → (stk c input k t).length + 1 < 2 ^ W2)
    (hout : c.outputsWithin input (2 ^ W - 1) [1])
    (t j : List Bool) (u : ℕ) (ht : t.length = W) (hj : j.length = W2) :
    ChkInit c input (βof (realC2 c input) W2) W W2 Bc u ∧
      ChkStep c (βof (realC2 c input) W2) W2 Bc t j ∧
      ChkFinal c (βof (realC2 c input) W2) W W2 Bc := by
  have hpos : 0 < 2 ^ W := Nat.pow_pos (by norm_num)
  have e0 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool),
      sv (βof (realC2 c input) W2) Bc 0 t' k' j' = encPc (R c input (num t')).pc := fun t' k' j' => by
    rw [sv_pc]; exact Nat.min_eq_left (hpc _)
  have e1 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool),
      sv (βof (realC2 c input) W2) Bc 1 t' k' j' = (R c input (num t')).state := fun t' k' j' => by
    rw [sv_st]; exact Nat.min_eq_left (hst _)
  have e3 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool),
      sv (βof (realC2 c input) W2) Bc 3 t' k' j' = el (stk c input k' (num t')) (num j') :=
    fun t' k' j' => by
      rw [sv_sym]; exact Nat.min_eq_left (hsy _ _ _)
  have e2 : ∀ (t' : List Bool) (k' : ℕ),
      wv (βof (realC2 c input) W2) W2 2 t' k' = binW W2 (stk c input k' (num t')).length :=
    fun t' k' => wv_h _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · -- the initial row
    have hz : num (binW W 0) = 0 := num_binW W 0 hpos
    refine ⟨by rw [e0, hz]; rfl, by rw [e1, hz]; rfl, fun k hk => ?_⟩
    have hs0 : stk c input k (num (binW W 0)) = stk0 c input k := by rw [hz]; rfl
    by_cases hkin : k = c.kin
    · rw [ifp _ _ hkin]
      have hst0 : stk0 c input k = input := by
        rw [stk0_eq, ifp _ _ (show c.kin = k ∧ c.kin < c.nstk from ⟨hkin.symm, hkin ▸ hk⟩)]
      have hinl : input.length + 1 < 2 ^ W2 := by
        have := hh 0 k hpos
        rw [stk_zero, hst0] at this
        exact this
      refine ⟨by rw [e2, hs0, hst0], fun hu => ?_⟩
      rw [e3, hs0, hst0, num_binW _ _ (by omega)]
    · rw [ifn _ _ hkin]
      have hst0 : stk0 c input k = [] := by
        rw [stk0_eq, ifn _ _ (show ¬ (c.kin = k ∧ c.kin < c.nstk) from fun h => hkin h.1.symm)]
      rw [e2, hs0, hst0]
      rfl
  · -- one step
    intro hsn
    have hτ : num (succW t) = num t + 1 := num_succW t hsn
    have hτlt : num t < 2 ^ W := by have := num_lt t; rw [ht] at this; exact this
    have hti : tiW (βof (realC2 c input) W2) W2 Bc c.nstk t
        = fun k => topIndex (stk c input k (num t)) := by
      funext k
      unfold tiW
      by_cases hk : k < c.nstk
      · rw [ifp _ _ hk, e2, e3, topIndex_el]
        have hl := hh (num t) k hτlt
        rw [num_binW _ _ (by omega), pred0_binW _ _ (by omega), num_binW _ _ (by omega)]
      · rw [ifn _ _ hk, stk_out c input k _ hk]
        rfl
    have hact : astep c.prog (decPc (sv (βof (realC2 c input) W2) Bc 0 t 0 []))
        (sv (βof (realC2 c input) W2) Bc 1 t 0 []) (tiW (βof (realC2 c input) W2) W2 Bc c.nstk t)
        = actR c input (num t) := by
      unfold actR
      rw [e0, e1, decPc_encPc, hti]
    rw [hact]
    have hR := R_succ c input (num t)
    refine ⟨by rw [e0, hτ, hR], by rw [e1, hτ, hR], fun k hk => ?_⟩
    have hs := stk_succ c input k (num t)
    have hl := hh (num t) k hτlt
    have hjl : num j < 2 ^ W2 := by have := num_lt j; rw [hj] at this; exact this
    simp only [e2, e3, hτ]
    generalize (actR c input (num t)).2.2 = act at hs
    match act, hs with
    | none, hs =>
      simp only [] at hs ⊢
      rw [hs]
      exact ⟨rfl, rfl⟩
    | some (k0, some s), hs =>
      simp only [] at hs ⊢
      by_cases hkk : k0 = k
      swap
      · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)] at hs
        rw [ifn _ _ hkk, hs]
        exact ⟨rfl, rfl⟩
      rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)] at hs
      rw [ifp _ _ hkk, hs, List.length_cons]
      refine ⟨(succW_binW _ _ hl).symm, by rw [num_binW _ _ hl]; omega, fun he => ?_, fun hne => ?_⟩
      · have : num j = (stk c input k (num t)).length := by
          rw [he, num_binW _ _ (by omega)]
        rw [this, el_cons_top]
      · have hnj : num j ≠ (stk c input k (num t)).length := by
          intro he
          apply hne
          apply num_inj _ _ (by rw [hj, binW_length])
          rw [he, num_binW _ _ (by omega)]
        rcases Nat.lt_or_ge (num j) (stk c input k (num t)).length with h | h
        · exact el_cons_lt s _ _ h
        · rw [el_ge _ _ (by rw [List.length_cons]; omega), el_ge _ _ h]
    | some (k0, none), hs =>
      simp only [] at hs ⊢
      by_cases hkk : k0 = k
      swap
      · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)] at hs
        rw [ifn _ _ hkk, hs]
        exact ⟨rfl, rfl⟩
      rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)] at hs
      rw [ifp _ _ hkk, hs, List.length_tail]
      refine ⟨(pred0_binW _ _ (by omega)).symm, fun hne => ?_⟩
      have hnj : num j ≠ (stk c input k (num t)).length - 1 := by
        intro he
        apply hne
        apply num_inj _ _ (by rw [hj, pred0_length, binW_length])
        rw [he, pred0_binW _ _ (by omega), num_binW _ _ (by omega)]
      rcases Nat.lt_or_ge (num j) ((stk c input k (num t)).length - 1) with h | h
      · exact el_tail _ _ h
      · rw [el_ge _ _ (by rw [List.length_tail]; exact h), el_ge _ _ (by omega)]
  · -- the last row
    have hT : num (binW W (2 ^ W - 1)) = 2 ^ W - 1 := num_binW _ _ (by omega)
    have hpcT : (R c input (2 ^ W - 1)).pc = none := hout.1
    have hstk : stk c input c.kout (2 ^ W - 1) = [1] := hout.2
    have hk : c.kout < c.nstk := by
      by_contra hk
      rw [stk_out c input _ _ hk] at hstk
      exact absurd hstk (by simp)
    refine ⟨by rw [e0, hT, hpcT]; rfl, hk, by rw [e2, hT, hstk]; rfl, ?_⟩
    rw [e3, hT, hstk]
    have h0 : num (binW W2 0) = 0 := num_binW _ _ (Nat.pow_pos (by norm_num))
    rw [h0]
    rfl

/-! ## Bounds on the real run -/

/-- The numbers an instruction can produce. -/
def nums : Instr → List ℕ
  | .push _ tbl next => next :: tbl
  | .pop _ tbl _ next => next :: tbl
  | .peek _ tbl _ next => next :: tbl
  | .load tbl next => next :: tbl
  | .branch tbl n1 n2 => n1 :: n2 :: tbl
  | .goto tbl => tbl
  | .halt => []

/-- A bound on every program counter, state and pushed symbol of a code. -/
def bnd (c : Code) : ℕ := (c.pc₀ :: c.state₀ :: c.prog.flatMap nums).foldr max 1

theorem le_foldr_max (b : ℕ) : ∀ (l : List ℕ), b ≤ l.foldr max b ∧ ∀ a ∈ l, a ≤ l.foldr max b
  | [] => ⟨Nat.le_refl _, fun a ha => absurd ha List.not_mem_nil⟩
  | x :: l => by
    obtain ⟨h1, h2⟩ := le_foldr_max b l
    refine ⟨h1.trans (Nat.le_max_right _ _), fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.le_max_left _ _
    · exact (h2 a h).trans (Nat.le_max_right _ _)

theorem getD_le (tbl : List ℕ) (B : ℕ) (h : ∀ a ∈ tbl, a ≤ B) (i : ℕ) : tbl.getD i 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : tbl[i]? with
  | none => exact Nat.zero_le _
  | some a => exact h a (List.mem_of_getElem? hi)

theorem aex_bound (i : Instr) (B v : ℕ) (ti : ℕ → ℕ) (hN : ∀ a ∈ nums i, a ≤ B) (hv : v ≤ B) :
    (∀ m, (aex i v ti).1 = some m → m ≤ B) ∧ (aex i v ti).2.1 ≤ B ∧
      ∀ k s, (aex i v ti).2.2 = some (k, some s) → s ≤ B := by
  cases i with
  | push k tbl next =>
    refine ⟨fun m hm => ?_, hv, fun k' s hs => ?_⟩
    · injection hm with hm; rw [← hm]; exact hN _ (by simp [nums])
    · injection hs with hs; injection hs with _ hs; injection hs with hs
      rw [← hs]; exact getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _
  | pop k tbl w next =>
    refine ⟨fun m hm => ?_, getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _,
      fun k' s hs => ?_⟩
    · injection hm with hm; rw [← hm]; exact hN _ (by simp [nums])
    · injection hs with hs; injection hs with _ hs; exact absurd hs (by simp)
  | peek k tbl w next =>
    refine ⟨fun m hm => ?_, getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _,
      fun k' s hs => absurd hs (by simp [aex])⟩
    injection hm with hm; rw [← hm]; exact hN _ (by simp [nums])
  | load tbl next =>
    refine ⟨fun m hm => ?_, getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _,
      fun k' s hs => absurd hs (by simp [aex])⟩
    injection hm with hm; rw [← hm]; exact hN _ (by simp [nums])
  | branch tbl n1 n2 =>
    refine ⟨fun m hm => ?_, hv, fun k' s hs => absurd hs (by simp [aex])⟩
    injection hm with hm
    rw [← hm]
    split
    · exact hN _ (by simp [nums])
    · exact hN _ (by simp [nums])
  | goto tbl =>
    refine ⟨fun m hm => ?_, hv, fun k' s hs => absurd hs (by simp [aex])⟩
    injection hm with hm; rw [← hm]
    exact getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _
  | halt =>
    exact ⟨fun m hm => absurd hm (by simp [aex]), hv, fun k' s hs => absurd hs (by simp [aex])⟩

theorem astep_bound (c : Code) (pc : Option ℕ) (v : ℕ) (ti : ℕ → ℕ) (hv : v ≤ bnd c) :
    (∀ m, (astep c.prog pc v ti).1 = some m → m ≤ bnd c) ∧ (astep c.prog pc v ti).2.1 ≤ bnd c ∧
      ∀ k s, (astep c.prog pc v ti).2.2 = some (k, some s) → s ≤ bnd c := by
  unfold astep
  cases pc with
  | none => exact ⟨fun m hm => absurd hm (by simp), hv, fun k s hs => absurd hs (by simp)⟩
  | some n =>
    dsimp only
    cases hi : c.prog[n]? with
    | none => exact ⟨fun m hm => absurd hm (by simp), hv, fun k s hs => absurd hs (by simp)⟩
    | some i =>
      refine aex_bound i _ v ti (fun a ha => ?_) hv
      refine (le_foldr_max 1 _).2 a ?_
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨i, List.mem_of_getElem? hi, ha⟩))

theorem run_bound (c : Code) (input : List ℕ) (hin : ∀ a ∈ input, a ≤ 1) : ∀ t,
    (∀ m, (R c input t).pc = some m → m ≤ bnd c) ∧ (R c input t).state ≤ bnd c ∧
      ∀ k, ∀ a ∈ stk c input k t, a ≤ bnd c := by
  have hb := le_foldr_max 1 (c.pc₀ :: c.state₀ :: c.prog.flatMap nums)
  intro t
  induction t with
  | zero =>
    refine ⟨fun m hm => ?_, (by show c.state₀ ≤ _; exact hb.2 _ (by simp)), fun k a ha => ?_⟩
    · have : some c.pc₀ = some m := hm
      injection this with this
      rw [← this]; exact hb.2 _ (by simp)
    · rw [stk_zero, stk0_eq] at ha
      split at ha
      · exact (hin a ha).trans hb.1
      · exact absurd ha List.not_mem_nil
  | succ t ih =>
    obtain ⟨_, i2, i3⟩ := ih
    have hA := astep_bound c (R c input t).pc (R c input t).state
      (fun k => topIndex (stk c input k t)) i2
    have hR := R_succ c input t
    refine ⟨fun m hm => hA.1 m (by rw [hR] at hm; exact hm), by rw [hR]; exact hA.2.1,
      fun k a ha => ?_⟩
    have hs := stk_succ c input k t
    have hA3 := hA.2.2
    change ∀ k s, (actR c input t).2.2 = some (k, some s) → s ≤ bnd c at hA3
    generalize (actR c input t).2.2 = act at hs hA3
    match act, hs, hA3 with
    | none, hs, _ => rw [hs] at ha; exact i3 k a ha
    | some (k0, some s), hs, hA3 =>
      simp only [] at hs
      split at hs
      · rw [hs] at ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact hA3 k0 a rfl
        · exact i3 k a h
      · rw [hs] at ha; exact i3 k a ha
    | some (k0, none), hs, _ =>
      simp only [] at hs
      split at hs
      · rw [hs] at ha; exact i3 k a (List.mem_of_mem_tail ha)
      · rw [hs] at ha; exact i3 k a ha

theorem el_le (S : List ℕ) (B j : ℕ) (h : ∀ a ∈ S, a ≤ B) : el S j ≤ B := by
  unfold el
  exact getD_le _ _ (fun a ha => h a (List.mem_reverse.mp ha)) _

theorem height_bound (c : Code) (input : List ℕ) (k : ℕ) : ∀ t,
    (stk c input k t).length ≤ input.length + t := by
  intro t
  induction t with
  | zero =>
    rw [stk_zero, stk0_eq]
    split <;> simp
  | succ t ih =>
    have := height_succ_le c input k t
    omega

/-- Meyer's collapse at the level of bit oracles: the code accepts within `2^W - 1` steps
exactly when some oracle passes every check. -/
theorem meyer_oracle (c : Code) (input : List ℕ) (hin : ∀ a ∈ input, a ≤ 1) (W : ℕ) :
    c.outputsWithin input (2 ^ W - 1) [1] ↔
      ∃ β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool, ∀ (t j : List Bool) (u : ℕ),
        t.length = W → j.length = W + input.length + 2 →
          ChkInit c input β W (W + input.length + 2) (bnd c + 1) u ∧
          ChkStep c β (W + input.length + 2) (bnd c + 1) t j ∧
          ChkFinal c β W (W + input.length + 2) (bnd c + 1) := by
  have hbig : ∀ m, m ≤ input.length + 2 ^ W → m + 1 < 2 ^ (W + input.length + 2) := by
    intro m hm
    have h1 : input.length + 1 ≤ 2 ^ input.length := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    have e : 2 ^ (W + input.length + 2) = 2 ^ W * 2 ^ input.length * 4 := by
      rw [pow_add, pow_add]; norm_num
    have h3 : 2 ^ input.length ≤ 2 ^ W * 2 ^ input.length := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : 2 ^ W ≤ 2 ^ W * 2 ^ input.length := Nat.le_mul_of_pos_right _ (by omega)
    rw [e]
    omega
  constructor
  · intro hout
    have hrb := run_bound c input hin
    refine ⟨βof (realC2 c input) (W + input.length + 2), fun t j u ht hj =>
      chk_complete c input W _ _ (fun t' => ?_) (fun t' => ((hrb t').2.1).trans (Nat.le_succ _))
        (fun t' k j' => (el_le _ _ _ ((hrb t').2.2 k)).trans (Nat.le_succ _))
        (fun t' k ht' => hbig _ ((height_bound c input k t').trans (Nat.add_le_add_left ht'.le _))) hout t j u ht hj⟩
    cases hp : (R c input t').pc with
    | none => exact Nat.zero_le _
    | some m => exact Nat.succ_le_succ ((hrb t').1 m hp)
  · rintro ⟨β, hall⟩
    have hV := chk_sound c input β W (W + input.length + 2) (bnd c + 1) (by omega)
      (by have := hbig input.length (Nat.le_add_right _ _); omega) hall
    exact (meyer_core2 c input (2 ^ W - 1)).mp ⟨_, hV⟩

end SP83

#print axioms SP83.meyer_oracle
