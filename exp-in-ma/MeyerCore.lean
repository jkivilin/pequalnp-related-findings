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

end SP83

#print axioms SP83.meyer_core
#print axioms SP83.meyer_core2
