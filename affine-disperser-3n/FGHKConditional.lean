import Mathlib
import PEqualNP.Defs.CircuitLowerBounds

/-
  affine-disperser-3n/FGHKConditional.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_e4363736.
-/

set_option autoImplicit false

namespace SP91

/-- A point of the cube, and also a mask (the set of coordinates of a linear form). -/
abbrev Pt (n : ℕ) := Fin n → Bool

theorem ifp {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]

theorem ifn {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} : (if c then a else b) = b := by
  simp [h]

theorem difp {α : Sort _} {c : Prop} [Decidable c] (h : c) {a : c → α} {b : ¬ c → α} :
    (if h' : c then a h' else b h') = a h := by
  simp [h]

theorem difn {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) {a : c → α} {b : ¬ c → α} :
    (if h' : c then a h' else b h') = b h := by
  simp [h]

def bz (b : Bool) : ZMod 2 := if b then 1 else 0

def zb (z : ZMod 2) : Bool := decide (z = 1)

theorem zb_add (a b : ZMod 2) : zb (a + b) = xor (zb a) (zb b) := by
  revert a b; decide

theorem bz_and_xor (a b c : Bool) : bz ((xor a b) && c) = bz (a && c) + bz (b && c) := by
  revert a b c; decide

/-- The linear form with mask `m` at the point `x`: the parity of the selected bits. -/
def dot {n : ℕ} (m x : Pt n) : Bool := zb (∑ i, bz (m i && x i))

def mxor {n : ℕ} (m m' : Pt n) : Pt n := fun i => xor (m i) (m' i)

theorem dot_mxor {n : ℕ} (m m' x : Pt n) : dot (mxor m m') x = xor (dot m x) (dot m' x) := by
  unfold dot mxor
  rw [← zb_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => bz_and_xor _ _ _

theorem dot_zero {n : ℕ} (x : Pt n) : dot (fun _ => false) x = false := by
  unfold dot; simp [bz, zb]

theorem dot_single {n : ℕ} (i : Fin n) (x : Pt n) :
    dot (fun j => decide (j = i)) x = x i := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · cases x i <;> simp [bz, zb]
  · intro j _ hj; simp [bz, hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- A source of a gate: a constant, a port (a linear form, given by its mask), or a gate. -/
inductive Src (n : ℕ) where
  | c (b : Bool)
  | p (m : Pt n)
  | g (k : ℕ)
deriving DecidableEq

def Src.isP {n : ℕ} : Src n → Bool
  | .p _ => true
  | _ => false

def Src.isC {n : ℕ} : Src n → Bool
  | .c _ => true
  | _ => false

/-- A gate over the full binary basis. -/
structure Gate (n : ℕ) where
  op : Bool → Bool → Bool
  a : Src n
  b : Src n

def Gate.reads {n : ℕ} (g : Gate n) (s : Src n) : Prop := g.a = s ∨ g.b = s

instance {n : ℕ} (g : Gate n) (s : Src n) : Decidable (g.reads s) := by
  unfold Gate.reads; infer_instance

/-- A circuit: the set of live gates, the gate at every index, the output source and whether
the output is negated. -/
structure Ckt (n : ℕ) where
  G : Finset ℕ
  gate : ℕ → Gate n
  out : Src n
  neg : Bool

/-- The value of a source for gate number `k`: a gate that is not earlier reads `false`. -/
def rd {n : ℕ} (x : Pt n) (v : ℕ → Bool) (k : ℕ) : Src n → Bool
  | .c b => b
  | .p m => dot m x
  | .g j => if j < k then v j else false

/-- The value of a source, with no order condition. -/
def sv {n : ℕ} (x : Pt n) (v : ℕ → Bool) : Src n → Bool
  | .c b => b
  | .p m => dot m x
  | .g j => v j

def val {n : ℕ} (C : Ckt n) (x : Pt n) (k : ℕ) : Bool :=
  (C.gate k).op
    (match (C.gate k).a with
      | .c b => b
      | .p m => dot m x
      | .g j => if _h : j < k then val C x j else false)
    (match (C.gate k).b with
      | .c b => b
      | .p m => dot m x
      | .g j => if _h : j < k then val C x j else false)
termination_by k

theorem val_eq {n : ℕ} (C : Ckt n) (x : Pt n) (k : ℕ) :
    val C x k = (C.gate k).op (rd x (val C x) k (C.gate k).a) (rd x (val C x) k (C.gate k).b) := by
  conv_lhs => rw [val]
  cases (C.gate k).a <;> cases (C.gate k).b <;> simp [rd]

/-- The value of the circuit at `x`. -/
def Ckt.outv {n : ℕ} (C : Ckt n) (x : Pt n) : Bool := xor (sv x (val C x) C.out) C.neg

/-- Live gates read earlier live gates, and the output, if a gate, is live. -/
structure WF {n : ℕ} (C : Ckt n) : Prop where
  lt : ∀ k ∈ C.G, ∀ j, (C.gate k).reads (.g j) → j < k ∧ j ∈ C.G
  out : ∀ j, C.out = .g j → j ∈ C.G

theorem rd_eq_sv {n : ℕ} {C : Ckt n} (hW : WF C) {k : ℕ} (hk : k ∈ C.G) (x : Pt n) (v : ℕ → Bool)
    {s : Src n} (hs : (C.gate k).reads s) : rd x v k s = sv x v s := by
  cases s with
  | c b => rfl
  | p m => rfl
  | g j => simp [rd, sv, (hW.lt k hk j hs).1]

/-! ## Substitution and deletion -/

/-- Every slot reading `s` reads `t` instead, negated when `b`. -/
def Gate.sub {n : ℕ} (g : Gate n) (s t : Src n) (b : Bool) : Gate n where
  op := fun u v => g.op (if g.a = s then xor u b else u) (if g.b = s then xor v b else v)
  a := if g.a = s then t else g.a
  b := if g.b = s then t else g.b

def Ckt.sub {n : ℕ} (C : Ckt n) (s t : Src n) (b : Bool) : Ckt n where
  G := C.G
  gate := fun k => (C.gate k).sub s t b
  out := if C.out = s then t else C.out
  neg := if C.out = s then xor C.neg b else C.neg

def Ckt.kill {n : ℕ} (C : Ckt n) (g : ℕ) : Ckt n where
  G := C.G.erase g
  gate := C.gate
  out := C.out
  neg := C.neg

theorem Gate.reads_sub {n : ℕ} {g : Gate n} {s t u : Src n} {b : Bool}
    (h : (g.sub s t b).reads u) : (g.reads u ∧ u ≠ s) ∨ (u = t ∧ g.reads s) := by
  unfold Gate.reads Gate.sub at *
  rcases h with h | h
  · dsimp only at h
    by_cases ha : g.a = s
    · rw [ifp ha] at h; exact Or.inr ⟨h.symm, Or.inl ha⟩
    · rw [ifn ha] at h; exact Or.inl ⟨Or.inl h, fun e => ha (h.trans e)⟩
  · dsimp only at h
    by_cases hb : g.b = s
    · rw [ifp hb] at h; exact Or.inr ⟨h.symm, Or.inr hb⟩
    · rw [ifn hb] at h; exact Or.inl ⟨Or.inr h, fun e => hb (h.trans e)⟩

theorem Gate.sub_reads_of_ne {n : ℕ} {g : Gate n} {s t u : Src n} {b : Bool}
    (h : g.reads u) (hu : u ≠ s) : (g.sub s t b).reads u := by
  unfold Gate.reads Gate.sub at *
  rcases h with h | h
  · left; dsimp only; rw [ifn (fun e => hu (h.symm.trans e))]; exact h
  · right; dsimp only; rw [ifn (fun e => hu (h.symm.trans e))]; exact h

theorem Gate.sub_reads_t {n : ℕ} {g : Gate n} {s t : Src n} {b : Bool}
    (h : g.reads s) : (g.sub s t b).reads t := by
  unfold Gate.reads Gate.sub at *
  rcases h with h | h
  · left; dsimp only; rw [ifp h]
  · right; dsimp only; rw [ifp h]

/-- The condition on the target of a substitution: a gate target is live and earlier than the
gate it replaces. -/
def TOk {n : ℕ} (C : Ckt n) (s t : Src n) : Prop :=
  ∀ j, t = .g j → j ∈ C.G ∧ ∃ g0, s = .g g0 ∧ j < g0

theorem TOk_c {n : ℕ} (C : Ckt n) (s : Src n) (b : Bool) : TOk C s (.c b) := by
  intro j h; cases h

theorem TOk_p {n : ℕ} (C : Ckt n) (s : Src n) (m : Pt n) : TOk C s (.p m) := by
  intro j h; cases h

theorem sub_WF {n : ℕ} {C : Ckt n} (hW : WF C) {s t : Src n} (b : Bool) (ht : TOk C s t) :
    WF (C.sub s t b) := by
  constructor
  · intro k hk j hr
    have hk' : k ∈ C.G := hk
    have hr' : ((C.gate k).sub s t b).reads (.g j) := hr
    rcases Gate.reads_sub hr' with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hW.lt k hk' j h1
    · obtain ⟨hj, g0, hs, hlt⟩ := ht j h1.symm
      subst hs
      exact ⟨lt_trans hlt (hW.lt k hk' g0 h2).1, hj⟩
  · intro j hj
    have hj' : (if C.out = s then t else C.out) = .g j := hj
    by_cases ho : C.out = s
    · rw [ifp ho] at hj'; exact (ht j hj').1
    · rw [ifn ho] at hj'; exact hW.out j hj'

theorem sub_val {n : ℕ} {C : Ckt n} (hW : WF C) {s t : Src n} (b : Bool) (ht : TOk C s t)
    (x : Pt n) (hv : sv x (val C x) s = xor (sv x (val C x) t) b) :
    ∀ k, k ∈ C.G → val (C.sub s t b) x k = val C x k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have slot : ∀ u : Src n, (C.gate k).reads u →
        (if u = s then xor (rd x (val (C.sub s t b) x) k t) b
          else rd x (val (C.sub s t b) x) k u) = rd x (val C x) k u := by
      intro u hu
      by_cases hus : u = s
      · rw [ifp hus]
        subst hus
        rw [rd_eq_sv hW hk x _ hu, hv]
        congr 1
        cases t with
        | c b' => rfl
        | p m => rfl
        | g j =>
          obtain ⟨hj, g0, hs, hlt⟩ := ht j rfl
          subst hs
          have hjk : j < k := lt_trans hlt (hW.lt k hk g0 hu).1
          simp only [rd, sv, ifp hjk]
          exact ih j hjk hj
      · rw [ifn hus]
        cases u with
        | c b' => rfl
        | p m => rfl
        | g j =>
          have hj := hW.lt k hk j hu
          simp only [rd, ifp hj.1]
          exact ih j hj.1 hj.2
    rw [val_eq, val_eq C]
    have e : (C.sub s t b).gate k = (C.gate k).sub s t b := rfl
    rw [e]
    have ha := slot (C.gate k).a (Or.inl rfl)
    have hb := slot (C.gate k).b (Or.inr rfl)
    simp only [Gate.sub]
    rw [← ha, ← hb]
    by_cases h1 : (C.gate k).a = s <;> by_cases h2 : (C.gate k).b = s <;> simp [h1, h2]
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_1

private theorem wm__gh_jkivilin_e4363736_1 : True := trivial

theorem sub_outv {n : ℕ} {C : Ckt n} (hW : WF C) {s t : Src n} (b : Bool) (ht : TOk C s t)
    (x : Pt n) (hv : sv x (val C x) s = xor (sv x (val C x) t) b) :
    (C.sub s t b).outv x = C.outv x := by
  have hval := sub_val hW b ht x hv
  have key : ∀ u : Src n, (∀ j, u = .g j → j ∈ C.G) →
      sv x (val (C.sub s t b) x) u = sv x (val C x) u := by
    intro u hu
    cases u with
    | c b' => rfl
    | p m => rfl
    | g j => exact hval j (hu j rfl)
  unfold Ckt.outv
  have eo : (C.sub s t b).out = if C.out = s then t else C.out := rfl
  have en : (C.sub s t b).neg = if C.out = s then xor C.neg b else C.neg := rfl
  rw [eo, en]
  by_cases ho : C.out = s
  · rw [ifp ho, ifp ho, key t (fun j hj => (ht j hj).1), ho, hv]
    cases sv x (val C x) t <;> cases b <;> cases C.neg <;> rfl
  · rw [ifn ho, ifn ho, key C.out hW.out]

theorem kill_val {n : ℕ} (C : Ckt n) (g : ℕ) (x : Pt n) :
    ∀ k, val (C.kill g) x k = val C x k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [val_eq, val_eq C]
    have e : (C.kill g).gate k = C.gate k := rfl
    rw [e]
    have slot : ∀ u : Src n, rd x (val (C.kill g) x) k u = rd x (val C x) k u := by
      intro u
      cases u with
      | c b' => rfl
      | p m => rfl
      | g j =>
        by_cases hj : j < k
        · simp only [rd, ifp hj]; exact ih j hj
        · simp only [rd, ifn hj]
    rw [slot, slot]

theorem kill_outv {n : ℕ} (C : Ckt n) (g : ℕ) (x : Pt n) : (C.kill g).outv x = C.outv x := by
  unfold Ckt.outv
  have e : (C.kill g).out = C.out := rfl
  have e2 : (C.kill g).neg = C.neg := rfl
  rw [e, e2]
  cases h : C.out with
  | c b' => rfl
  | p m => rfl
  | g j => simp only [sv]; rw [kill_val]

theorem kill_WF {n : ℕ} {C : Ckt n} (hW : WF C) {g : ℕ}
    (hr : ∀ k ∈ C.G, ¬ (C.gate k).reads (.g g)) (ho : C.out ≠ .g g) : WF (C.kill g) := by
  constructor
  · intro k hk j hj
    have hk' : k ∈ C.G := Finset.mem_of_mem_erase hk
    have hj' : (C.gate k).reads (.g j) := hj
    have h := hW.lt k hk' j hj'
    refine ⟨h.1, Finset.mem_erase.mpr ⟨?_, h.2⟩⟩
    rintro rfl
    exact hr k hk' hj'
  · intro j hj
    have hj' : C.out = .g j := hj
    refine Finset.mem_erase.mpr ⟨?_, hW.out j hj'⟩
    rintro rfl
    exact ho hj'

/-! ## Counting -/

/-- The sources read by live gates, and the output source. -/
def U {n : ℕ} (C : Ckt n) : Finset (Src n) :=
  insert C.out (C.G.image (fun k => (C.gate k).a) ∪ C.G.image (fun k => (C.gate k).b))

theorem mem_U {n : ℕ} {C : Ckt n} {s : Src n} :
    s ∈ U C ↔ (∃ k ∈ C.G, (C.gate k).reads s) ∨ s = C.out := by
  unfold U Gate.reads
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · exact Or.inr h
    · exact Or.inl ⟨k, hk, Or.inl h⟩
    · exact Or.inl ⟨k, hk, Or.inr h⟩
  · rintro (⟨k, hk, h | h⟩ | h)
    · exact Or.inr (Or.inl ⟨k, hk, h⟩)
    · exact Or.inr (Or.inr ⟨k, hk, h⟩)
    · exact Or.inl h

/-- The ports read by live gates, together with the output if it is a port. -/
def ports {n : ℕ} (C : Ckt n) : Finset (Src n) := (U C).filter (fun s => s.isP = true)

theorem mem_ports {n : ℕ} {C : Ckt n} {s : Src n} :
    s ∈ ports C ↔ s.isP = true ∧ ((∃ k ∈ C.G, (C.gate k).reads s) ∨ s = C.out) := by
  unfold ports
  rw [Finset.mem_filter, mem_U, and_comm]

def Ckt.sz {n : ℕ} (C : Ckt n) : ℕ := C.G.card

def Ckt.np {n : ℕ} (C : Ckt n) : ℕ := (ports C).card

/-- The measure: live gates plus ports that are read. -/
def Ckt.mu {n : ℕ} (C : Ckt n) : ℕ := C.sz + C.np

theorem np_le {n : ℕ} {C C' : Ckt n} (h : ∀ s ∈ ports C', s ∈ ports C) : C'.np ≤ C.np :=
  Finset.card_le_card h

theorem np_le_succ {n : ℕ} {C C' : Ckt n} (t : Src n)
    (h : ∀ s ∈ ports C', s ∈ ports C ∨ s = t) : C'.np ≤ C.np + 1 := by
  unfold Ckt.np
  calc (ports C').card ≤ (insert t (ports C)).card := by
        apply Finset.card_le_card
        intro s hs
        rcases h s hs with h1 | h1
        · exact Finset.mem_insert_of_mem h1
        · rw [h1]; exact Finset.mem_insert_self _ _
    _ ≤ (ports C).card + 1 := Finset.card_insert_le _ _

theorem np_lt1 {n : ℕ} {C C' : Ckt n} (p1 : Src n) (h1 : p1 ∈ ports C)
    (h : ∀ s ∈ ports C', s ∈ ports C ∧ s ≠ p1) : C'.np + 1 ≤ C.np := by
  unfold Ckt.np
  have hsub : ports C' ⊆ (ports C).erase p1 := by
    intro s hs
    exact Finset.mem_erase.mpr ⟨(h s hs).2, (h s hs).1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem h1] at this
  have hpos : 0 < (ports C).card := Finset.card_pos.mpr ⟨p1, h1⟩
  omega

theorem np_lt2 {n : ℕ} {C C' : Ckt n} (p1 p2 : Src n) (h1 : p1 ∈ ports C) (h2 : p2 ∈ ports C)
    (h12 : p1 ≠ p2) (h : ∀ s ∈ ports C', s ∈ ports C ∧ s ≠ p1 ∧ s ≠ p2) :
    C'.np + 2 ≤ C.np := by
  unfold Ckt.np
  have hsub : ports C' ⊆ ((ports C).erase p1).erase p2 := by
    intro s hs
    exact Finset.mem_erase.mpr ⟨(h s hs).2.2, Finset.mem_erase.mpr ⟨(h s hs).2.1, (h s hs).1⟩⟩
  have := Finset.card_le_card hsub
  have h2' : p2 ∈ (ports C).erase p1 := Finset.mem_erase.mpr ⟨fun e => h12 e.symm, h2⟩
  rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem h1] at this
  have hpos : 1 < (ports C).card := by
    apply Finset.one_lt_card.mpr
    exact ⟨p1, h1, p2, h2, h12⟩
  omega

end SP91

namespace SP91

variable {n : ℕ}

/-! ## The sixteen operations -/

theorem unary (h : Bool → Bool) : (∃ e, ∀ v, h v = e) ∨ (∃ e, ∀ v, h v = xor v e) := by
  cases h0 : h false <;> cases h1 : h true
  · exact Or.inl ⟨false, fun v => by cases v <;> simp [h0, h1]⟩
  · exact Or.inr ⟨false, fun v => by cases v <;> simp [h0, h1]⟩
  · exact Or.inr ⟨true, fun v => by cases v <;> simp [h0, h1]⟩
  · exact Or.inl ⟨true, fun v => by cases v <;> simp [h0, h1]⟩

/-- An operation is constant, depends on one argument only, is of XOR type or of AND type. -/
def Cls (op : Bool → Bool → Bool) : Prop :=
  (∃ e, ∀ u v, op u v = e) ∨ (∃ e, ∀ u v, op u v = xor u e) ∨ (∃ e, ∀ u v, op u v = xor v e) ∨
  (∃ e, ∀ u v, op u v = xor (xor u v) e) ∨
  (∃ a b c, ∀ u v, op u v = xor ((xor u a) && (xor v b)) c)

def tt (a b c d : Bool) : Bool → Bool → Bool :=
  fun u v => if u then (if v then d else c) else (if v then b else a)

theorem classify (op : Bool → Bool → Bool) : Cls op := by
  have key : ∀ a b c d : Bool, Cls (tt a b c d) := by unfold Cls tt; decide
  have e : op = tt (op false false) (op false true) (op true false) (op true true) := by
    funext u v; cases u <;> cases v <;> rfl
  rw [e]; exact key _ _ _ _

/-! ## Bypassing a gate -/

/-- Every reader of gate `g` reads `t` instead (negated when `b`), and `g` is deleted. -/
def Ckt.byp (C : Ckt n) (g : ℕ) (t : Src n) (b : Bool) : Ckt n := (C.sub (.g g) t b).kill g

theorem byp_G (C : Ckt n) (g : ℕ) (t : Src n) (b : Bool) : (C.byp g t b).G = C.G.erase g := rfl

theorem byp_gate (C : Ckt n) (g : ℕ) (t : Src n) (b : Bool) (k : ℕ) :
    (C.byp g t b).gate k = (C.gate k).sub (.g g) t b := rfl

theorem TOk_ne {C : Ckt n} {g : ℕ} {t : Src n} (ht : TOk C (.g g) t) : t ≠ .g g := by
  intro e
  obtain ⟨_, g0, hs, hlt⟩ := ht g e
  cases hs
  exact lt_irrefl _ hlt

theorem TOk_reads {C : Ckt n} (hW : WF C) {g : ℕ} (hg : g ∈ C.G) {t : Src n}
    (ht : (C.gate g).reads t) : TOk C (.g g) t := by
  intro j hj
  subst hj
  exact ⟨(hW.lt g hg j ht).2, g, rfl, (hW.lt g hg j ht).1⟩

theorem byp_WF {C : Ckt n} (hW : WF C) {g : ℕ} {t : Src n} (b : Bool)
    (ht : TOk C (.g g) t) : WF (C.byp g t b) := by
  apply kill_WF (sub_WF hW b ht)
  · intro k _ hr
    have hr' : ((C.gate k).sub (.g g) t b).reads (.g g) := hr
    rcases Gate.reads_sub hr' with ⟨_, h⟩ | ⟨h, _⟩
    · exact h rfl
    · exact TOk_ne ht h.symm
  · intro ho
    have ho' : (if C.out = .g g then t else C.out) = .g g := ho
    by_cases h : C.out = .g g
    · rw [ifp h] at ho'; exact TOk_ne ht ho'
    · rw [ifn h] at ho'; exact h ho'

theorem byp_outv {C : Ckt n} (hW : WF C) {g : ℕ} {t : Src n} (b : Bool)
    (ht : TOk C (.g g) t) (x : Pt n) (hv : val C x g = xor (sv x (val C x) t) b) :
    (C.byp g t b).outv x = C.outv x := by
  unfold Ckt.byp
  rw [kill_outv]
  exact sub_outv hW b ht x hv

theorem mem_ports_sub {C : Ckt n} {u t s : Src n} {b : Bool} (h : s ∈ ports (C.sub u t b)) :
    (s ∈ ports C ∧ s ≠ u) ∨ s = t := by
  rw [mem_ports] at h
  obtain ⟨hp, ⟨k, hk, hr⟩ | ho⟩ := h
  · have hr' : ((C.gate k).sub u t b).reads s := hr
    rcases Gate.reads_sub hr' with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Or.inl ⟨mem_ports.mpr ⟨hp, Or.inl ⟨k, hk, h1⟩⟩, h2⟩
    · exact Or.inr h1
  · have ho' : s = if C.out = u then t else C.out := ho
    by_cases h0 : C.out = u
    · rw [ifp h0] at ho'; exact Or.inr ho'
    · rw [ifn h0] at ho'
      exact Or.inl ⟨mem_ports.mpr ⟨hp, Or.inr ho'⟩, fun e => h0 (ho' ▸ e)⟩

theorem mem_ports_kill {C : Ckt n} {g : ℕ} {s : Src n} (h : s ∈ ports (C.kill g)) :
    s.isP = true ∧ ((∃ k ∈ C.G, k ≠ g ∧ (C.gate k).reads s) ∨ s = C.out) := by
  rw [mem_ports] at h
  obtain ⟨hp, ⟨k, hk, hr⟩ | ho⟩ := h
  · exact ⟨hp, Or.inl ⟨k, Finset.mem_of_mem_erase hk, Finset.ne_of_mem_erase hk, hr⟩⟩
  · exact ⟨hp, Or.inr ho⟩

theorem mem_ports_byp {C : Ckt n} {g : ℕ} {t s : Src n} {b : Bool}
    (h : s ∈ ports (C.byp g t b)) :
    (s.isP = true ∧ ((∃ k ∈ C.G, k ≠ g ∧ (C.gate k).reads s) ∨ s = C.out)) ∨ s = t := by
  obtain ⟨hp, ⟨k, hk, hkg, hr⟩ | ho⟩ := mem_ports_kill h
  · have hr' : ((C.gate k).sub (.g g) t b).reads s := hr
    rcases Gate.reads_sub hr' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl ⟨hp, Or.inl ⟨k, hk, hkg, h1⟩⟩
    · exact Or.inr h1
  · have ho' : s = if C.out = .g g then t else C.out := ho
    by_cases h0 : C.out = .g g
    · rw [ifp h0] at ho'; exact Or.inr ho'
    · rw [ifn h0] at ho'; exact Or.inl ⟨hp, Or.inr ho'⟩

/-- A reduction that is valid at every point: same function, measure not larger, fewer gates. -/
def Red2 (C C' : Ckt n) : Prop :=
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_2
  WF C' ∧ (∀ x, C'.outv x = C.outv x) ∧ C'.mu ≤ C.mu ∧ C'.sz < C.sz

private theorem wm__gh_jkivilin_e4363736_2 : True := trivial

theorem byp_sz {C : Ckt n} {g : ℕ} (hg : g ∈ C.G) (t : Src n) (b : Bool) :
    (C.byp g t b).sz + 1 = C.sz := by
  unfold Ckt.sz
  rw [byp_G, Finset.card_erase_of_mem hg]
  have : 0 < C.G.card := Finset.card_pos.mpr ⟨g, hg⟩
  omega

theorem byp_red2 {C : Ckt n} (hW : WF C) {g : ℕ} (hg : g ∈ C.G) {t : Src n} (b : Bool)
    (ht : TOk C (.g g) t) (hv : ∀ x, val C x g = xor (sv x (val C x) t) b) :
    Red2 C (C.byp g t b) := by
  have hs := byp_sz hg t b
  have hp : (C.byp g t b).np ≤ C.np + 1 := by
    apply np_le_succ t
    intro s hs
    rcases mem_ports_byp hs with ⟨hp, ⟨k, hk, _, hr⟩ | ho⟩ | h
    · exact Or.inl (mem_ports.mpr ⟨hp, Or.inl ⟨k, hk, hr⟩⟩)
    · exact Or.inl (mem_ports.mpr ⟨hp, Or.inr ho⟩)
    · exact Or.inr h
  refine ⟨byp_WF hW b ht, fun x => byp_outv hW b ht x (hv x), ?_, ?_⟩
  · unfold Ckt.mu; omega
  · omega

/-! ## Gates with a constant input -/

def touched (C : Ckt n) (k : ℕ) : Prop := ∃ c, (C.gate k).reads (.c c)

/-- A gate with a constant input is a constant or one of its sources, up to negation. -/
theorem touched_byp {C : Ckt n} (hW : WF C) {z : ℕ} (hz : z ∈ C.G) (h : touched C z) :
    ∃ t b, TOk C (.g z) t ∧ (∀ x, val C x z = xor (sv x (val C x) t) b) ∧
      (t.isP = true → (C.gate z).reads t) := by
  obtain ⟨c, hc | hc⟩ := h
  · rcases unary (fun v => (C.gate z).op c v) with ⟨e, he⟩ | ⟨e, he⟩
    · refine ⟨.c e, false, TOk_c _ _ _, fun x => ?_, fun h => by cases h⟩
      rw [val_eq, hc]; simp only [rd, sv]; rw [he]; simp
    · refine ⟨(C.gate z).b, e, TOk_reads hW hz (Or.inr rfl), fun x => ?_, fun _ => Or.inr rfl⟩
      have he' : ∀ v, (C.gate z).op c v = xor v e := he
      have h1 : rd x (val C x) z (Src.c c : Src n) = c := rfl
      rw [val_eq, hc, h1, he', rd_eq_sv hW hz x _ (Or.inr rfl)]
  · rcases unary (fun v => (C.gate z).op v c) with ⟨e, he⟩ | ⟨e, he⟩
    · refine ⟨.c e, false, TOk_c _ _ _, fun x => ?_, fun h => by cases h⟩
      rw [val_eq, hc]; simp only [rd, sv]; rw [he]; simp
    · refine ⟨(C.gate z).a, e, TOk_reads hW hz (Or.inl rfl), fun x => ?_, fun _ => Or.inl rfl⟩
      have he' : ∀ v, (C.gate z).op v c = xor v e := he
      have h1 : rd x (val C x) z (Src.c c : Src n) = c := rfl
      rw [val_eq, hc, h1, he', rd_eq_sv hW hz x _ (Or.inl rfl)]

/-- All gates of a set of gates with a constant input can be removed. -/
theorem lemT : ∀ (j : ℕ) (C : Ckt n) (Z : Finset ℕ), Z.card = j → WF C → Z ⊆ C.G →
    (∀ z ∈ Z, touched C z) →
    ∃ C' : Ckt n, WF C' ∧ (∀ x, C'.outv x = C.outv x) ∧ C'.G = C.G \ Z ∧
      (∀ s ∈ ports C', s ∈ ports C) := by
  intro j
  induction j with
  | zero =>
    intro C Z hZ hW _ _
    have : Z = ∅ := Finset.card_eq_zero.mp hZ
    subst this
    exact ⟨C, hW, fun _ => rfl, by simp, fun s hs => hs⟩
  | succ j ih =>
    intro C Z hZ hW hsub ht
    have hne : Z.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨z, hz⟩ := hne
    obtain ⟨t, b, hTO, hv, hp⟩ := touched_byp hW (hsub hz) (ht z hz)
    have hW1 := byp_WF hW b hTO
    have hZ' : (Z.erase z).card = j := by
      rw [Finset.card_erase_of_mem hz]; omega
    have hsub' : Z.erase z ⊆ (C.byp z t b).G := by
      intro k hk
      rw [byp_G]
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hk, hsub (Finset.mem_of_mem_erase hk)⟩
    have ht' : ∀ k ∈ Z.erase z, touched (C.byp z t b) k := by
      intro k hk
      obtain ⟨c, hc⟩ := ht k (Finset.mem_of_mem_erase hk)
      refine ⟨c, ?_⟩
      rw [byp_gate]
      exact Gate.sub_reads_of_ne hc (by intro e; cases e)
    obtain ⟨C', hW', ho, hG, hports⟩ := ih (C.byp z t b) (Z.erase z) hZ' hW1 hsub' ht'
    refine ⟨C', hW', fun x => (ho x).trans (byp_outv hW b hTO x (hv x)), ?_, ?_⟩
    · rw [hG, byp_G]
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h2, fun h => h3 ⟨h1, h⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun e => h2 (e ▸ hz), h1⟩, fun h => h2 h.2⟩
    · intro s hs
      rcases mem_ports_byp (hports s hs) with ⟨hp', ⟨k, hk, _, hr⟩ | ho⟩ | h
      · exact mem_ports.mpr ⟨hp', Or.inl ⟨k, hk, hr⟩⟩
      · exact mem_ports.mpr ⟨hp', Or.inr ho⟩
      · have hsp : s.isP = true := (mem_ports.mp (hports s hs)).1
        rw [h] at hsp
        rw [h]
        exact mem_ports.mpr ⟨hsp, Or.inl ⟨z, hsub hz, hp hsp⟩⟩

end SP91

namespace SP91

variable {n : ℕ}

/-- On the hyperplane `dot m = e`: the circuit is constant, or there is a circuit that agrees
with it there, with measure smaller by `k` and fewer gates. -/
def StepOn (C : Ckt n) (m : Pt n) (e : Bool) (k : ℕ) : Prop :=
  (∃ c, ∀ x, dot m x = e → C.outv x = c) ∨
  ∃ C' : Ckt n, WF C' ∧ (∀ x, dot m x = e → C'.outv x = C.outv x) ∧
    C'.mu + k ≤ C.mu ∧ C'.sz < C.sz

theorem out_gate_outv {C : Ckt n} {k : ℕ} (h : C.out = .g k) (x : Pt n) :
    C.outv x = xor (val C x k) C.neg := by
  unfold Ckt.outv; rw [h]; rfl

theorem sz_sdiff {G Z : Finset ℕ} (h : Z ⊆ G) : (G \ Z).card + Z.card = G.card :=
  Finset.card_sdiff_add_card_eq_card h

theorem kill_red2 {C : Ckt n} (hW : WF C) {k : ℕ} (hk : k ∈ C.G)
    (hr : ∀ k' ∈ C.G, ¬ (C.gate k').reads (.g k)) (ho : C.out ≠ .g k) : Red2 C (C.kill k) := by
  have hs : (C.kill k).sz < C.sz := Finset.card_erase_lt_of_mem hk
  have hp : (C.kill k).np ≤ C.np := by
    apply np_le
    intro s hs
    obtain ⟨hp, ⟨k', hk', _, hr'⟩ | ho'⟩ := mem_ports_kill hs
    · exact mem_ports.mpr ⟨hp, Or.inl ⟨k', hk', hr'⟩⟩
    · exact mem_ports.mpr ⟨hp, Or.inr ho'⟩
  refine ⟨kill_WF hW hr ho, fun x => kill_outv C k x, ?_, hs⟩
  unfold Ckt.mu; omega

theorem hvσ {C : Ckt n} (mσ : Pt n) (e : Bool) (x : Pt n) (hx : dot mσ x = e) :
    sv x (val C x) (.p mσ) = xor (sv x (val C x) (.c e)) false := by
  show dot mσ x = xor e false
  rw [hx]; simp

/-- Making a port constant on its hyperplane. -/
theorem sub1 {C : Ckt n} (hW : WF C) (mσ : Pt n) (e : Bool) :
    WF (C.sub (.p mσ) (.c e) false) ∧
    (∀ x, dot mσ x = e → (C.sub (.p mσ) (.c e) false).outv x = C.outv x) ∧
    (∀ s ∈ ports (C.sub (.p mσ) (.c e) false), s ∈ ports C ∧ s ≠ .p mσ) := by
  refine ⟨sub_WF hW false (TOk_c _ _ _), fun x hx => sub_outv hW false (TOk_c _ _ _) x (hvσ mσ e x hx), ?_⟩
  intro s hs
  rcases mem_ports_sub hs with h | h
  · exact h
  · have := (mem_ports.mp hs).1
    rw [h] at this
    exact absurd this (by simp [Src.isP])

theorem ports_byp_c {C : Ckt n} {g : ℕ} {c b : Bool} {s : Src n}
    (hs : s ∈ ports (C.byp g (.c c) b)) :
    s.isP = true ∧ ((∃ k ∈ C.G, k ≠ g ∧ (C.gate k).reads s) ∨ s = C.out) := by
  rcases mem_ports_byp hs with h | h
  · exact h
  · have := (mem_ports.mp hs).1
    rw [h] at this
    exact absurd this (by simp [Src.isP])

theorem ports_byp_c' {C : Ckt n} {g : ℕ} {c b : Bool} {s : Src n}
    (hs : s ∈ ports (C.byp g (.c c) b)) : s ∈ ports C := by
  obtain ⟨hp, ⟨k, hk, _, hr⟩ | ho⟩ := ports_byp_c hs
  · exact mem_ports.mpr ⟨hp, Or.inl ⟨k, hk, hr⟩⟩
  · exact mem_ports.mpr ⟨hp, Or.inr ho⟩

/-- The other side of the hyperplane: the gate reading the port has a constant input. -/
theorem ctrl0 {C : Ckt n} (hW : WF C) {P : ℕ} (hP : P ∈ C.G) (mσ : Pt n)
    (hr : (C.gate P).reads (.p mσ)) (e : Bool) : StepOn C mσ e 0 := by
  right
  obtain ⟨hW1, ho1, hp1⟩ := sub1 hW mσ e
  have hsub : ({P} : Finset ℕ) ⊆ (C.sub (.p mσ) (.c e) false).G := by
    intro z hz; rw [Finset.mem_singleton] at hz; subst hz; exact hP
  have ht : ∀ z ∈ ({P} : Finset ℕ), touched (C.sub (.p mσ) (.c e) false) z := by
    intro z hz; rw [Finset.mem_singleton] at hz; subst hz
    exact ⟨e, Gate.sub_reads_t hr⟩
  obtain ⟨C', hW', ho', hG', hp'⟩ := lemT 1 _ {P} (Finset.card_singleton P) hW1 hsub ht
  have hsz : C'.sz + 1 = C.sz := by
    unfold Ckt.sz; rw [hG']
    have := sz_sdiff hsub
    rw [Finset.card_singleton] at this
    exact this
  have hnp : C'.np ≤ C.np := np_le fun s hs => (hp1 s (hp' s hs)).1
  refine ⟨C', hW', fun x hx => (ho' x).trans (ho1 x hx), ?_, ?_⟩
  · unfold Ckt.mu; omega
  · omega

/-- The port has a second reader: three gates and the port go. -/
theorem ctrl2 {C : Ckt n} (hW : WF C)
    (hN4 : ∀ k ∈ C.G, C.out ≠ .g k → ∃ k' ∈ C.G, (C.gate k').reads (.g k))
    {P : ℕ} (hP : P ∈ C.G) (mσ : Pt n) (hr : (C.gate P).reads (.p mσ)) (e c0 : Bool)
    (hc1 : ∀ x, val (C.sub (.p mσ) (.c e) false) x P = c0)
    {R : ℕ} (hR : R ∈ C.G) (hRP : R ≠ P) (hRr : (C.gate R).reads (.p mσ)) :
    StepOn C mσ e 4 := by
  obtain ⟨hW1, ho1, hp1⟩ := sub1 hW mσ e
  have hTO : TOk (C.sub (.p mσ) (.c e) false) (.g P) (.c c0) := TOk_c _ _ _
  have hW2 : WF ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false) := byp_WF hW1 false hTO
  have ho2 : ∀ x, ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).outv x =
      (C.sub (.p mσ) (.c e) false).outv x :=
    fun x => byp_outv hW1 false hTO x (by rw [hc1 x]; simp [sv])
  have hG2 : ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).G = C.G.erase P := rfl
  have hp2 : ∀ s ∈ ports ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false),
      s ∈ ports C ∧ s ≠ .p mσ := fun s hs => hp1 s (ports_byp_c' hs)
  have hσ : (.p mσ : Src n) ∈ ports C := mem_ports.mpr ⟨rfl, Or.inl ⟨P, hP, hr⟩⟩
  have t2 : ∀ k, (C.gate k).reads (.p mσ) →
      touched ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false) k := by
    intro k hk
    refine ⟨e, ?_⟩
    show (((C.gate k).sub (.p mσ) (.c e) false).sub (.g P) (.c c0) false).reads (.c e)
    exact Gate.sub_reads_of_ne (Gate.sub_reads_t hk) (by intro h; cases h)
  have t2' : ∀ k, (C.gate k).reads (.g P) →
      touched ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false) k := by
    intro k hk
    refine ⟨c0, ?_⟩
    show (((C.gate k).sub (.p mσ) (.c e) false).sub (.g P) (.c c0) false).reads (.c c0)
    exact Gate.sub_reads_t (Gate.sub_reads_of_ne hk (by intro h; cases h))
  have hsz2 : (C.G.erase P).card + 1 = C.G.card := by
    rw [Finset.card_erase_of_mem hP]
    have : 0 < C.G.card := Finset.card_pos.mpr ⟨P, hP⟩
    omega
  by_cases hout : C.out = .g P
  · left
    refine ⟨xor c0 C.neg, fun x hx => ?_⟩
    rw [out_gate_outv hout, ← sub_val hW false (TOk_c _ _ _) x (hvσ mσ e x hx) P hP, hc1]
  · obtain ⟨Q0, hQ0, hQ0r⟩ := hN4 P hP hout
    by_cases hex : ∃ Q ∈ C.G, (C.gate Q).reads (.g P) ∧ Q ≠ R
    · obtain ⟨Q, hQ, hQr, hQR⟩ := hex
      right
      have hQP : Q ≠ P := fun h => by subst h; exact lt_irrefl _ (hW.lt Q hQ Q hQr).1
      have hsub : ({Q, R} : Finset ℕ) ⊆ ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).G := by
        intro z hz
        rw [hG2]
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hQP, hQ⟩
        · exact Finset.mem_erase.mpr ⟨hRP, hR⟩
      have ht : ∀ z ∈ ({Q, R} : Finset ℕ),
          touched ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false) z := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact t2' _ hQr
        · exact t2 _ hRr
      obtain ⟨C', hW', ho', hG', hp'⟩ := lemT 2 _ {Q, R} (Finset.card_pair hQR) hW2 hsub ht
      have hsz : C'.sz + 3 = C.sz := by
        unfold Ckt.sz; rw [hG']
        have := sz_sdiff hsub
        rw [Finset.card_pair hQR, hG2] at this
        rw [hG2]; omega
      have hnp : C'.np + 1 ≤ C.np := np_lt1 _ hσ fun s hs => hp2 s (hp' s hs)
      refine ⟨C', hW', fun x hx => ((ho' x).trans (ho2 x)).trans (ho1 x hx), ?_, ?_⟩
      · unfold Ckt.mu; omega
      · omega
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_3
    · push Not at hex
      have hRg : (C.gate R).reads (.g P) := by
        have := hex Q0 hQ0 hQ0r
        rw [← this]; exact hQ0r
      have hPR : P < R := (hW.lt R hR P hRg).1
      -- both inputs of R are constants now
      have hcc : ∃ ca cb, (((C.gate R).sub (.p mσ) (.c e) false).sub (.g P) (.c c0) false).a = .c ca ∧
          (((C.gate R).sub (.p mσ) (.c e) false).sub (.g P) (.c c0) false).b = .c cb := by
        rcases hRr with h1 | h1 <;> rcases hRg with h2 | h2
        · rw [h1] at h2; cases h2
        · exact ⟨e, c0, by simp [Gate.sub, h1], by simp [Gate.sub, h1, h2]⟩
        · exact ⟨c0, e, by simp [Gate.sub, h1, h2], by simp [Gate.sub, h1]⟩
        · rw [h1] at h2; cases h2
      obtain ⟨ca, cb, hca, hcb⟩ := hcc
      have hR2 : R ∈ ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).G := by
        rw [hG2]; exact Finset.mem_erase.mpr ⟨hRP, hR⟩
      have hvR : ∀ x, val ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false) x R =
          (((C.gate R).sub (.p mσ) (.c e) false).sub (.g P) (.c c0) false).op ca cb := by
        intro x
        rw [val_eq]
        have eg : ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).gate R =
            ((C.gate R).sub (.p mσ) (.c e) false).sub (.g P) (.c c0) false := rfl
        rw [eg, hca, hcb]; rfl
      generalize hr0 : (((C.gate R).sub (.p mσ) (.c e) false).sub (.g P) (.c c0) false).op ca cb = r
        at hvR
      have hTO3 : TOk ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false) (.g R) (.c r) :=
        TOk_c _ _ _
      have hW3 := byp_WF hW2 false hTO3
      have ho3 : ∀ x, (((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).byp R (.c r) false).outv x
          = ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).outv x :=
        fun x => byp_outv hW2 false hTO3 x (by rw [hvR x]; simp [sv])
      by_cases hout2 : C.out = .g R
      · left
        refine ⟨xor r C.neg, fun x hx => ?_⟩
        have e0 : (C.sub (.p mσ) (.c e) false).out = .g R := by
          show (if C.out = .p mσ then (.c e) else C.out) = _
          rw [hout2]; exact ifn (by intro h; cases h)
        have e0n : (C.sub (.p mσ) (.c e) false).neg = C.neg := by
          show (if C.out = .p mσ then xor C.neg false else C.neg) = _
          rw [hout2]; exact ifn (by intro h; cases h)
        have e1 : ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).out = .g R := by
          show (if (C.sub (.p mσ) (.c e) false).out = .g P then (.c c0)
            else (C.sub (.p mσ) (.c e) false).out) = _
          rw [e0]; exact ifn (fun h => hRP (Src.g.inj h))
        have e2 : ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).neg = C.neg := by
          show (if (C.sub (.p mσ) (.c e) false).out = .g P
            then xor (C.sub (.p mσ) (.c e) false).neg false
            else (C.sub (.p mσ) (.c e) false).neg) = _
          rw [e0, e0n]; exact ifn (fun h => hRP (Src.g.inj h))
        rw [← ho1 x hx, ← ho2 x, out_gate_outv e1, hvR, e2]
      · right
        obtain ⟨S, hS, hSr⟩ := hN4 R hR hout2
        have hRS : R < S := (hW.lt S hS R hSr).1
        have hS3 : S ∈ (((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).byp R (.c r) false).G := by
          show S ∈ (C.G.erase P).erase R
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hS⟩⟩
        have hsub : ({S} : Finset ℕ) ⊆
            (((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).byp R (.c r) false).G := by
          intro z hz; rw [Finset.mem_singleton] at hz; subst hz; exact hS3
        have ht : ∀ z ∈ ({S} : Finset ℕ),
            touched (((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).byp R (.c r) false) z := by
          intro z hz; rw [Finset.mem_singleton] at hz; subst hz
          refine ⟨r, ?_⟩
          show ((((C.gate z).sub (.p mσ) (.c e) false).sub (.g P) (.c c0) false).sub (.g R)
            (.c r) false).reads (.c r)
          refine Gate.sub_reads_t (Gate.sub_reads_of_ne (Gate.sub_reads_of_ne hSr ?_) ?_)
          · intro h; cases h
          · intro h; cases h; exact hRP rfl
        obtain ⟨C', hW', ho', hG', hp'⟩ := lemT 1 _ {S} (Finset.card_singleton S) hW3 hsub ht
        have hG3 : (((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).byp R (.c r) false).G
            = (C.G.erase P).erase R := rfl
        have hsz : C'.sz + 3 = C.sz := by
          unfold Ckt.sz; rw [hG']
          have := sz_sdiff hsub
          rw [Finset.card_singleton, hG3] at this
          have h3 : ((C.G.erase P).erase R).card + 1 = (C.G.erase P).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hRP, hR⟩)]
            have : 0 < (C.G.erase P).card :=
              Finset.card_pos.mpr ⟨R, Finset.mem_erase.mpr ⟨hRP, hR⟩⟩
            omega
          rw [hG3]; omega
        have hnp : C'.np + 1 ≤ C.np :=
          np_lt1 _ hσ fun s hs => hp2 s (ports_byp_c' (hp' s hs))
        refine ⟨C', hW', fun x hx =>
          (((ho' x).trans (ho3 x)).trans (ho2 x)).trans (ho1 x hx), ?_, ?_⟩
        · unfold Ckt.mu; omega
        · omega

/-- Both ports of the gate are read by it alone: two gates and two ports go. -/
theorem ctrl3 {C : Ckt n} (hW : WF C)
    (hN4 : ∀ k ∈ C.G, C.out ≠ .g k → ∃ k' ∈ C.G, (C.gate k').reads (.g k))
    {P : ℕ} (hP : P ∈ C.G) (mσ : Pt n) (hr : (C.gate P).reads (.p mσ)) (e c0 : Bool)
    (hc1 : ∀ x, val (C.sub (.p mσ) (.c e) false) x P = c0)
    (mτ : Pt n) (hrτ : (C.gate P).reads (.p mτ)) (hne : mσ ≠ mτ)
    (honly : ∀ k ∈ C.G, (C.gate k).reads (.p mτ) → k = P) (hoτ : C.out ≠ .p mτ) :
    StepOn C mσ e 4 := by
  obtain ⟨hW1, ho1, hp1⟩ := sub1 hW mσ e
  have hTO : TOk (C.sub (.p mσ) (.c e) false) (.g P) (.c c0) := TOk_c _ _ _
  have hW2 : WF ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false) := byp_WF hW1 false hTO
  have ho2 : ∀ x, ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).outv x =
      (C.sub (.p mσ) (.c e) false).outv x :=
    fun x => byp_outv hW1 false hTO x (by rw [hc1 x]; simp [sv])
  have hG2 : ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).G = C.G.erase P := rfl
  have hσ : (.p mσ : Src n) ∈ ports C := mem_ports.mpr ⟨rfl, Or.inl ⟨P, hP, hr⟩⟩
  have hτ : (.p mτ : Src n) ∈ ports C := mem_ports.mpr ⟨rfl, Or.inl ⟨P, hP, hrτ⟩⟩
  have hp2 : ∀ s ∈ ports ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false),
      s ∈ ports C ∧ s ≠ .p mσ ∧ s ≠ .p mτ := by
    intro s hs
    obtain ⟨hp, ⟨k, hk, hkP, hrk⟩ | ho⟩ := ports_byp_c hs
    · have hrk' : ((C.gate k).sub (.p mσ) (.c e) false).reads s := hrk
      rcases Gate.reads_sub hrk' with ⟨h1, h2⟩ | ⟨h1, _⟩
      · refine ⟨mem_ports.mpr ⟨hp, Or.inl ⟨k, hk, h1⟩⟩, h2, ?_⟩
        intro h
        rw [h] at h1
        exact hkP (honly k hk h1)
      · rw [h1] at hp
        exact absurd hp (by simp [Src.isP])
    · have ho' : s = if C.out = .p mσ then (.c e) else C.out := ho
      by_cases h0 : C.out = .p mσ
      · rw [ifp h0] at ho'; rw [ho'] at hp; exact absurd hp (by simp [Src.isP])
      · rw [ifn h0] at ho'
        exact ⟨mem_ports.mpr ⟨hp, Or.inr ho'⟩, fun e => h0 (ho' ▸ e), fun e => hoτ (ho' ▸ e)⟩
  have hsz2 : (C.G.erase P).card + 1 = C.G.card := by
    rw [Finset.card_erase_of_mem hP]
    have : 0 < C.G.card := Finset.card_pos.mpr ⟨P, hP⟩
    omega
  by_cases hout : C.out = .g P
  · left
    refine ⟨xor c0 C.neg, fun x hx => ?_⟩
    rw [out_gate_outv hout, ← sub_val hW false (TOk_c _ _ _) x (hvσ mσ e x hx) P hP, hc1]
  · obtain ⟨Q, hQ, hQr⟩ := hN4 P hP hout
    right
    have hQP : Q ≠ P := fun h => by subst h; exact lt_irrefl _ (hW.lt Q hQ Q hQr).1
    have hsub : ({Q} : Finset ℕ) ⊆ ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).G := by
      intro z hz; rw [Finset.mem_singleton] at hz; subst hz
      rw [hG2]; exact Finset.mem_erase.mpr ⟨hQP, hQ⟩
    have ht : ∀ z ∈ ({Q} : Finset ℕ),
        touched ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false) z := by
      intro z hz; rw [Finset.mem_singleton] at hz; subst hz
      refine ⟨c0, ?_⟩
      show (((C.gate z).sub (.p mσ) (.c e) false).sub (.g P) (.c c0) false).reads (.c c0)
      exact Gate.sub_reads_t (Gate.sub_reads_of_ne hQr (by intro h; cases h))
    obtain ⟨C', hW', ho', hG', hp'⟩ := lemT 1 _ {Q} (Finset.card_singleton Q) hW2 hsub ht
    have hsz : C'.sz + 2 = C.sz := by
      unfold Ckt.sz; rw [hG']
      have := sz_sdiff hsub
      rw [Finset.card_singleton, hG2] at this
      rw [hG2]; omega
    have hnp : C'.np + 2 ≤ C.np :=
      np_lt2 _ _ hσ hτ (fun h => hne (Src.p.inj h)) fun s hs => hp2 s (hp' s hs)
    refine ⟨C', hW', fun x hx => ((ho' x).trans (ho2 x)).trans (ho1 x hx), ?_, ?_⟩
    · unfold Ckt.mu; omega
    · omega

/-- **The step lemma.** A well-formed circuit is affine, or can be reduced with no restriction,
or has a hyperplane on which four units of the measure go. -/
theorem step (C : Ckt n) (hW : WF C) :
    (∃ m c, ∀ x, C.outv x = xor (dot m x) c) ∨ (∃ C', Red2 C C') ∨
    (∃ m e, StepOn C m e 4 ∧ StepOn C m (!e) 0) := by
  cases hout : C.out with
  | c b =>
    left
    refine ⟨fun _ => false, xor b C.neg, fun x => ?_⟩
    unfold Ckt.outv; rw [hout, dot_zero]; simp [sv]
  | p m =>
    left
    exact ⟨m, C.neg, fun x => by unfold Ckt.outv; rw [hout]; rfl⟩
  | g o =>
    right
    have ho : o ∈ C.G := hW.out o hout
    by_cases hgar : ∃ k ∈ C.G, (∀ k' ∈ C.G, ¬ (C.gate k').reads (.g k)) ∧ C.out ≠ .g k
    · obtain ⟨k, hk, h1, h2⟩ := hgar
      exact Or.inl ⟨_, kill_red2 hW hk h1 h2⟩
    have hN4 : ∀ k ∈ C.G, C.out ≠ .g k → ∃ k' ∈ C.G, (C.gate k').reads (.g k) := by
      intro k hk hne
      by_contra hcon
      push Not at hcon
      exact hgar ⟨k, hk, hcon, hne⟩
    have hne : C.G.Nonempty := ⟨o, ho⟩
    obtain ⟨P, hP, hmin⟩ : ∃ P ∈ C.G, ∀ k ∈ C.G, P ≤ k :=
      ⟨C.G.min' hne, Finset.min'_mem _ _, fun k hk => Finset.min'_le _ _ hk⟩
    have hng : ∀ j, ¬ (C.gate P).reads (.g j) := fun j hj => by
      have h1 := hW.lt P hP j hj
      have h2 := hmin j h1.2
      omega
    cases ha : (C.gate P).a with
    | g j => exact absurd (Or.inl ha) (hng j)
    | c ca =>
      obtain ⟨t, b, h1, h2, _⟩ := touched_byp hW hP ⟨ca, Or.inl ha⟩
      exact Or.inl ⟨_, byp_red2 hW hP b h1 h2⟩
    | p ma =>
      cases hb : (C.gate P).b with
      | g j => exact absurd (Or.inr hb) (hng j)
      | c cb =>
        obtain ⟨t, b, h1, h2, _⟩ := touched_byp hW hP ⟨cb, Or.inr hb⟩
        exact Or.inl ⟨_, byp_red2 hW hP b h1 h2⟩
      | p mb =>
        have hval : ∀ x, val C x P = (C.gate P).op (dot ma x) (dot mb x) := by
          intro x; rw [val_eq, ha, hb]; rfl
        by_cases hab : ma = mb
        · subst hab
          rcases unary (fun v => (C.gate P).op v v) with ⟨e, he⟩ | ⟨e, he⟩
          · have he' : ∀ v, (C.gate P).op v v = e := he
            exact Or.inl ⟨_, byp_red2 hW hP false (TOk_c C _ e)
              (fun x => by rw [hval, he']; simp [sv])⟩
          · have he' : ∀ v, (C.gate P).op v v = xor v e := he
            exact Or.inl ⟨_, byp_red2 hW hP e (TOk_p C _ ma)
              (fun x => by rw [hval, he']; rfl)⟩
        · rcases classify (C.gate P).op with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ |
            ⟨a0, b0, c0, he⟩
          · exact Or.inl ⟨_, byp_red2 hW hP false (TOk_c C _ e)
              (fun x => by rw [hval, he]; simp [sv])⟩
          · exact Or.inl ⟨_, byp_red2 hW hP e (TOk_p C _ ma)
              (fun x => by rw [hval, he]; rfl)⟩
          · exact Or.inl ⟨_, byp_red2 hW hP e (TOk_p C _ mb)
              (fun x => by rw [hval, he]; rfl)⟩
          · exact Or.inl ⟨_, byp_red2 hW hP e (TOk_p C _ (mxor ma mb))
              (fun x => by
                rw [hval, he]
                show _ = xor (dot (mxor ma mb) x) e
                rw [dot_mxor])⟩
          · right
            have hra : (C.gate P).reads (.p ma) := Or.inl ha
            have hrb : (C.gate P).reads (.p mb) := Or.inr hb
            have hab' : ¬ mb = ma := fun h => hab h.symm
            have hca : ∀ x, val (C.sub (.p ma) (.c a0) false) x P = c0 := by
              intro x
              rw [val_eq]
              have eg : (C.sub (.p ma) (.c a0) false).gate P =
                  (C.gate P).sub (.p ma) (.c a0) false := rfl
              rw [eg]
              simp [Gate.sub, ha, hb, rd, he, hab']
            have hcb : ∀ x, val (C.sub (.p mb) (.c b0) false) x P = c0 := by
              intro x
              rw [val_eq]
              have eg : (C.sub (.p mb) (.c b0) false).gate P =
                  (C.gate P).sub (.p mb) (.c b0) false := rfl
              rw [eg]
              simp [Gate.sub, ha, hb, rd, he, hab]
            by_cases h1 : ∃ R ∈ C.G, R ≠ P ∧ (C.gate R).reads (.p ma)
            · obtain ⟨R, hR, hRP, hRr⟩ := h1
              exact ⟨ma, a0, ctrl2 hW hN4 hP ma hra a0 c0 hca hR hRP hRr, ctrl0 hW hP ma hra _⟩
            by_cases h2 : ∃ R ∈ C.G, R ≠ P ∧ (C.gate R).reads (.p mb)
            · obtain ⟨R, hR, hRP, hRr⟩ := h2
              exact ⟨mb, b0, ctrl2 hW hN4 hP mb hrb b0 c0 hcb hR hRP hRr, ctrl0 hW hP mb hrb _⟩
            · refine ⟨ma, a0, ctrl3 hW hN4 hP ma hra a0 c0 hca mb hrb hab ?_ (by rw [hout]; intro h; cases h),
                ctrl0 hW hP ma hra _⟩
              intro k hk hrk
              by_contra hkP
              exact h2 ⟨k, hk, hkP, hrk⟩
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_4

end SP91

namespace SP91

variable {n : ℕ}

/-- The solution set of a list of linear constraints `dot m x = c`. -/
def Sol (K : List (Pt n × Bool)) : Set (Pt n) := {x | ∀ q ∈ K, dot q.1 x = q.2}

private theorem wm__gh_jkivilin_e4363736_4 : True := trivial

theorem mem_Sol_cons {q : Pt n × Bool} {K : List (Pt n × Bool)} {x : Pt n} :
    x ∈ Sol (q :: K) ↔ dot q.1 x = q.2 ∧ x ∈ Sol K := by
  unfold Sol
  simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]

/-- Affine disperser for dimension `d`, in constraint form: `f` is not constant on any
nonempty solution set of at most `n - d` linear constraints. -/
def Disp (n d : ℕ) (f : Pt n → Bool) : Prop :=
  ∀ K : List (Pt n × Bool), K.length + d ≤ n → ∀ x ∈ Sol K, ∃ y ∈ Sol K, f y ≠ f x

/-- The bound for port circuits that compute `f` on the solution set of `K`. -/
theorem port_bound {d : ℕ} {f : Pt n → Bool} (hf : Disp n d f) :
    ∀ (T : ℕ) (C : Ckt n) (K : List (Pt n × Bool)), C.mu + C.sz < T → WF C →
      (∃ x, x ∈ Sol K) → (∀ x ∈ Sol K, C.outv x = f x) →
      4 * n ≤ C.mu + 4 * d + 4 * K.length := by
  intro T
  induction T with
  | zero => intro C K h; omega
  | succ T ih =>
    intro C K hT hW hne hC
    by_cases hK : n ≤ d + K.length
    · omega
    obtain ⟨x0, hx0⟩ := hne
    rcases step C hW with ⟨m, c, h⟩ | ⟨C', hW', ho', hmu, hsz⟩ | ⟨m, e, h4, h0⟩
    · exfalso
      have hx0' : x0 ∈ Sol ((m, dot m x0) :: K) := mem_Sol_cons.mpr ⟨rfl, hx0⟩
      obtain ⟨y, hy, hne⟩ := hf ((m, dot m x0) :: K) (by simp only [List.length_cons]; omega)
        x0 hx0'
      obtain ⟨hy1, hy2⟩ := mem_Sol_cons.mp hy
      apply hne
      rw [← hC y hy2, ← hC x0 hx0, h, h]
      have : dot m y = dot m x0 := hy1
      rw [this]
    · have := ih C' K (by omega) hW' ⟨x0, hx0⟩ (fun x hx => (ho' x).trans (hC x hx))
      omega
    · by_cases hx : ∃ x ∈ Sol K, dot m x = e
      · obtain ⟨x1, hx1, hx1e⟩ := hx
        have hx1' : x1 ∈ Sol ((m, e) :: K) := mem_Sol_cons.mpr ⟨hx1e, hx1⟩
        rcases h4 with ⟨c, hc⟩ | ⟨C', hW', ho', hmu, hsz⟩
        · exfalso
          obtain ⟨y, hy, hne⟩ := hf ((m, e) :: K) (by simp only [List.length_cons]; omega)
            x1 hx1'
          obtain ⟨hy1, hy2⟩ := mem_Sol_cons.mp hy
          apply hne
          rw [← hC y hy2, ← hC x1 hx1, hc y hy1, hc x1 hx1e]
        · have := ih C' ((m, e) :: K) (by omega) hW' ⟨x1, hx1'⟩ (fun x hx => by
            obtain ⟨h1, h2⟩ := mem_Sol_cons.mp hx
            exact (ho' x h1).trans (hC x h2))
          simp only [List.length_cons] at this
          omega
      · have hall : ∀ x ∈ Sol K, dot m x = !e := by
          intro x hx'
          have : dot m x ≠ e := fun h => hx ⟨x, hx', h⟩
          revert this
          cases dot m x <;> cases e <;> simp
        rcases h0 with ⟨c, hc⟩ | ⟨C', hW', ho', hmu, hsz⟩
        · exfalso
          obtain ⟨y, hy, hne⟩ := hf K (by omega) x0 hx0
          apply hne
          rw [← hC y hy, ← hC x0 hx0, hc y (hall y hy), hc x0 (hall x0 hx0)]
        · have := ih C' K (by omega) hW' ⟨x0, hx0⟩
            (fun x hx => (ho' x (hall x hx)).trans (hC x hx))
          omega

end SP91

namespace SP91

abbrev HGate := PEqualNP.CircuitLowerBounds.Gate
abbrev HCircuit := PEqualNP.CircuitLowerBounds.Circuit

/-! ## The wires of a house circuit -/

def stepW (w : List Bool) (g : HGate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : HCircuit) (x : List Bool) : C.wires x = C.gates.foldl stepW x := rfl

theorem foldW_length : ∀ (l : List HGate) (w : List Bool),
    (l.foldl stepW w).length = w.length + l.length := by
  intro l
  induction l with
  | nil => intro w; simp
  | cons g l ih =>
    intro w
    rw [List.foldl_cons, ih]
    simp [stepW]; omega

theorem foldW_prefix : ∀ (l : List HGate) (w : List Bool), ∃ t, l.foldl stepW w = w ++ t := by
  intro l
  induction l with
  | nil => intro w; exact ⟨[], by simp⟩
  | cons g l ih =>
    intro w
    obtain ⟨t, ht⟩ := ih (stepW w g)
    refine ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ t, ?_⟩
    rw [List.foldl_cons, ht]
    simp [stepW]

theorem foldW_at (l : List HGate) (w : List Bool) (j : ℕ) (hj : j < l.length) :
    ∃ t, l.foldl stepW w = stepW ((l.take j).foldl stepW w) l[j] ++ t := by
  have e : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  obtain ⟨t, ht⟩ := foldW_prefix (l.drop (j + 1)) (stepW ((l.take j).foldl stepW w) l[j])
  refine ⟨t, ?_⟩
  conv_lhs => rw [e]
  rw [List.foldl_append, List.foldl_cons]
  exact ht

theorem getD_app_lt (A t : List Bool) (i : ℕ) (h : i < A.length) :
    (A ++ t).getD i false = A.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_len (A t : List Bool) (v : Bool) :
    ((A ++ [v]) ++ t).getD A.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (A : List Bool) (i : ℕ) (h : A.length ≤ i) : A.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem house_len (C : HCircuit) (xs : List Bool) :
    (C.wires xs).length = xs.length + C.gates.length := foldW_length _ _

theorem house_in (C : HCircuit) (xs : List Bool) (i : ℕ) (h : i < xs.length) :
    (C.wires xs).getD i false = xs.getD i false := by
  obtain ⟨t, ht⟩ := foldW_prefix C.gates xs
  rw [wires_eq, ht]
  exact getD_app_lt _ _ _ h

theorem house_wire (C : HCircuit) (xs : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires xs).getD (xs.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i =>
        if i < xs.length + j then (C.wires xs).getD i false else false) := by
  obtain ⟨t, ht⟩ := foldW_at C.gates xs j hj
  have hlen : ((C.gates.take j).foldl stepW xs).length = xs.length + j := by
    rw [foldW_length, List.length_take, Nat.min_eq_left (le_of_lt hj)]
  generalize (C.gates.take j).foldl stepW xs = W at ht hlen
  have es : stepW W C.gates[j] =
      W ++ [C.gates[j].op.eval (C.gates[j].inputs.map fun i => W.getD i false)] := rfl
  rw [wires_eq, ht, es, ← hlen, getD_app_len]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hi : i < W.length
  · rw [ifp hi, List.append_assoc, getD_app_lt _ _ _ hi]
  · rw [ifn hi]
    exact getD_ge _ _ (by omega)

/-! ## From a house circuit to a port circuit -/

variable {n : ℕ}

def single (i : Fin n) : Pt n := fun t => decide (t = i)

/-- The source for wire `i` as seen by gate `j`. -/
def srcOf (n j i : ℕ) : Src n :=
  if h : i < n then .p (single ⟨i, h⟩) else if i < n + j then .g (i - n) else .c false

def gateOf (n j : ℕ) (g : HGate) : Gate n :=
  match g.inputs with
  | [] => ⟨fun _ _ => g.op.eval [], .c false, .c false⟩
  | [i] => ⟨fun u _ => g.op.eval [u], srcOf n j i, .c false⟩
  | i :: i' :: _ => ⟨fun u v => g.op.eval [u, v], srcOf n j i, srcOf n j i'⟩

def conv (n : ℕ) (C : HCircuit) : Ckt n where
  G := Finset.range C.gates.length
  gate := fun j => gateOf n j (C.gates.getD j ⟨.and, []⟩)
  out := srcOf n C.gates.length C.output
  neg := false

theorem srcOf_g {j i k : ℕ} (h : srcOf n j i = .g k) : k < j := by
  unfold srcOf at h
  by_cases h1 : i < n
  · rw [difp h1] at h; cases h
  · rw [difn h1] at h
    by_cases h2 : i < n + j
    · rw [ifp h2] at h; cases h; omega
    · rw [ifn h2] at h; cases h

theorem srcOf_p {j i : ℕ} (h : (srcOf n j i).isP = true) : ∃ t : Fin n, srcOf n j i = .p (single t) := by
  unfold srcOf at h ⊢
  by_cases h1 : i < n
  · rw [difp h1]; exact ⟨_, rfl⟩
  · rw [difn h1] at h
    by_cases h2 : i < n + j
    · rw [ifp h2] at h; simp [Src.isP] at h
    · rw [ifn h2] at h; simp [Src.isP] at h

theorem gateOf_src (j : ℕ) (g : HGate) (s : Src n) (h : (gateOf n j g).reads s) :
    s = .c false ∨ ∃ i, s = srcOf n j i := by
  unfold gateOf Gate.reads at h
  rcases hgi : g.inputs with _ | ⟨i, _ | ⟨i', l⟩⟩
  · rw [hgi] at h; dsimp only at h
    rcases h with h | h <;> exact Or.inl h.symm
  · rw [hgi] at h; dsimp only at h
    rcases h with h | h
    · exact Or.inr ⟨i, h.symm⟩
    · exact Or.inl h.symm
  · rw [hgi] at h; dsimp only at h
    rcases h with h | h
    · exact Or.inr ⟨i, h.symm⟩
    · exact Or.inr ⟨i', h.symm⟩

theorem conv_WF (C : HCircuit) : WF (conv n C) := by
  constructor
  · intro k hk j hr
    have hk' : k < C.gates.length := Finset.mem_range.mp hk
    rcases gateOf_src k _ _ hr with h | ⟨i, h⟩
    · cases h
    · have := srcOf_g h.symm
      exact ⟨this, Finset.mem_range.mpr (by omega)⟩
  · intro j hj
    exact Finset.mem_range.mpr (srcOf_g hj)

theorem conv_np (C : HCircuit) : (conv n C).np ≤ n := by
  unfold Ckt.np
  have hsub : ports (conv n C) ⊆ Finset.univ.image (fun t : Fin n => (Src.p (single t) : Src n)) := by
    intro s hs
    obtain ⟨hp, ⟨k, _, hr⟩ | ho⟩ := mem_ports.mp hs
    · rcases gateOf_src k _ _ hr with h | ⟨i, h⟩
      · rw [h] at hp; simp [Src.isP] at hp
      · rw [h] at hp
        obtain ⟨t, ht⟩ := srcOf_p hp
        rw [h, ht]
        exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    · have ho' : s = srcOf n C.gates.length C.output := ho
      rw [ho'] at hp
      obtain ⟨t, ht⟩ := srcOf_p hp
      rw [ho', ht]
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  calc (ports (conv n C)).card ≤ (Finset.univ.image (fun t : Fin n => (Src.p (single t) : Src n))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

theorem dot_single' (i : Fin n) (x : Pt n) : dot (single i) x = x i := dot_single i x

/-- The value of a converted source, given the values of the earlier gates. -/
theorem slot (x : Pt n) (v wf : ℕ → Bool) (j i : ℕ)
    (hin : ∀ i (h : i < n), wf i = x ⟨i, h⟩) (hv : ∀ k, k < j → v k = wf (n + k)) :
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_5
    rd x v j (srcOf n j i) = if i < n + j then wf i else false := by
  unfold srcOf
  by_cases h1 : i < n
  · rw [difp h1, ifp (by omega : i < n + j), hin i h1]
    exact dot_single' _ x
  · rw [difn h1]
    by_cases h2 : i < n + j
    · rw [ifp h2, ifp h2]
      have h3 : i - n < j := by omega
      simp only [rd, ifp h3]
      rw [hv _ h3]
      congr 1; omega
    · rw [ifn h2, ifn h2]; rfl

private theorem wm__gh_jkivilin_e4363736_5 : True := trivial

theorem gateOf_eval (g : HGate) (hg : g.inputs.length ≤ 2) (x : Pt n) (v wf : ℕ → Bool) (j : ℕ)
    (hin : ∀ i (h : i < n), wf i = x ⟨i, h⟩) (hv : ∀ k, k < j → v k = wf (n + k)) :
    (gateOf n j g).op (rd x v j (gateOf n j g).a) (rd x v j (gateOf n j g).b) =
      g.op.eval (g.inputs.map fun i => if i < n + j then wf i else false) := by
  unfold gateOf
  rcases hgi : g.inputs with _ | ⟨i, _ | ⟨i', l⟩⟩
  · rfl
  · dsimp only
    rw [slot x v wf j i hin hv]; rfl
  · rw [hgi] at hg
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons a l => simp at hg
    subst hl
    dsimp only
    rw [slot x v wf j i hin hv, slot x v wf j i' hin hv]; rfl

theorem ofFn_getD (x : Pt n) (i : ℕ) (h : i < n) : (List.ofFn x).getD i false = x ⟨i, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem conv_val (C : HCircuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (x : Pt n) :
    ∀ j, j < C.gates.length →
      val (conv n C) x j = (C.wires (List.ofFn x)).getD (n + j) false := by
  have hlen : (List.ofFn x).length = n := by simp
  have hin : ∀ i (h : i < n), (C.wires (List.ofFn x)).getD i false = x ⟨i, h⟩ := by
    intro i h
    rw [house_in C _ i (by rw [hlen]; exact h)]
    exact ofFn_getD x i h
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hw := house_wire C (List.ofFn x) j hj
    rw [hlen] at hw
    rw [hw, val_eq]
    have eg : (conv n C).gate j = gateOf n j C.gates[j] := by
      show gateOf n j (C.gates.getD j ⟨.and, []⟩) = _
      rw [List.getD_eq_getElem _ _ hj]
    rw [eg]
    exact gateOf_eval C.gates[j] (h2 _ (List.getElem_mem hj)) x _
      (fun i => (C.wires (List.ofFn x)).getD i false) j hin
      (fun k hk => ih k hk (by omega))

theorem conv_outv (C : HCircuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (x : Pt n) :
    (conv n C).outv x = C.eval (List.ofFn x) := by
  have hlen : (List.ofFn x).length = n := by simp
  unfold Ckt.outv PEqualNP.CircuitLowerBounds.Circuit.eval
  show xor (sv x (val (conv n C) x) (srcOf n C.gates.length C.output)) false = _
  rw [Bool.xor_false]
  unfold srcOf
  by_cases h1 : C.output < n
  · rw [difp h1, house_in C _ _ (by rw [hlen]; exact h1), ofFn_getD x _ h1]
    exact dot_single' _ x
  · rw [difn h1]
    by_cases h3 : C.output < n + C.gates.length
    · rw [ifp h3]
      show val (conv n C) x (C.output - n) = _
      rw [conv_val C h2 x _ (by omega)]
      congr 1; omega
    · rw [ifn h3]
      symm
      apply getD_ge
      rw [house_len, hlen]; omega

/-- **Demenkov–Kulikov on the house circuits.** A house circuit all of whose gates read at most
two wires (any house operation) and which computes an affine disperser for dimension `d` on
`n` bits has at least `3n - 4d` gates. -/
theorem house_bound (n d : ℕ) (f : Pt n → Bool) (hf : Disp n d f)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hC : ∀ x : Pt n, C.eval (List.ofFn x) = f x) : 3 * n ≤ C.size + 4 * d := by
  have hb := port_bound hf ((conv n C).mu + (conv n C).sz + 1) (conv n C) [] (by omega)
    (conv_WF C) ⟨fun _ => false, by intro q hq; cases hq⟩
    (fun x _ => (conv_outv C h2 x).trans (hC x))
  have hnp := conv_np (n := n) C
  have hsz : (conv n C).sz = C.size := by
    show (Finset.range C.gates.length).card = C.gates.length
    simp
  unfold Ckt.mu at hb
  simp only [List.length_nil] at hb
  omega

end SP91

namespace SP91

variable {n : ℕ}

/-- Affine disperser for dimension `d`, in Mathlib's terms: `f` is not constant on any affine
subspace of `F₂^n` whose direction has dimension at least `d`. -/
def IsAffineDisperser (n d : ℕ) (f : (Fin n → ZMod 2) → Bool) : Prop :=
  ∀ A : AffineSubspace (ZMod 2) (Fin n → ZMod 2), (A : Set (Fin n → ZMod 2)).Nonempty →
    d ≤ Module.finrank (ZMod 2) A.direction → ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y

def toZ (x : Pt n) : Fin n → ZMod 2 := fun i => bz (x i)

def ofZ (z : Fin n → ZMod 2) : Pt n := fun i => zb (z i)

theorem bz_zb (a : ZMod 2) : bz (zb a) = a := by
  revert a; decide

theorem zb_bz (b : Bool) : zb (bz b) = b := by
  revert b; decide

theorem bz_and (a b : Bool) : bz (a && b) = bz a * bz b := by
  revert a b; decide

theorem toZ_ofZ (z : Fin n → ZMod 2) : toZ (ofZ z) = z := by
  funext i; exact bz_zb _

/-- The linear form with mask `m`, as a linear map. -/
def lf (m : Pt n) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := fun z => ∑ i, bz (m i) * z i
  map_add' := by
    intro z w
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_eq (m x : Pt n) : dot m x = zb (lf m (toZ x)) := by
  unfold dot
  congr 1
  exact Finset.sum_congr rfl fun i _ => bz_and _ _

/-- All the constraints of `K` as one linear map. -/
def lfK (K : List (Pt n × Bool)) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin K.length → ZMod 2) :=
  LinearMap.pi fun k => lf (K[k]).1

theorem ker_rank (K : List (Pt n × Bool)) :
    n ≤ Module.finrank (ZMod 2) (LinearMap.ker (lfK K)) + K.length := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (lfK K)
  have h2 : Module.finrank (ZMod 2) (LinearMap.range (lfK K)) ≤
      Module.finrank (ZMod 2) (Fin K.length → ZMod 2) := Submodule.finrank_le _
  rw [Module.finrank_fin_fun] at h1 h2
  omega

/-- The Mathlib notion gives the constraint form used in the induction. -/
theorem disp_of_affine {d : ℕ} {f : (Fin n → ZMod 2) → Bool} (hf : IsAffineDisperser n d f) :
    Disp n d (fun x => f (toZ x)) := by
  intro K hK x hx
  have hr := ker_rank K
  have hA := hf (AffineSubspace.mk' (toZ x) (LinearMap.ker (lfK K)))
    ⟨toZ x, AffineSubspace.self_mem_mk' _ _⟩
    (by rw [AffineSubspace.direction_mk']; omega)
  obtain ⟨z1, hz1, z2, hz2, hne⟩ := hA
  have key : ∀ z ∈ AffineSubspace.mk' (toZ x) (LinearMap.ker (lfK K)), ofZ z ∈ Sol K := by
    intro z hz q hq
    rw [AffineSubspace.mem_mk'] at hz
    have hz' : lfK K (z - toZ x) = 0 := LinearMap.mem_ker.mp hz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have h1 := congrFun hz' ⟨k, hk⟩
    have h2 : lf (K[k]).1 (z - toZ x) = 0 := h1
    rw [map_sub, sub_eq_zero] at h2
    rw [dot_eq, toZ_ofZ, h2, ← dot_eq]
    exact hx _ hq
  by_cases h : f z1 = f (toZ x)
  · refine ⟨ofZ z2, key z2 hz2, ?_⟩
    show f (toZ (ofZ z2)) ≠ f (toZ x)
    rw [toZ_ofZ, ← h]
    exact fun e => hne e.symm
  · refine ⟨ofZ z1, key z1 hz1, ?_⟩
    show f (toZ (ofZ z1)) ≠ f (toZ x)
    rw [toZ_ofZ]
    exact h

/-- **Demenkov–Kulikov on the house circuits**, with the Mathlib notion of affine subspace.
If `f` is not constant on any affine subspace of `F₂^n` of dimension at least `d`, then a house
circuit of fan-in at most two (any house operations) that computes `f` has at least `3n - 4d`
gates. -/
theorem dk_house (n d : ℕ) (f : (Fin n → ZMod 2) → Bool) (hf : IsAffineDisperser n d f)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hC : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f (fun i => if x i then 1 else 0)) :
    3 * n ≤ C.size + 4 * d :=
  house_bound n d (fun x => f (toZ x)) (disp_of_affine hf) C h2 hC

end SP91


namespace SP91

variable {n : ℕ}

/-- A circuit of measure zero is constant. -/
theorem const_of_mu_zero {C : Ckt n} (hW : WF C) (h0 : C.mu = 0) (x y : Pt n) : C.outv x = C.outv y := by
  have hsz : C.sz = 0 := by unfold Ckt.mu at h0; omega
  have hnp : C.np = 0 := by unfold Ckt.mu at h0; omega
  have hG : C.G = ∅ := Finset.card_eq_zero.mp hsz
  unfold Ckt.outv
  cases ho : C.out with
  | c b => rfl
  | p m =>
    exfalso
    have : (.p m : Src n) ∈ ports C := mem_ports.mpr ⟨rfl, Or.inr ho.symm⟩
    have hpos : 0 < (ports C).card := Finset.card_pos.mpr ⟨_, this⟩
    unfold Ckt.np at hnp; omega
  | g j =>
    exfalso
    have := hW.out j ho
    rw [hG] at this
    exact absurd this (Finset.notMem_empty _)

/-- The bound for port circuits, with the `+1` of the base case: the measure counts the output
port, and a circuit that is not constant has positive measure. -/
theorem port_bound1 {d : ℕ} {f : Pt n → Bool} (hf : Disp n d f) :
    ∀ (T : ℕ) (C : Ckt n) (K : List (Pt n × Bool)), C.mu + C.sz < T → WF C → K.length + d ≤ n →
      (∃ x, x ∈ Sol K) → (∀ x ∈ Sol K, C.outv x = f x) →
      4 * n + 1 ≤ C.mu + 4 * d + 4 * K.length := by
  intro T
  induction T with
  | zero => intro C K h; omega
  | succ T ih =>
    intro C K hT hW hKd hne hC
    obtain ⟨x0, hx0⟩ := hne
    by_cases hK : n ≤ d + K.length
    · -- the base case: the circuit is not constant on Sol K
      obtain ⟨y, hy, hny⟩ := hf K hKd x0 hx0
      have hpos : 1 ≤ C.mu := by
        by_contra h0
        apply hny
        rw [← hC y hy, ← hC x0 hx0]
        exact const_of_mu_zero hW (by omega) y x0
      omega
    rcases step C hW with ⟨m, c, h⟩ | ⟨C', hW', ho', hmu, hsz⟩ | ⟨m, e, h4, h0⟩
    · exfalso
      have hx0' : x0 ∈ Sol ((m, dot m x0) :: K) := mem_Sol_cons.mpr ⟨rfl, hx0⟩
      obtain ⟨y, hy, hne⟩ := hf ((m, dot m x0) :: K) (by simp only [List.length_cons]; omega)
        x0 hx0'
      obtain ⟨hy1, hy2⟩ := mem_Sol_cons.mp hy
      apply hne
      rw [← hC y hy2, ← hC x0 hx0, h, h]
      have : dot m y = dot m x0 := hy1
      rw [this]
    · have := ih C' K (by omega) hW' hKd ⟨x0, hx0⟩ (fun x hx => (ho' x).trans (hC x hx))
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_6
      omega
    · by_cases hx : ∃ x ∈ Sol K, dot m x = e
      · obtain ⟨x1, hx1, hx1e⟩ := hx
        have hx1' : x1 ∈ Sol ((m, e) :: K) := mem_Sol_cons.mpr ⟨hx1e, hx1⟩
        rcases h4 with ⟨c, hc⟩ | ⟨C', hW', ho', hmu, hsz⟩
        · exfalso
          obtain ⟨y, hy, hne⟩ := hf ((m, e) :: K) (by simp only [List.length_cons]; omega)
            x1 hx1'
          obtain ⟨hy1, hy2⟩ := mem_Sol_cons.mp hy
          apply hne
          rw [← hC y hy2, ← hC x1 hx1, hc y hy1, hc x1 hx1e]
        · have := ih C' ((m, e) :: K) (by omega) hW' (by simp only [List.length_cons]; omega)
            ⟨x1, hx1'⟩ (fun x hx => by
              obtain ⟨h1, h2⟩ := mem_Sol_cons.mp hx
              exact (ho' x h1).trans (hC x h2))
          simp only [List.length_cons] at this
          omega
      · have hall : ∀ x ∈ Sol K, dot m x = !e := by
          intro x hx'
          have : dot m x ≠ e := fun h => hx ⟨x, hx', h⟩
          revert this
          cases dot m x <;> cases e <;> simp
        rcases h0 with ⟨c, hc⟩ | ⟨C', hW', ho', hmu, hsz⟩
        · exfalso
          obtain ⟨y, hy, hne⟩ := hf K hKd x0 hx0
          apply hne
          rw [← hC y hy, ← hC x0 hx0, hc y (hall y hy), hc x0 (hall x0 hx0)]
        · have := ih C' K (by omega) hW' hKd ⟨x0, hx0⟩
            (fun x hx => (ho' x (hall x hx)).trans (hC x hx))
          omega

/-- The house bound with the `+1`. -/
theorem house_bound1 (n d : ℕ) (f : Pt n → Bool) (hf : Disp n d f)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hC : ∀ x : Pt n, C.eval (List.ofFn x) = f x) : 3 * n + 1 ≤ C.size + 4 * d := by
  by_cases hd : d ≤ n
  · have hb := port_bound1 hf ((conv n C).mu + (conv n C).sz + 1) (conv n C) [] (by omega)
      (conv_WF C) (by simpa using hd) ⟨fun _ => false, by intro q hq; cases hq⟩
      (fun x _ => (conv_outv C h2 x).trans (hC x))
    have hnp := conv_np (n := n) C
    have hsz : (conv n C).sz = C.size := by
      show (Finset.range C.gates.length).card = C.gates.length
      simp
    unfold Ckt.mu at hb
    simp only [List.length_nil] at hb
    omega
  · omega

/-- **Demenkov–Kulikov on the house circuits, with the `+1`:** `3n + 1 ≤ size + 4d`. -/
theorem dk_house1 (n d : ℕ) (f : (Fin n → ZMod 2) → Bool) (hf : IsAffineDisperser n d f)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hC : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f (fun i => if x i then 1 else 0)) :
    3 * n + 1 ≤ C.size + 4 * d :=
  house_bound1 n d (fun x => f (toZ x)) (disp_of_affine hf) C h2 hC

end SP91


set_option linter.unusedSectionVars false


/-!
# Finite differences in characteristic 2
`D δ h x = h (x + δ) + h x`. `Ord h n`: every `n`-fold difference of `h` vanishes
(degree below `n`).
-/

namespace SP92

variable {E : Type*} [AddCommGroup E] {K : Type*} [CommRing K] [CharP K 2]

private theorem wm__gh_jkivilin_e4363736_6 : True := trivial

theorem add_self (a : K) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem eq_of_add_eq_zero {a b : K} (h : a + b = 0) : a = b := by
  have : a = a + (a + b) := by rw [h, add_zero]
  rw [this, ← add_assoc, add_self, zero_add]

/-- The difference of `h` in the direction `δ`. -/
def D (δ : E) (h : E → K) : E → K := fun x => h (x + δ) + h x

/-- Iterated differences; the head of the list is applied last. -/
def Dl (l : List E) (h : E → K) : E → K := l.foldr D h

@[simp] theorem Dl_nil (h : E → K) : Dl ([] : List E) h = h := rfl

@[simp] theorem Dl_cons (δ : E) (l : List E) (h : E → K) : Dl (δ :: l) h = D δ (Dl l h) := rfl

theorem D_zero (δ : E) : D δ (0 : E → K) = 0 := by
  funext x; simp [D]

theorem D_add (δ : E) (f g : E → K) : D δ (f + g) = D δ f + D δ g := by
  funext x; simp only [D, Pi.add_apply]; ring

theorem D_comm (a b : E) (h : E → K) : D a (D b h) = D b (D a h) := by
  funext x
  simp only [D]
  rw [add_right_comm x b a]
  ring

theorem Dl_zero (l : List E) : Dl l (0 : E → K) = 0 := by
  induction l with
  | nil => rfl
  | cons δ l ih => rw [Dl_cons, ih, D_zero]

theorem Dl_add (l : List E) (f g : E → K) : Dl l (f + g) = Dl l f + Dl l g := by
  induction l with
  | nil => rfl
  | cons δ l ih => rw [Dl_cons, Dl_cons, Dl_cons, ih, D_add]

theorem Dl_append (l l' : List E) (h : E → K) : Dl (l ++ l') h = Dl l (Dl l' h) := by
  unfold Dl; rw [List.foldr_append]

theorem D_Dl (δ : E) (l : List E) (h : E → K) : D δ (Dl l h) = Dl l (D δ h) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Dl_cons, Dl_cons, D_comm, ih]

/-- Differences in the directions of `l` and of `l'` commute. -/
theorem Dl_comm (l l' : List E) (h : E → K) : Dl l (Dl l' h) = Dl l' (Dl l h) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Dl_cons, ih, D_Dl, ← Dl_cons]

/-- Every `n`-fold difference vanishes. -/
def Ord (h : E → K) (n : ℕ) : Prop := ∀ l : List E, l.length = n → Dl l h = 0

theorem Ord_zero_iff (h : E → K) : Ord h 0 ↔ h = 0 := by
  constructor
  · intro H; exact H [] rfl
  · intro H l hl
    rw [List.length_eq_zero_iff] at hl
    rw [hl, H]; rfl

theorem Ord_of_zero (n : ℕ) : Ord (0 : E → K) n := fun l _ => Dl_zero l

theorem Ord_succ_iff (h : E → K) (n : ℕ) : Ord h (n + 1) ↔ ∀ δ : E, Ord (D δ h) n := by
  constructor
  · intro H δ l hl
    rw [← D_Dl, ← Dl_cons]
    exact H (δ :: l) (by simp [hl])
  · intro H l hl
    cases l with
    | nil => simp at hl
    | cons δ l =>
      rw [Dl_cons, D_Dl]
      exact H δ l (by simpa using hl)

theorem Ord_succ {h : E → K} {n : ℕ} (H : Ord h n) : Ord h (n + 1) := by
  intro l hl
  cases l with
  | nil => simp at hl
  | cons δ l => rw [Dl_cons, H l (by simpa using hl), D_zero]

theorem Ord_mono {h : E → K} {n n' : ℕ} (H : Ord h n) (hn : n ≤ n') : Ord h n' := by
  induction hn with
  | refl => exact H
  | step _ ih => exact Ord_succ ih

theorem Ord_add {f g : E → K} {n : ℕ} (hf : Ord f n) (hg : Ord g n) : Ord (f + g) n := by
  intro l hl
  rw [Dl_add, hf l hl, hg l hl, add_zero]

theorem D_mul (δ : E) (f g : E → K) :
    D δ (f * g) = D δ f * g + D δ f * D δ g + f * D δ g := by
  funext x
  simp only [D, Pi.add_apply, Pi.mul_apply]
  have h1 : f (x + δ) * g x + f (x + δ) * g x = 0 := add_self _
  have h2 : f x * g (x + δ) + f x * g (x + δ) = 0 := add_self _
  have h3 : f x * g x + f x * g x = 0 := add_self _
  linear_combination (-1 : K) * h1 - h2 - h3

/-- Degrees add under products. -/
theorem Ord_mul : ∀ (n a b : ℕ) (f g : E → K), a + b ≤ n + 1 → Ord f a → Ord g b → Ord (f * g) n := by
  intro n
  induction n with
  | zero =>
    intro a b f g hab hf hg
    have h0 : a = 0 ∨ b = 0 := by omega
    rcases h0 with h | h
    · subst h; rw [(Ord_zero_iff f).mp hf, zero_mul]; exact Ord_of_zero 0
    · subst h; rw [(Ord_zero_iff g).mp hg, mul_zero]; exact Ord_of_zero 0
  | succ n ih =>
    intro a b f g hab hf hg
    cases a with
    | zero => rw [(Ord_zero_iff f).mp hf, zero_mul]; exact Ord_of_zero _
    | succ a =>
      cases b with
      | zero => rw [(Ord_zero_iff g).mp hg, mul_zero]; exact Ord_of_zero _
      | succ b =>
        rw [Ord_succ_iff]
        intro δ
        have hf' := (Ord_succ_iff f a).mp hf δ
        have hg' := (Ord_succ_iff g b).mp hg δ
        rw [D_mul]
        exact Ord_add (Ord_add (ih a (b + 1) _ _ (by omega) hf' hg) (ih a b _ _ (by omega) hf' hg'))
          (ih (a + 1) b _ _ (by omega) hf hg')

/-- A constant has order 1. -/
theorem Ord_const (c : K) : Ord (fun _ : E => c) 1 := by
  rw [Ord_succ_iff]
  intro δ
  rw [Ord_zero_iff]
  funext x
  exact add_self c

/-- An additive map has order 2. -/
theorem Ord_additive (f : E → K) (hf : ∀ x y, f (x + y) = f x + f y) : Ord f 2 := by
  rw [Ord_succ_iff]
  intro δ
  have : D δ f = fun _ => f δ := by
    funext x
    simp only [D]
    rw [hf, add_right_comm, add_self, zero_add]
  rw [this]
  exact Ord_const _

/-- Composition with an additive map on the inside. -/
theorem Ord_comp_add {E' : Type*} [AddCommGroup E'] (L : E' →+ E) (h : E → K) (n : ℕ)
    (H : Ord h n) : Ord (fun x => h (L x)) n := by
  have key : ∀ l : List E', Dl l (fun x => h (L x)) = fun x => Dl (l.map L) h (L x) := by
    intro l
    induction l with
    | nil => rfl
    | cons δ l ih =>
      rw [Dl_cons, ih, List.map_cons, Dl_cons]
      funext x
      simp only [D, map_add]
  intro l hl
  rw [key]
  funext x
  rw [H (l.map L) (by simpa using hl)]
  rfl

/-- Composition with a ring homomorphism on the outside. -/
theorem Ord_comp_hom (φ : K →+* K) (h : E → K) (n : ℕ) (H : Ord h n) :
    Ord (fun x => φ (h x)) n := by
  have key : ∀ l : List E, Dl l (fun x => φ (h x)) = fun x => φ (Dl l h x) := by
    intro l
    induction l with
    | nil => rfl
    | cons δ l ih =>
      rw [Dl_cons, ih, Dl_cons]
      funext x
      simp only [D, map_add]
  intro l hl
  rw [key]
  funext x
  rw [H l hl]
  simp

-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_7
/-- A difference of a product passes to the first factor when the second is invariant. -/
theorem D_mul_inv (δ : E) (f g : E → K) (hg : ∀ x, g (x + δ) = g x) :
    D δ (f * g) = D δ f * g := by
  funext x
  simp only [D, Pi.mul_apply, hg]
  ring

private theorem wm__gh_jkivilin_e4363736_7 : True := trivial

theorem Dl_mul_inv (l : List E) (f g : E → K) (hg : ∀ δ ∈ l, ∀ x, g (x + δ) = g x) :
    Dl l (f * g) = Dl l f * g := by
  induction l with
  | nil => rfl
  | cons δ l ih =>
    rw [Dl_cons, ih (fun a ha => hg a (List.mem_cons_of_mem _ ha)),
      D_mul_inv δ _ g (hg δ List.mem_cons_self), Dl_cons]

/-- An `n`-fold difference of a function of order `n + 1` is constant. -/
theorem Dl_const {h : E → K} {n : ℕ} (H : Ord h (n + 1)) (l : List E) (hl : l.length = n)
    (x y : E) : Dl l h x = Dl l h y := by
  have h0 : Dl l h (x + (y - x)) + Dl l h x = 0 := by
    have := H ((y - x) :: l) (by simp [hl])
    exact congrFun this x
  have e : x + (y - x) = y := by abel
  rw [e] at h0
  exact (eq_of_add_eq_zero h0).symm

/-- The value of an iterated difference: the sum of `h` over the sums of the sublists. -/
theorem Dl_eq_sum (l : List E) (h : E → K) (x : E) :
    Dl l h x = ((l.sublists').map fun s => h (x + s.sum)).sum := by
  induction l generalizing x with
  | nil => simp
  | cons δ l ih =>
    rw [Dl_cons, List.sublists'_cons, List.map_append, List.sum_append]
    simp only [D]
    rw [ih, ih, add_comm]
    congr 1
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro s _
    simp only [Function.comp, List.sum_cons]
    rw [add_assoc]

end SP92


/-!
# Powers: degrees, and the non-vanishing of the top difference of `x ^ (2^w - 1)`
-/

namespace SP92

open Polynomial

variable {K : Type*} [Field K] [CharP K 2]

/-- The number of ones in the binary expansion. -/
def bw : ℕ → ℕ
  | 0 => 0
  | (n + 1) => bw ((n + 1) / 2) + (n + 1) % 2
decreasing_by omega

theorem bw_zero : bw 0 = 0 := by rw [bw]

theorem bw_pos (n : ℕ) (hn : 0 < n) : bw n = bw (n / 2) + n % 2 := by
  cases n with
  | zero => omega
  | succ n => rw [bw]

/-- Below `2^w` there are at most `w` ones, and `w` ones only for `2^w - 1`. -/
theorem bw_lt : ∀ (w j : ℕ), j < 2 ^ w → bw j ≤ w ∧ (bw j = w → j + 1 = 2 ^ w) := by
  intro w
  induction w with
  | zero => intro j hj; have : j = 0 := by simpa using hj
            subst this; simp [bw_zero]
  | succ w ih =>
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      refine ⟨by rw [bw_zero]; omega, fun h => ?_⟩
      rw [bw_zero] at h; omega
    · rw [bw_pos j hpos]
      have hj2 : j / 2 < 2 ^ w := by rw [pow_succ] at hj; omega
      obtain ⟨h1, h2⟩ := ih (j / 2) hj2
      have hm : j % 2 < 2 := Nat.mod_lt _ (by norm_num)
      refine ⟨by omega, fun h => ?_⟩
      have h3 : bw (j / 2) = w := by omega
      have h4 := h2 h3
      rw [pow_succ]; omega

/-- `x ↦ x ^ j` has order at most `bw j + 1`. -/
theorem Ord_pow : ∀ j : ℕ, Ord (fun x : K => x ^ j) (bw j + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      simp only [pow_zero, bw_zero]
      exact Ord_const 1
    · have hm := ih (j / 2) (by omega)
      have hsq : Ord (fun x : K => (x ^ (j / 2)) ^ 2) (bw (j / 2) + 1) :=
        Ord_comp_hom (frobenius K 2) _ _ hm
      rw [bw_pos j hpos]
      rcases Nat.mod_two_eq_zero_or_one j with hb | hb
      · have e : (fun x : K => x ^ j) = fun x : K => (x ^ (j / 2)) ^ 2 := by
          funext x; rw [← pow_mul]; congr 1; omega
        rw [e, hb]; exact hsq
      · have e : (fun x : K => x ^ j) = (fun x : K => (x ^ (j / 2)) ^ 2) * (fun x : K => x) := by
          funext x
          simp only [Pi.mul_apply]
          rw [← pow_mul, ← pow_succ]; congr 1; omega
        rw [e, hb]
        exact Ord_mul _ _ 2 _ _ (by omega) hsq (Ord_additive (fun x : K => x) (fun x y => rfl))

/-! ## Linearity of iterated differences in the function -/

theorem Dl_smul (l : List K) (c : K) (h : K → K) : Dl l (fun x => c * h x) = fun x => c * Dl l h x := by
  induction l with
  | nil => rfl
  | cons δ l ih => rw [Dl_cons, ih, Dl_cons]; funext x; simp only [D]; ring

theorem Dl_sum {ι : Type*} (s : Finset ι) (l : List K) (f : ι → K → K) :
    Dl l (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, Dl l (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Dl_zero l
  | insert a s ha ih =>
    have e : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      funext x; simp [Finset.sum_insert ha]
    rw [e, Dl_add, ih]
    funext x; simp [Finset.sum_insert ha]

/-! ## Independent lists -/

/-- The sums of the sublists. -/
def sums (l : List K) : List K := l.sublists'.map List.sum

/-- A list no element of which is a sum of later elements. -/
def Indep : List K → Prop
  | [] => True
  | u :: us => u ∉ sums us ∧ Indep us

theorem sum_ne_zero_of_indep : ∀ (us : List K), Indep us → ∀ s ∈ us.sublists', s ≠ [] → s.sum ≠ 0 := by
  intro us
  induction us with
  | nil => intro _ s hs hne; simp at hs; exact absurd hs hne
  | cons u us ih =>
    intro hI s hs hne
    rw [List.sublists'_cons, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ih hI.2 s hs hne
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      intro h0
      rw [List.sum_cons] at h0
      apply hI.1
      rw [eq_of_add_eq_zero h0]
      exact List.mem_map.mpr ⟨s', hs', rfl⟩

theorem length_sublists' (us : List K) : us.sublists'.length = 2 ^ us.length := by
  simp

/-- **Non-vanishing.** For an independent list of length `w`, the `w`-fold difference of
`x ^ (2^w - 1)` is not zero. -/
theorem top_ne_zero (us : List K) (hI : Indep us) :
    Dl us (fun x : K => x ^ (2 ^ us.length - 1)) 0 ≠ 0 := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w = us.length := ⟨_, rfl⟩
  rw [← hw]
  -- the polynomial vanishing at all nonzero sublist sums
  obtain ⟨ne, hne⟩ : ∃ ne : List (List K), ne = us.sublists'.filter (fun s => s ≠ []) := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : K[X], p = (ne.map fun s => (X - C s.sum)).prod := ⟨_, rfl⟩
  have hdeg : p.natDegree ≤ 2 ^ w - 1 := by
    have h1 := Polynomial.natDegree_list_prod_le (ne.map fun s => (X - C s.sum : K[X]))
    rw [← hpdef] at h1
    have h2 : ∀ L : List (List K), ((L.map fun s => (X - C s.sum : K[X])).map natDegree).sum = L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons a L ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih, Polynomial.natDegree_X_sub_C, List.length_cons]
        omega
    rw [h2] at h1
    have h3 : ne.length + 1 ≤ 2 ^ w := by
      have hall : us.sublists'.length = 2 ^ w := by rw [hw]; exact length_sublists' us
      have hnil : [] ∈ us.sublists' := by simp
      have : ne.length < us.sublists'.length := by
        rw [hne]
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨[], hnil, by simp⟩
      omega
    omega
  -- values of p
  have hp0 : p.eval 0 ≠ 0 := by
    rw [hpdef]
    simp only [Polynomial.eval_list_prod, List.map_map]
    apply List.prod_ne_zero
    intro h0
    obtain ⟨s, hs, hs0⟩ := List.mem_map.mp h0
    rw [hne] at hs
    have hs' := List.mem_filter.mp hs
    simp only [Function.comp, eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at hs0
    exact sum_ne_zero_of_indep us hI s hs'.1 (by simpa using hs'.2) hs0
  have hpz : ∀ s ∈ us.sublists', s ≠ [] → p.eval s.sum = 0 := by
    intro s hs hne'
    rw [hpdef]
    simp only [Polynomial.eval_list_prod, List.map_map]
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨s, ?_, by simp⟩
    rw [hne]
    exact List.mem_filter.mpr ⟨hs, by simpa using hne'⟩
  -- the functional on p, computed pointwise
  have hΛ : Dl us (fun x : K => p.eval x) 0 = p.eval 0 := by
    rw [Dl_eq_sum]
    simp only [zero_add]
    have key : ∀ (L : List (List K)), (∀ s ∈ L, s ≠ [] → p.eval s.sum = 0) →
        (L.map fun s => p.eval s.sum).sum = (L.count []) • p.eval 0 := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a L ih =>
        intro h
        rw [List.map_cons, List.sum_cons, ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
        by_cases ha : a = []
        · subst ha; simp [List.count_cons_self, add_smul, add_comm]
        · rw [h a List.mem_cons_self ha, zero_add]
          simp [ha]
    rw [key _ hpz]
    have hc : us.sublists'.count [] = 1 := by
      have : ∀ l : List K, l.sublists'.count [] = 1 := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.sublists'_cons, List.count_append, ih]
          have : (List.map (List.cons a) l.sublists').count [] = 0 := by
            rw [List.count_eq_zero]
            intro h
            obtain ⟨s, _, hs⟩ := List.mem_map.mp h
            cases hs
          omega
      exact this us
    rw [hc, one_smul]
  -- the functional on p, by linearity
  have hlin : Dl us (fun x : K => p.eval x) 0
      = ∑ i ∈ Finset.range (2 ^ w), p.coeff i * Dl us (fun x : K => x ^ i) 0 := by
    have e : (fun x : K => p.eval x) = fun x => ∑ i ∈ Finset.range (2 ^ w), p.coeff i * x ^ i := by
      funext x
      rw [Polynomial.eval_eq_sum_range' (n := 2 ^ w) (by
        have : 0 < 2 ^ w := Nat.pos_of_ne_zero (by positivity)
        omega)]
    rw [e, Dl_sum]
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_8
    simp only
    apply Finset.sum_congr rfl
    intro i _
    rw [Dl_smul]
  by_contra htop
  apply hp0
  rw [← hΛ, hlin]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hiw : i + 1 = 2 ^ w
  · have : i = 2 ^ w - 1 := by omega
    rw [this, htop, mul_zero]
  · have hb := bw_lt w i hi
    have hlt : bw i + 1 ≤ w := by
      rcases Nat.lt_or_ge (bw i) w with h | h
      · omega
      · exact absurd (hb.2 (le_antisymm hb.1 h)) hiw
    have := Ord_mono (Ord_pow (K := K) i) hlt us hw.symm
    rw [this]; simp

end SP92



/-!
# The image of the top difference on a subspace
-/

namespace SP92

open Module

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]

/-- The block function of weight `w`. -/
def pw (w : ℕ) : K → K := fun x => x ^ (2 ^ w - 1)

private theorem wm__gh_jkivilin_e4363736_8 : True := trivial

theorem Ord_pw (w : ℕ) : Ord (pw (K := K) w) (w + 1) := by
  have hpos : 0 < 2 ^ w := by positivity
  have h := bw_lt w (2 ^ w - 1) (by omega)
  exact Ord_mono (Ord_pow _) (by omega)

theorem sums_subset_span (us : List K) : ∀ s ∈ sums us, s ∈ Submodule.span (ZMod 2) {u | u ∈ us} := by
  have key : ∀ l : List K, (∀ u ∈ l, u ∈ us) → l.sum ∈ Submodule.span (ZMod 2) {u | u ∈ us} := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hsub
      rw [List.sum_cons]
      exact Submodule.add_mem _ (Submodule.subset_span (hsub a List.mem_cons_self))
        (ih fun u hu => hsub u (List.mem_cons_of_mem _ hu))
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  exact key l fun u hu => (List.mem_sublists'.mp hl).subset hu

theorem finrank_span_list_le (us : List K) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) {u | u ∈ us}) ≤ us.length := by
  classical
  have e : {u | u ∈ us} = (us.toFinset : Set K) := by ext u; simp
  rw [e]
  exact le_trans (finrank_span_finset_le_card _) (List.toFinset_card_le us)

/-- Independent lists of any length up to the dimension exist inside a subspace. -/
theorem exists_indep (V : Submodule (ZMod 2) K) : ∀ m : ℕ, m ≤ finrank (ZMod 2) V →
    ∃ us : List K, us.length = m ∧ (∀ u ∈ us, u ∈ V) ∧ Indep us := by
  intro m
  induction m with
  | zero => intro _; exact ⟨[], rfl, by simp, trivial⟩
  | succ m ih =>
    intro hm
    obtain ⟨us, hlen, hV, hI⟩ := ih (by omega)
    have hspan : Submodule.span (ZMod 2) {u | u ∈ us} ≤ V := Submodule.span_le.mpr fun u hu => hV u hu
    have hex : ∃ u ∈ V, u ∉ Submodule.span (ZMod 2) {u | u ∈ us} := by
      by_contra hcon
      push Not at hcon
      have hle : V ≤ Submodule.span (ZMod 2) {u | u ∈ us} := fun u hu => hcon u hu
      have h1 := Submodule.finrank_mono hle
      have h2 := finrank_span_list_le us
      omega
    obtain ⟨u, huV, hu⟩ := hex
    refine ⟨u :: us, by simp [hlen], ?_, ⟨fun h => hu (sums_subset_span us u h), hI⟩⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact huV
    · exact hV x hx

/-- **Image dimension.** If `V` has dimension at least `w + g` with `w ≥ 1`, there are `w - 1`
directions `us` in `V` and a subspace `Y` of dimension at least `g + 1` all of whose elements are
`w`-fold differences of `pw w` along `v :: us` with `v ∈ V`. -/
theorem image_dim (V : Submodule (ZMod 2) K) (w g : ℕ) (hw : 1 ≤ w) (hV : w + g ≤ finrank (ZMod 2) V) :
    ∃ us : List K, us.length = w - 1 ∧ (∀ u ∈ us, u ∈ V) ∧
      ∃ Y : Submodule (ZMod 2) K, g + 1 ≤ finrank (ZMod 2) Y ∧
        ∀ y ∈ Y, ∃ v ∈ V, y = Dl (v :: us) (pw w) 0 := by
  obtain ⟨us, hlen, husV, hI⟩ := exists_indep V (w - 1) (by omega)
  refine ⟨us, hlen, husV, ?_⟩
  obtain ⟨Hf, hHf⟩ : ∃ Hf : K → K, Hf = Dl us (pw w) := ⟨_, rfl⟩
  have hH2 : Ord Hf 2 := by
    intro l hl
    rw [hHf, ← Dl_append]
    exact Ord_pw w _ (by simp [hl, hlen]; omega)
  have hval : ∀ v : K, Dl (v :: us) (pw w) 0 = Hf v + Hf 0 := by
    intro v
    rw [Dl_cons, ← hHf]
    simp [D]
  have hadd : ∀ v v' : K, Hf (v + v') + Hf 0 = (Hf v + Hf 0) + (Hf v' + Hf 0) := by
    intro v v'
    have h := congrFun (hH2 [v, v'] rfl) 0
    simp only [Dl_cons, Dl_nil, D, zero_add, Pi.zero_apply] at h
    have h0 : Hf 0 + Hf 0 = 0 := add_self _
    linear_combination h - h0 - (add_self (Hf v)) - (add_self (Hf v'))
  let lam : K →ₗ[ZMod 2] K := AddMonoidHom.toZModLinearMap 2
    { toFun := fun v => Hf v + Hf 0
      map_zero' := add_self _
      map_add' := hadd }
  have hlam : ∀ v, lam v = Hf v + Hf 0 := fun v => rfl
  refine ⟨V.map lam, ?_, ?_⟩
  · -- rank-nullity on the restriction to V
    have hrn := LinearMap.finrank_range_add_finrank_ker (lam.domRestrict V)
    have hrange : LinearMap.range (lam.domRestrict V) = V.map lam := LinearMap.range_domRestrict V lam
    rw [hrange] at hrn
    have hker : finrank (ZMod 2) (LinearMap.ker (lam.domRestrict V)) ≤ w - 1 := by
      have hle : (LinearMap.ker (lam.domRestrict V)).map V.subtype
          ≤ Submodule.span (ZMod 2) {u | u ∈ us} := by
        rintro _ ⟨⟨v, hvV⟩, hv, rfl⟩
        by_contra hnot
        have hI' : Indep (v :: us) := ⟨fun h => hnot (sums_subset_span us v h), hI⟩
        have hne := top_ne_zero (v :: us) hI'
        have hl : (v :: us).length = w := by simp [hlen]; omega
        rw [hl] at hne
        apply hne
        have : lam v = 0 := hv
        rw [hlam] at this
        show Dl (v :: us) (pw w) 0 = 0
        rw [hval]; exact this
      have e := (Submodule.equivMapOfInjective V.subtype V.injective_subtype
        (LinearMap.ker (lam.domRestrict V))).finrank_eq
      have h1 := Submodule.finrank_mono hle
      have h2 := finrank_span_list_le us
      omega
    omega
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, by rw [hlam, hval]⟩

end SP92



/-!
# The mixed difference of a product of block functions
-/

namespace SP92

section general

variable {E : Type*} [AddCommGroup E] {K : Type*} [CommRing K] [CharP K 2]

theorem Dl_perm {l l' : List E} (hp : l.Perm l') (h : E → K) : Dl l h = Dl l' h := by
  induction hp with
  | nil => rfl
  | cons a _ ih => rw [Dl_cons, Dl_cons, ih]
  | swap a b l => rw [Dl_cons, Dl_cons, Dl_cons, Dl_cons, D_comm]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem Dl_cmul (l : List E) (c : K) (h : E → K) : Dl l (fun x => c * h x) = fun x => c * Dl l h x := by
  induction l with
  | nil => rfl
  | cons δ l ih => rw [Dl_cons, ih, Dl_cons]; funext x; simp only [D]; ring

theorem Dl_fsum {ι : Type*} (s : Finset ι) (l : List E) (f : ι → E → K) :
    Dl l (∑ i ∈ s, f i) = ∑ i ∈ s, Dl l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Dl_zero l
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Dl_add, ih]

theorem Dl_comp_add {E' : Type*} [AddCommGroup E'] (L : E' →+ E) (h : E → K) (l : List E') :
    Dl l (fun x => h (L x)) = fun x => Dl (l.map L) h (L x) := by
  induction l with
  | nil => rfl
  | cons δ l ih =>
    rw [Dl_cons, ih, List.map_cons, Dl_cons]
    funext x
    simp only [D, map_add]

theorem Ord_one : Ord (1 : E → K) 1 := Ord_const (1 : K)

end general

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K] {r : ℕ}

/-- The block function of block `l`: weight `l + 1`. -/
def Hb (l : Fin r) : (Fin r → K) → K := fun x => pw (l.val + 1) (x l)

theorem Ord_Hb (l : Fin r) : Ord (Hb (K := K) l) (l.val + 2) :=
  Ord_comp_add (Pi.evalAddMonoidHom (fun _ : Fin r => K) l) (pw (l.val + 1)) _ (Ord_pw _)

theorem Ord_prod_Hb (S : Finset (Fin r)) :
    Ord (∏ j ∈ S, Hb (K := K) j) (∑ j ∈ S, (j.val + 1) + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact Ord_one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Ord_mul _ (a.val + 2) _ _ _ (by omega) (Ord_Hb a) ih

theorem prod_Hb_inv (S : Finset (Fin r)) (δ : Fin r → K) (hδ : ∀ j ∈ S, δ j = 0) (x : Fin r → K) :
    (∏ j ∈ S, Hb (K := K) j) (x + δ) = (∏ j ∈ S, Hb (K := K) j) x := by
  rw [Finset.prod_apply, Finset.prod_apply]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Hb, Pi.add_apply, hδ j hj, add_zero]

/-- The directions of block `i` applied to its own block function give a constant. -/
theorem Dl_Hb_own (i : Fin r) (ds : List (Fin r → K)) (hlen : ds.length = i.val + 1) :
    Dl ds (Hb (K := K) i) = fun _ => Dl (ds.map fun δ => δ i) (pw (i.val + 1)) 0 := by
  have h := Dl_comp_add (Pi.evalAddMonoidHom (fun _ : Fin r => K) i) (pw (K := K) (i.val + 1)) ds
  have e : (fun x : Fin r → K => pw (i.val + 1) ((Pi.evalAddMonoidHom (fun _ : Fin r => K) i) x)) = Hb i := rfl
  rw [e] at h
  rw [h]
  funext x
  show Dl (ds.map fun δ => δ i) (pw (i.val + 1)) (x i) = _
  exact Dl_const (Ord_pw (i.val + 1)) _ (by simpa using hlen) _ _

/-- **The pure term.** For increasing blocks, with `i + 1` directions for block `i`, each
supported on the blocks up to `i`, the mixed difference of the product of the block functions is
the product of the own top differences. -/
theorem pure_term (dirs : Fin r → List (Fin r → K)) : ∀ (Ls : List (Fin r)), Ls.Pairwise (· < ·) →
    (∀ i ∈ Ls, (dirs i).length = i.val + 1) →
    (∀ i ∈ Ls, ∀ δ ∈ dirs i, ∀ j : Fin r, i < j → δ j = 0) →
    Dl (Ls.flatMap dirs) ((Ls.map fun i => Hb (K := K) i).prod)
      = fun _ => (Ls.map fun i => Dl ((dirs i).map fun δ => δ i) (pw (i.val + 1)) 0).prod := by
  intro Ls
  induction Ls with
  | nil => intro _ _ _; rfl
  | cons i Ls ih =>
    intro hpw hlen hsup
    have hpw' := List.pairwise_cons.mp hpw
    rw [List.flatMap_cons, Dl_append, Dl_comm, List.map_cons, List.prod_cons]
    have hinv : ∀ δ ∈ dirs i, ∀ x, ((Ls.map fun i => Hb (K := K) i).prod) (x + δ)
        = ((Ls.map fun i => Hb (K := K) i).prod) x := by
      intro δ hδ x
      have key : ∀ (M : List (Fin r)), (∀ j ∈ M, δ j = 0) →
          ((M.map fun i => Hb (K := K) i).prod) (x + δ) = ((M.map fun i => Hb (K := K) i).prod) x := by
        intro M
        induction M with
        | nil => intro _; rfl
        | cons a M ihM =>
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_9
          intro hM
          rw [List.map_cons, List.prod_cons, Pi.mul_apply, Pi.mul_apply,
            ihM fun j hj => hM j (List.mem_cons_of_mem _ hj)]
          congr 1
          simp only [Hb, Pi.add_apply, hM a List.mem_cons_self, add_zero]
      exact key Ls fun j hj => hsup i List.mem_cons_self δ hδ j (hpw'.1 j hj)
    rw [Dl_mul_inv (dirs i) _ _ hinv, Dl_Hb_own i (dirs i) (hlen i List.mem_cons_self)]
    have e : ((fun _ : Fin r → K => Dl ((dirs i).map fun δ => δ i) (pw (i.val + 1)) 0)
        * (Ls.map fun i => Hb (K := K) i).prod)
        = fun x => Dl ((dirs i).map fun δ => δ i) (pw (i.val + 1)) 0
          * ((Ls.map fun i => Hb (K := K) i).prod) x := rfl
    rw [e, Dl_cmul, ih hpw'.2 (fun j hj => hlen j (List.mem_cons_of_mem _ hj))
      (fun j hj => hsup j (List.mem_cons_of_mem _ hj))]
    rw [List.map_cons, List.prod_cons]

/-- **A cross term.** If below some threshold `c` the blocks of `J` weigh less than the number of
directions of the blocks of `Ls` below `c`, the mixed difference of the product over `J` is zero. -/
theorem cross_term (dirs : Fin r → List (Fin r → K)) (Ls : List (Fin r))
    (hsup : ∀ i ∈ Ls, ∀ δ ∈ dirs i, ∀ j : Fin r, i < j → δ j = 0)
    (J : Finset (Fin r)) (c : ℕ)
    (hc : ∑ j ∈ J.filter (fun j => j.val < c), (j.val + 1)
      < ((Ls.filter fun i => i.val < c).flatMap dirs).length) :
    Dl (Ls.flatMap dirs) (∏ j ∈ J, Hb (K := K) j) = 0 := by
  have hperm : (Ls.flatMap dirs).Perm
      (((Ls.filter fun i => !decide (i.val < c)).flatMap dirs) ++ ((Ls.filter fun i => decide (i.val < c)).flatMap dirs)) := by
    rw [← List.flatMap_append]
    apply List.Perm.flatMap_right
    exact ((List.filter_append_perm (fun i : Fin r => decide (i.val < c)) Ls).symm).trans List.perm_append_comm
  rw [Dl_perm hperm, Dl_append]
  have hsplit : (∏ j ∈ J, Hb (K := K) j)
      = (∏ j ∈ J.filter (fun j => j.val < c), Hb j) * (∏ j ∈ J.filter (fun j => ¬ j.val < c), Hb j) :=
    (Finset.prod_filter_mul_prod_filter_not J (fun j => j.val < c) _).symm
  rw [hsplit, Dl_mul_inv]
  · have hO := Ord_prod_Hb (K := K) (J.filter fun j => j.val < c)
    have := Ord_mono hO (by omega : ∑ j ∈ J.filter (fun j => j.val < c), (j.val + 1) + 1
        ≤ ((Ls.filter fun i => i.val < c).flatMap dirs).length) _ rfl
    rw [this, zero_mul, Dl_zero]
  · intro δ hδ x
    obtain ⟨i, hi, hδi⟩ := List.mem_flatMap.mp hδ
    have hi' := List.mem_filter.mp hi
    apply prod_Hb_inv
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hic : i.val < c := by simpa using hi'.2
    exact hsup i hi'.1 δ hδi j (by rw [Fin.lt_def]; omega)

end SP92




/-!
# The block decomposition of a subspace of `K^r`
-/

namespace SP92

open Module

variable {K : Type*} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K] {r : ℕ}

/-- The vectors that vanish on the blocks `m, m+1, …`. -/
def Low (K : Type*) [Field K] [Algebra (ZMod 2) K] (r m : ℕ) : Submodule (ZMod 2) (Fin r → K) where
  carrier := {x | ∀ j : Fin r, m ≤ j.val → x j = 0}
  add_mem' := fun {x y} hx hy j hj => by simp [hx j hj, hy j hj]
  zero_mem' := fun j _ => rfl
  smul_mem' := fun c x hx j hj => by simp [hx j hj]

/-- The block-`l` projection of the vectors of `W` supported on the blocks up to `l`. -/
def Vb (W : Submodule (ZMod 2) (Fin r → K)) (l : Fin r) : Submodule (ZMod 2) K :=
  (W ⊓ Low K r (l.val + 1)).map (LinearMap.proj l)

private theorem wm__gh_jkivilin_e4363736_9 : True := trivial

theorem filter_lt_succ (m : ℕ) (hm : m < r) :
    (Finset.univ.filter fun l : Fin r => l.val < m + 1)
      = insert (⟨m, hm⟩ : Fin r) (Finset.univ.filter fun l : Fin r => l.val < m) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- The dimension of `W` is at most the sum of the block dimensions. -/
theorem decomp (W : Submodule (ZMod 2) (Fin r → K)) : ∀ m : ℕ, m ≤ r →
    finrank (ZMod 2) (W ⊓ Low K r m : Submodule (ZMod 2) (Fin r → K))
      ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin r => l.val < m), finrank (ZMod 2) (Vb W l) := by
  intro m
  induction m with
  | zero =>
    intro _
    have : (W ⊓ Low K r 0 : Submodule (ZMod 2) (Fin r → K)) = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨_, hx⟩
      rw [Submodule.mem_bot]
      funext j
      exact hx j (Nat.zero_le _)
    rw [this]; simp
  | succ m ih =>
    intro hm
    have hm' : m < r := hm
    rw [filter_lt_succ m hm', Finset.sum_insert (by simp)]
    have hrn := LinearMap.finrank_range_add_finrank_ker
      ((LinearMap.proj (⟨m, hm'⟩ : Fin r) : (Fin r → K) →ₗ[ZMod 2] K).domRestrict (W ⊓ Low K r (m + 1)))
    have hrange : LinearMap.range ((LinearMap.proj (⟨m, hm'⟩ : Fin r) : (Fin r → K) →ₗ[ZMod 2] K).domRestrict
        (W ⊓ Low K r (m + 1))) = Vb W ⟨m, hm'⟩ := LinearMap.range_domRestrict _ _
    rw [hrange] at hrn
    have hker : finrank (ZMod 2) (LinearMap.ker ((LinearMap.proj (⟨m, hm'⟩ : Fin r) :
        (Fin r → K) →ₗ[ZMod 2] K).domRestrict (W ⊓ Low K r (m + 1))))
        ≤ finrank (ZMod 2) (W ⊓ Low K r m : Submodule (ZMod 2) (Fin r → K)) := by
      have hle : (LinearMap.ker ((LinearMap.proj (⟨m, hm'⟩ : Fin r) :
          (Fin r → K) →ₗ[ZMod 2] K).domRestrict (W ⊓ Low K r (m + 1)))).map
            (W ⊓ Low K r (m + 1) : Submodule (ZMod 2) (Fin r → K)).subtype ≤ W ⊓ Low K r m := by
        rintro _ ⟨⟨x, hxW, hxL⟩, hx, rfl⟩
        refine ⟨hxW, fun j hj => ?_⟩
        rcases Nat.eq_or_lt_of_le hj with h | h
        · have hx0 : x ⟨m, hm'⟩ = 0 := hx
          have : j = ⟨m, hm'⟩ := Fin.ext h.symm
          rw [this]; exact hx0
        · exact hxL j h
      have e := (Submodule.equivMapOfInjective _ (Submodule.injective_subtype
        (W ⊓ Low K r (m + 1) : Submodule (ZMod 2) (Fin r → K))) (LinearMap.ker
          ((LinearMap.proj (⟨m, hm'⟩ : Fin r) : (Fin r → K) →ₗ[ZMod 2] K).domRestrict
            (W ⊓ Low K r (m + 1))))).finrank_eq
      have h1 := Submodule.finrank_mono hle
      omega
    have := ih (by omega)
    omega

theorem decomp_top (W : Submodule (ZMod 2) (Fin r → K)) :
    finrank (ZMod 2) W ≤ ∑ l : Fin r, finrank (ZMod 2) (Vb W l) := by
  have h := decomp W r le_rfl
  have e1 : (W ⊓ Low K r r : Submodule (ZMod 2) (Fin r → K)) = W := by
    apply inf_eq_left.mpr
    intro x _ j hj
    exact absurd j.isLt (by omega)
  have e2 : (Finset.univ.filter fun l : Fin r => l.val < r) = Finset.univ := by
    ext l; simp
  rw [e1, e2] at h
  exact h

/-- Enough dimension gives `t` good blocks. -/
theorem good_blocks (W : Submodule (ZMod 2) (Fin r → K)) (t g : ℕ)
    (hW : (t - 1) * finrank (ZMod 2) K + ∑ l : Fin r, (l.val + g) < finrank (ZMod 2) W) (ht : 1 ≤ t) :
    t ≤ (Finset.univ.filter fun l : Fin r => l.val + 1 + g ≤ finrank (ZMod 2) (Vb W l)).card := by
  by_contra hlt
  push Not at hlt
  have hd := decomp_top W
  have hterm : ∀ l : Fin r, finrank (ZMod 2) (Vb W l)
      ≤ (if l.val + 1 + g ≤ finrank (ZMod 2) (Vb W l) then finrank (ZMod 2) K else 0) + (l.val + g) := by
    intro l
    split_ifs with h
    · exact le_trans (Submodule.finrank_le _) (Nat.le_add_right _ _)
    · omega
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ (Finset.univ : Finset (Fin r))) => hterm l)
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    smul_eq_mul] at hsum
  have hmul : (Finset.univ.filter fun l : Fin r => l.val + 1 + g ≤ finrank (ZMod 2) (Vb W l)).card
      * finrank (ZMod 2) K ≤ (t - 1) * finrank (ZMod 2) K :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end SP92





/-!
# The weight lemma
Block `x` has weight `x + 1`. For two different sets of blocks of the same size there is a
threshold `c` below which the first set weighs strictly more than the second.
-/

namespace SP92

/-- The number of elements below `c`. -/
def cntB (X : Finset ℕ) (c : ℕ) : ℤ := ((X.filter (· < c)).card : ℤ)

/-- The weight below `c`. -/
def wtB (X : Finset ℕ) (c : ℕ) : ℤ := ∑ x ∈ X.filter (· < c), ((x : ℤ) + 1)

theorem filter_succ (X : Finset ℕ) (c : ℕ) :
    X.filter (· < c + 1) = if c ∈ X then insert c (X.filter (· < c)) else X.filter (· < c) := by
  ext x
  by_cases hc : c ∈ X
  · simp only [hc, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl h
    · rintro (h | ⟨hx, h⟩)
      · subst h; exact ⟨hc, Nat.lt_succ_self _⟩
      · exact ⟨hx, Nat.lt_succ_of_lt h⟩
  · simp only [hc, ↓reduceIte, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact ⟨hx, h⟩
      · subst h; exact absurd hx hc
    · rintro ⟨hx, h⟩
      exact ⟨hx, Nat.lt_succ_of_lt h⟩

theorem cntB_succ (X : Finset ℕ) (c : ℕ) : cntB X (c + 1) = cntB X c + if c ∈ X then 1 else 0 := by
  unfold cntB
  rw [filter_succ]
  by_cases hc : c ∈ X
  · simp only [hc, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp)]
    push_cast; ring
  · simp [hc]

theorem wtB_succ (X : Finset ℕ) (c : ℕ) :
    wtB X (c + 1) = wtB X c + if c ∈ X then (c : ℤ) + 1 else 0 := by
  unfold wtB
  rw [filter_succ]
  by_cases hc : c ∈ X
  · simp only [hc, ↓reduceIte]
    rw [Finset.sum_insert (by simp)]
    ring
  · simp [hc]

/-- Double counting: the weight below `c` in terms of the counting function. -/
theorem wtB_eq (X : Finset ℕ) : ∀ c : ℕ, wtB X c = cntB X c * c - ∑ y ∈ Finset.range c, cntB X y := by
  intro c
  induction c with
  | zero => simp [wtB, cntB]
  | succ c ih =>
    rw [wtB_succ, cntB_succ, Finset.sum_range_succ, ih]
    by_cases hc : c ∈ X
    · simp only [hc, ↓reduceIte]; push_cast; ring
    · simp only [hc, ↓reduceIte]; push_cast; ring

theorem cntB_of_le (X : Finset ℕ) (c : ℕ) (h : ∀ x ∈ X, x < c) : cntB X c = X.card := by
  unfold cntB
  rw [Finset.filter_true_of_mem h]

/-- **The weight lemma.** -/
theorem weight_lemma (I J : Finset ℕ) (hcard : I.card = J.card) (hne : I ≠ J) :
    ∃ c : ℕ, wtB J c < wtB I c := by
  by_contra hcon
  push Not at hcon
  -- counts of J dominate
  have hdom : ∀ c : ℕ, cntB I c ≤ cntB J c := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      by_contra hlt
      push Not at hlt
      have h1 := wtB_eq I c
      have h2 := wtB_eq J c
      have hs : ∑ y ∈ Finset.range c, cntB I y ≤ ∑ y ∈ Finset.range c, cntB J y :=
        Finset.sum_le_sum fun y hy => ih y (Finset.mem_range.mp hy)
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_10
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; simp [cntB] at hlt
        · exact h
      have hcz : (0 : ℤ) < c := by exact_mod_cast hc0
      have hmul : cntB J c * c + c ≤ cntB I c * c := by nlinarith
      have := hcon c
      linarith
  -- at a large threshold
  obtain ⟨C, hC⟩ : ∃ C : ℕ, (∀ x ∈ I, x < C) ∧ ∀ x ∈ J, x < C :=
    ⟨(I ∪ J).sup id + 1, fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left _ hx)),
      fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right _ hx))⟩
  have hI := cntB_of_le I C hC.1
  have hJ := cntB_of_le J C hC.2
  have h1 := wtB_eq I C
  have h2 := wtB_eq J C
  have hle := hcon C
  have hsum : ∑ y ∈ Finset.range C, (cntB J y - cntB I y) = 0 := by
    have hnn : 0 ≤ ∑ y ∈ Finset.range C, (cntB J y - cntB I y) :=
      Finset.sum_nonneg fun y _ => by linarith [hdom y]
    rw [Finset.sum_sub_distrib] at hnn ⊢
    have hc : (I.card : ℤ) = J.card := by exact_mod_cast hcard
    rw [hI, hc] at h1
    rw [hJ] at h2
    linarith
  have heq : ∀ y, y < C → cntB I y = cntB J y := by
    intro y hy
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by linarith [hdom y])).mp hsum y
      (Finset.mem_range.mpr hy)
    linarith
  have heqC : cntB I C = cntB J C := by rw [hI, hJ]; exact_mod_cast hcard
  apply hne
  ext x
  have key : ∀ X : Finset ℕ, x ∈ X ↔ cntB X (x + 1) = cntB X x + 1 := by
    intro X
    rw [cntB_succ]
    by_cases hx : x ∈ X <;> simp [hx]
  by_cases hxC : x < C
  · have e1 : cntB I x = cntB J x := heq x hxC
    have e2 : cntB I (x + 1) = cntB J (x + 1) := by
      rcases Nat.lt_or_ge (x + 1) C with h | h
      · exact heq _ h
      · have : x + 1 = C := by omega
        rw [this]; exact heqC
    rw [key I, key J, e1, e2]
  · constructor
    · intro hx; exact absurd (hC.1 x hx) hxC
    · intro hx; exact absurd (hC.2 x hx) hxC

end SP92





/-!
# Linear Cauchy–Davenport in prime degree
`K/F` a field extension of prime degree `p`, `A`, `B` nonzero `F`-subspaces of `K`. Then
`min p (dim A + dim B - 1) ≤ dim (A * B)`, where `A * B` is the span of the products.
Proof: the linear e-transform, by induction on `dim B`.
-/

namespace SP92

open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

/-- Multiplication by a nonzero element, as a linear equivalence. -/
noncomputable def mulEquiv (e : K) (he : e ≠ 0) : K ≃ₗ[F] K :=
  LinearEquiv.ofLinearMap (LinearMap.mulLeft F e) (LinearMap.mulLeft F e⁻¹)
    (by ext x; simp [he]) (by ext x; simp [he])

@[simp] theorem mulEquiv_apply (e : K) (he : e ≠ 0) (x : K) : mulEquiv (F := F) e he x = e * x := rfl

/-- `e • A`: the image of `A` under multiplication by `e`. -/
noncomputable def sc (e : K) (he : e ≠ 0) (A : Submodule F K) : Submodule F K :=
  A.map (mulEquiv (F := F) e he).toLinearMap

private theorem wm__gh_jkivilin_e4363736_10 : True := trivial

theorem mem_sc {e : K} {he : e ≠ 0} {A : Submodule F K} {x : K} :
    x ∈ sc e he A ↔ e⁻¹ * x ∈ A := by
  unfold sc
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [he] using ha
  · intro h
    exact ⟨e⁻¹ * x, h, by simp [he]⟩

theorem finrank_sc (e : K) (he : e ≠ 0) (A : Submodule F K) : finrank F (sc e he A) = finrank F A :=
  LinearEquiv.finrank_map_eq (mulEquiv (F := F) e he) A

theorem finrank_le_mul {A B : Submodule F K} {b : K} (hb : b ∈ B) (hb0 : b ≠ 0) :
    finrank F A ≤ finrank F (A * B : Submodule F K) := by
  rw [← finrank_sc b hb0 A]
  apply Submodule.finrank_mono
  intro x hx
  rw [mem_sc] at hx
  have : x = (b⁻¹ * x) * b := by field_simp
  rw [this]
  exact Submodule.mul_mem_mul hx hb

/-- A subspace stable under multiplication by a subspace of dimension at least 2 that contains 1
is everything, when the degree is prime. -/
theorem stable_eq_top (hp : (finrank F K).Prime) {A B : Submodule F K} (hA : A ≠ ⊥)
    (_h1 : (1 : K) ∈ B) (hB : 2 ≤ finrank F B) (hst : ∀ a ∈ A, ∀ b ∈ B, a * b ∈ A) : A = ⊤ := by
  -- the stabiliser of A
  let S : Subalgebra F K :=
    { carrier := {x | ∀ a ∈ A, a * x ∈ A}
      mul_mem' := fun {x y} hx hy a ha => by rw [← mul_assoc]; exact hy _ (hx a ha)
      one_mem' := fun a ha => by simpa using ha
      add_mem' := fun {x y} hx hy a ha => by rw [mul_add]; exact A.add_mem (hx a ha) (hy a ha)
      zero_mem' := fun a _ => by simp
      algebraMap_mem' := fun r a ha => by
        rw [mul_comm, ← Algebra.smul_def]; exact A.smul_mem r ha }
  have hBS : B ≤ Subalgebra.toSubmodule S := fun b hb a ha => hst a ha b hb
  have hS2 : 2 ≤ finrank F S := le_trans hB (Submodule.finrank_mono hBS)
  have hSf : IsField S := Subalgebra.isField_of_algebraic S
  let L : IntermediateField F K := Subalgebra.toIntermediateField' S hSf
  have hL : finrank F L = finrank F S := rfl
  have : IsSimpleOrder (IntermediateField F K) := IntermediateField.isSimpleOrder_of_finrank_prime F K hp
  have hLtop : L = ⊤ := by
    rcases eq_bot_or_eq_top L with h | h
    · exfalso
      have : finrank F L = 1 := by rw [h]; exact IntermediateField.finrank_bot
      omega
    · exact h
  obtain ⟨a0, ha0, ha0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  rw [eq_top_iff]
  intro x _
  have hx : a0⁻¹ * x ∈ L := by rw [hLtop]; trivial
  have := (show a0⁻¹ * x ∈ S from hx) a0 ha0
  rwa [← mul_assoc, mul_inv_cancel₀ ha0ne, one_mul] at this

/-- **Linear Cauchy–Davenport**, prime degree. -/
theorem lcd (hp : (finrank F K).Prime) : ∀ (n : ℕ) (A B : Submodule F K), finrank F B = n → A ≠ ⊥ → B ≠ ⊥ →
    min (finrank F K) (finrank F A + finrank F B - 1) ≤ finrank F (A * B : Submodule F K) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B hn hA hB
    obtain ⟨b0, hb0, hb0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
    have hAB := finrank_le_mul (A := A) hb0 hb0ne
    by_cases hn1 : n ≤ 1
    · have : min (finrank F K) (finrank F A + finrank F B - 1) ≤ finrank F A := by
        apply le_trans (min_le_right _ _); omega
      exact le_trans this hAB
    by_cases hAtop : A = ⊤
    · have hAf : finrank F A = finrank F K := by rw [hAtop]; exact finrank_top F K
      exact le_trans (min_le_left _ _) (le_of_eq_of_le hAf.symm hAB)
    -- some e = a / b with e • B not inside A
    have hex : ∃ a ∈ A, a ≠ 0 ∧ ∃ b ∈ B, b ≠ 0 ∧ ∃ c ∈ B, a * b⁻¹ * c ∉ A := by
      by_contra hcon
      push Not at hcon
      apply hAtop
      -- B' = b0⁻¹ • B contains 1 and A is stable under it
      have hb0inv : b0⁻¹ ≠ 0 := inv_ne_zero hb0ne
      apply stable_eq_top hp hA (B := sc b0⁻¹ hb0inv B)
      · rw [mem_sc]; simpa [hb0ne] using hb0
      · rw [finrank_sc]; omega
      · intro a ha b hb
        rw [mem_sc] at hb
        rw [inv_inv] at hb
        by_cases ha0 : a = 0
        · rw [ha0, zero_mul]; exact A.zero_mem
        · have := hcon a ha ha0 b0 hb0 hb0ne (b0 * b) hb
          have e : a * b0⁻¹ * (b0 * b) = a * b := by field_simp
          rwa [e] at this
    obtain ⟨a, ha, ha0, b, hb, hbne, c, hc, hcA⟩ := hex
    have he : a * b⁻¹ ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hbne)
    have heinv : (a * b⁻¹)⁻¹ ≠ 0 := inv_ne_zero he
    -- the transform
    let A' : Submodule F K := A ⊔ sc (a * b⁻¹) he B
    let B' : Submodule F K := B ⊓ sc (a * b⁻¹)⁻¹ heinv A
    have hbB' : b ∈ B' := by
      refine Submodule.mem_inf.mpr ⟨hb, mem_sc.mpr ?_⟩
      rw [inv_inv]
      have e : a * b⁻¹ * b = a := by field_simp
      rw [e]; exact ha
    have hB'ne : B' ≠ ⊥ := fun h => hbne (by have := h ▸ hbB'; simpa using this)
    have hA'ne : A' ≠ ⊥ := fun h => hA (by
      have : A ≤ A' := le_sup_left
      rw [h] at this; exact le_bot_iff.mp this)
    have hB'lt : finrank F B' < finrank F B := by
      apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne inf_le_left ?_
      intro heq
      have hc' : c ∈ B' := heq ▸ hc
      have hc2 := mem_sc.mp (Submodule.mem_inf.mp hc').2
      rw [inv_inv] at hc2
      exact hcA hc2
    have hsum : finrank F A' + finrank F B' = finrank F A + finrank F B := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq A (sc (a * b⁻¹) he B)
      have h2 : finrank F (A ⊓ sc (a * b⁻¹) he B : Submodule F K) = finrank F B' := by
        have : sc (a * b⁻¹) he B' = A ⊓ sc (a * b⁻¹) he B := by
          ext x
          simp only [mem_sc, Submodule.mem_inf, B', inv_inv]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h1⟩
            have e : a * b⁻¹ * ((a * b⁻¹)⁻¹ * x) = x := by field_simp
            rwa [e] at h2
          · rintro ⟨h1, h2⟩
            refine ⟨h2, ?_⟩
            have e : a * b⁻¹ * ((a * b⁻¹)⁻¹ * x) = x := by field_simp
            rwa [e]
        rw [← this, finrank_sc]
      have h3 : finrank F (sc (a * b⁻¹) he B) = finrank F B := finrank_sc _ _ _
      show finrank F (A ⊔ sc (a * b⁻¹) he B : Submodule F K) + finrank F B' = _
      omega
    have hmul : (A' * B' : Submodule F K) ≤ A * B := by
      rw [Submodule.mul_le]
      intro x hx z hz
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := Submodule.mem_sup.mp hx
      rw [add_mul]
      apply Submodule.add_mem
      · exact Submodule.mul_mem_mul hx1 (Submodule.mem_inf.mp hz).1
      · rw [mem_sc] at hx2
        have hz2 := mem_sc.mp (Submodule.mem_inf.mp hz).2
        rw [inv_inv] at hz2
        have e : x2 * z = (a * b⁻¹ * z) * ((a * b⁻¹)⁻¹ * x2) := by field_simp
        rw [e]
        exact Submodule.mul_mem_mul hz2 hx2
    have hIH := ih (finrank F B') (by omega) A' B' rfl hA'ne hB'ne
    calc min (finrank F K) (finrank F A + finrank F B - 1)
        = min (finrank F K) (finrank F A' + finrank F B' - 1) := by rw [hsum]
      _ ≤ finrank F (A' * B' : Submodule F K) := hIH
      _ ≤ finrank F (A * B : Submodule F K) := Submodule.finrank_mono hmul

end SP92




/-!
# The disperser over the field: assembly
-/

namespace SP92

open Module

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K] {r : ℕ}

/-- The function before the final linear map: the `t`-th elementary symmetric polynomial of the
block functions. -/
def Fd (K : Type*) [Field K] [CharP K 2] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (r t : ℕ) : (Fin r → K) → K :=
  ∑ J ∈ Finset.powersetCard t (Finset.univ : Finset (Fin r)), ∏ j ∈ J, Hb (K := K) j

/-- Products of subspaces of dimension at least `g + 1` grow by `g` each, in prime degree. -/
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_11
theorem lcd_list (hp : (finrank (ZMod 2) K).Prime) (g : ℕ) :
    ∀ Ys : List (Submodule (ZMod 2) K), (∀ Y ∈ Ys, g + 1 ≤ finrank (ZMod 2) Y) →
      min (finrank (ZMod 2) K) (Ys.length * g + 1) ≤ finrank (ZMod 2) (Ys.prod : Submodule (ZMod 2) K) := by
  intro Ys
  induction Ys with
  | nil =>
    intro _
    have : finrank (ZMod 2) ((1 : Submodule (ZMod 2) K)) = 1 := by
      rw [Submodule.one_eq_span]
      exact finrank_span_singleton one_ne_zero
    rw [List.prod_nil, this]
    simp
  | cons Y Ys ih =>
    intro hY
    have h1 := hY Y List.mem_cons_self
    have h2 := ih fun Z hZ => hY Z (List.mem_cons_of_mem _ hZ)
    have hpos : 0 < finrank (ZMod 2) K := hp.pos
    have hYne : Y ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at h1; omega
    have hPne : (Ys.prod : Submodule (ZMod 2) K) ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at h2
      have : 0 < min (finrank (ZMod 2) K) (Ys.length * g + 1) := by
        rw [lt_min_iff]; exact ⟨hpos, by omega⟩
      omega
    have h3 := lcd hp _ Y Ys.prod rfl hYne hPne
    rw [List.prod_cons, List.length_cons]
    have e : (Ys.length + 1) * g = Ys.length * g + g := by ring
    rw [e]
    rcases le_total (finrank (ZMod 2) K) (Ys.length * g + 1) with hc | hc
    · rw [min_eq_left hc] at h2
      have h4 : min (finrank (ZMod 2) K) (finrank (ZMod 2) Y + finrank (ZMod 2) (Ys.prod : Submodule (ZMod 2) K) - 1)
          = finrank (ZMod 2) K := min_eq_left (by omega)
      rw [h4] at h3
      exact le_trans (min_le_left _ _) h3
    · rw [min_eq_right hc] at h2
      refine le_trans ?_ h3
      apply min_le_min le_rfl
      omega

/-- A linear functional that kills all products of choices kills the product of the subspaces. -/
theorem vanish_on_prod (Yf : Fin r → Submodule (ZMod 2) K) : ∀ (Ls : List (Fin r)), Ls.Nodup →
    ∀ φ : K →ₗ[ZMod 2] ZMod 2,
      (∀ y : Fin r → K, (∀ l ∈ Ls, y l ∈ Yf l) → φ ((Ls.map y).prod) = 0) →
      ∀ x ∈ ((Ls.map Yf).prod : Submodule (ZMod 2) K), φ x = 0 := by
  intro Ls
  induction Ls with
  | nil =>
    intro _ φ h x hx
    have h1 : φ 1 = 0 := by simpa using h (fun _ => 0) (by simp)
    simp only [List.map_nil, List.prod_nil] at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hx
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  | cons l Ls ih =>
    intro hnd φ h x hx
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      have := ih hnd'.2 (φ.comp (LinearMap.mulLeft (ZMod 2) y)) (fun y' hy' => by
        have h0 := h (Function.update y' l y) (by
          intro l' hl'
          rcases List.mem_cons.mp hl' with rfl | hl''
          · rw [Function.update_self]; exact hy
          · have hne : l' ≠ l := fun e : l' = l => hnd'.1 (by rw [← e]; exact hl'')
            rw [Function.update_of_ne hne]; exact hy' l' hl'')
        rw [List.map_cons, List.prod_cons, Function.update_self] at h0
        have e : Ls.map (Function.update y' l y) = Ls.map y' := by
          apply List.map_congr_left
          intro l' hl'
          exact Function.update_of_ne (fun e : l' = l => hnd'.1 (by rw [← e]; exact hl')) _ _
        rw [e] at h0
        exact h0) z hz
      exact this
    · intro u v hu hv
      rw [map_add, hu, hv, add_zero]

end SP92


namespace SP92

open Module

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K] {r : ℕ}

private theorem wm__gh_jkivilin_e4363736_11 : True := trivial

theorem wtB_image (S : Finset (Fin r)) (c : ℕ) :
    wtB (S.image Fin.val) c = ((∑ j ∈ S.filter (fun j => j.val < c), (j.val + 1) : ℕ) : ℤ) := by
  classical
  unfold wtB
  rw [Finset.filter_image, Finset.sum_image (fun x _ y _ h => Fin.val_injective h)]
  push_cast
  rfl

theorem two_pow_nsmul_zmod (n : ℕ) (hn : 1 ≤ n) (c : ZMod 2) : (2 ^ n) • c = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : ∀ d : ZMod 2, (2 : ℕ) • d = 0 := by decide
  rw [pow_succ, mul_nsmul]
  exact h2 _

/-- **The disperser over the field.** `K` has `2^k` elements with `k` prime, `φ` is a nonzero
`F₂`-linear functional, `t ≥ 1` and `t·g ≥ k - 1`. If the subspace `W` of `K^r` has dimension
greater than `(t-1)·k + Σ_{l<r} (l + g)`, then `φ ∘ Fd` is not constant on the coset `a + W`. -/
theorem field_disperser (hp : (finrank (ZMod 2) K).Prime) (t g : ℕ) (ht : 1 ≤ t)
    (htg : finrank (ZMod 2) K ≤ t * g + 1) (φ : K →ₗ[ZMod 2] ZMod 2) (hφ : φ ≠ 0)
    (W : Submodule (ZMod 2) (Fin r → K)) (a : Fin r → K)
    (hW : (t - 1) * finrank (ZMod 2) K + ∑ l : Fin r, (l.val + g) < finrank (ZMod 2) W) :
    ∃ x ∈ W, ∃ y ∈ W, φ (Fd K r t (a + x)) ≠ φ (Fd K r t (a + y)) := by
  classical
  by_contra hcon
  push Not at hcon
  have hconst : ∀ x ∈ W, φ (Fd K r t (a + x)) = φ (Fd K r t a) := fun x hx => by
    simpa using hcon x hx 0 W.zero_mem
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (good_blocks W t g hW ht)
  have hgood : ∀ l ∈ I, l.val + 1 + g ≤ finrank (ZMod 2) (Vb W l) :=
    fun l hl => (Finset.mem_filter.mp (hIsub hl)).2
  have hex : ∀ l : Fin r, ∃ (us : List K) (Y : Submodule (ZMod 2) K), l ∈ I →
      (us.length = l.val ∧ (∀ u ∈ us, u ∈ Vb W l) ∧ g + 1 ≤ finrank (ZMod 2) Y ∧
        ∀ y ∈ Y, ∃ v ∈ Vb W l, y = Dl (v :: us) (pw (l.val + 1)) 0) := by
    intro l
    by_cases hl : l ∈ I
    · obtain ⟨us, h1, h2, Y, h3, h4⟩ := image_dim (Vb W l) (l.val + 1) g (by omega) (hgood l hl)
      exact ⟨us, Y, fun _ => ⟨by simpa using h1, h2, h3, h4⟩⟩
    · exact ⟨[], ⊥, fun h => absurd h hl⟩
  choose us Yf hdata using hex
  have hlift : ∀ (l : Fin r) (u : K), ∃ δ : Fin r → K, u ∈ Vb W l →
      (δ ∈ W ∧ (∀ j : Fin r, l < j → δ j = 0) ∧ δ l = u) := by
    intro l u
    by_cases hu : u ∈ Vb W l
    · obtain ⟨δ, hδ, hδu⟩ := hu
      exact ⟨δ, fun _ => ⟨hδ.1, fun j hj => hδ.2 j (by rw [Fin.lt_def] at hj; omega), hδu⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose lift hlift using hlift
  obtain ⟨Ls, hLsdef⟩ : ∃ Ls : List (Fin r), Ls = I.sort (· ≤ ·) := ⟨_, rfl⟩
  have hLs_mem : ∀ l, l ∈ Ls ↔ l ∈ I := fun l => by rw [hLsdef]; exact Finset.mem_sort _
  have hLs_nd : Ls.Nodup := by rw [hLsdef]; exact Finset.sort_nodup _ _
  have hLs_pw : Ls.Pairwise (· < ·) := by
    have h1 : Ls.Pairwise (· ≤ ·) := by rw [hLsdef]; exact Finset.pairwise_sort I (· ≤ ·)
    exact (h1.and hLs_nd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hLs_len : Ls.length = t := by rw [hLsdef, Finset.length_sort, hIcard]
  have hLs_fin : Ls.toFinset = I := by rw [hLsdef]; exact Finset.sort_toFinset _ _
  have hYtop : ((Ls.map Yf).prod : Submodule (ZMod 2) K) = ⊤ := by
    have h := lcd_list hp g (Ls.map Yf) (by
      intro Y hY
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hY
      exact (hdata l ((hLs_mem l).mp hl)).2.2.1)
    rw [List.length_map, hLs_len, min_eq_left htg] at h
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le ((Ls.map Yf).prod : Submodule (ZMod 2) K)
    omega
  have hvan := vanish_on_prod Yf Ls hLs_nd φ ?main
  · apply hφ
    ext x
    exact hvan x (by rw [hYtop]; trivial)
  intro y hy
  have hv : ∀ l : Fin r, ∃ v : K, l ∈ I →
      (v ∈ Vb W l ∧ y l = Dl (v :: us l) (pw (l.val + 1)) 0) := by
    intro l
    by_cases hl : l ∈ I
    · obtain ⟨v, hv1, hv2⟩ := (hdata l hl).2.2.2 (y l) (hy l ((hLs_mem l).mpr hl))
      exact ⟨v, fun _ => ⟨hv1, hv2⟩⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose v hv using hv
  obtain ⟨dirs, hdirs⟩ : ∃ dirs : Fin r → List (Fin r → K), dirs = fun l => (v l :: us l).map (lift l) :=
    ⟨_, rfl⟩
  have hmemVb : ∀ i ∈ Ls, ∀ u ∈ v i :: us i, u ∈ Vb W i := by
    intro i hi u hu
    have hiI := (hLs_mem i).mp hi
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (hv i hiI).1
    · exact (hdata i hiI).2.1 u hu
  have hdlen : ∀ i ∈ Ls, (dirs i).length = i.val + 1 := by
    intro i hi
    rw [hdirs]
    simp [(hdata i ((hLs_mem i).mp hi)).1]
  have hdprop : ∀ i ∈ Ls, ∀ δ ∈ dirs i, δ ∈ W ∧ ∀ j : Fin r, i < j → δ j = 0 := by
    intro i hi δ hδ
    rw [hdirs] at hδ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hδ
    have := hlift i u (hmemVb i hi u hu)
    exact ⟨this.1, this.2.1⟩
  have hdcomp : ∀ i ∈ Ls, (dirs i).map (fun δ => δ i) = v i :: us i := by
    intro i hi
    rw [hdirs, List.map_map]
    conv_rhs => rw [← List.map_id (v i :: us i)]
    apply List.map_congr_left
    intro u hu
    exact (hlift i u (hmemVb i hi u hu)).2.2
  have hpure := pure_term dirs Ls hLs_pw hdlen (fun i hi δ hδ => (hdprop i hi δ hδ).2)
  have hprodI : (∏ j ∈ I, Hb (K := K) j) = (Ls.map fun i => Hb (K := K) i).prod := by
    rw [← hLs_fin, List.prod_toFinset _ hLs_nd]
  have hlenA : ∀ c : ℕ, ((Ls.filter fun i => i.val < c).flatMap dirs).length
      = ∑ i ∈ I.filter (fun i => i.val < c), (i.val + 1) := by
    intro c
    rw [List.length_flatMap]
    have e1 : (List.map (fun i => (dirs i).length) (Ls.filter fun i => i.val < c))
        = List.map (fun i : Fin r => i.val + 1) (Ls.filter fun i => i.val < c) := by
      apply List.map_congr_left
      intro i hi
      exact hdlen i (List.mem_filter.mp hi).1
    rw [e1, ← List.sum_toFinset _ (hLs_nd.filter _), List.toFinset_filter, hLs_fin]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i; simp
  have hDl : Dl (Ls.flatMap dirs) (Fd K r t) = fun _ => (Ls.map y).prod := by
    unfold Fd
    rw [Dl_fsum, Finset.sum_eq_single I]
    · rw [hprodI, hpure]
      funext _
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [hdcomp i hi]
      exact ((hv i ((hLs_mem i).mp hi)).2).symm
    · intro J hJ hne
      have hJcard := (Finset.mem_powersetCard.mp hJ).2
      obtain ⟨c, hc⟩ := weight_lemma (I.image Fin.val) (J.image Fin.val)
        (by rw [Finset.card_image_of_injective _ Fin.val_injective,
              Finset.card_image_of_injective _ Fin.val_injective, hIcard, hJcard])
        (fun h => hne (Finset.image_injective Fin.val_injective h).symm)
      rw [wtB_image, wtB_image] at hc
      apply cross_term dirs Ls (fun i hi δ hδ => (hdprop i hi δ hδ).2) J c
      rw [hlenA c]
      exact_mod_cast hc
    · intro h
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩) h
  have hallW : ∀ δ ∈ Ls.flatMap dirs, δ ∈ W := by
    intro δ hδ
    obtain ⟨i, hi, hδi⟩ := List.mem_flatMap.mp hδ
    exact (hdprop i hi δ hδi).1
  have hlen1 : 1 ≤ (Ls.flatMap dirs).length := by
    cases hL : Ls with
    | nil => rw [hL] at hLs_len; simp at hLs_len; omega
    | cons i rest =>
      rw [List.flatMap_cons, List.length_append]
      have := hdlen i (by rw [hL]; exact List.mem_cons_self)
      omega
  have hzero : φ (Dl (Ls.flatMap dirs) (Fd K r t) a) = 0 := by
    rw [Dl_eq_sum, map_list_sum, List.map_map]
    have hall : ∀ z ∈ List.map (⇑φ ∘ fun s : List (Fin r → K) => Fd K r t (a + s.sum)) (Ls.flatMap dirs).sublists',
        z = φ (Fd K r t a) := by
      intro z hz
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
      apply hconst
      exact list_sum_mem fun δ hδ => hallW δ ((List.mem_sublists'.mp hs).subset hδ)
    rw [List.sum_eq_length_nsmul _ _ hall, List.length_map, List.length_sublists']
    exact two_pow_nsmul_zmod _ hlen1 _
  rw [hDl] at hzero
  exact hzero

end SP92

-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_12


/-!
# From the field to bits
-/

namespace SP92

open Module

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]

/-- The position of bit `j` of block `l`. -/
def idx {n r k : ℕ} (h : r * k ≤ n) (l : Fin r) (j : Fin k) : Fin n :=
  ⟨l.val * k + j.val, by
    have h1 : l.val * k + j.val < (l.val + 1) * k := by rw [Nat.add_mul, one_mul]; omega
    have h2 : (l.val + 1) * k ≤ r * k := Nat.mul_le_mul_right k (by omega)
    omega⟩

/-- Read the first `r·k` bits as `r` elements of `K`, through the coordinates `B`. -/
noncomputable def Lam {n r k : ℕ} (h : r * k ≤ n) (B : K ≃ₗ[ZMod 2] (Fin k → ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin r → K) :=
  LinearMap.pi fun l => B.symm.toLinearMap ∘ₗ LinearMap.pi fun j => LinearMap.proj (idx h l j)

private theorem wm__gh_jkivilin_e4363736_12 : True := trivial

theorem Lam_apply {n r k : ℕ} (h : r * k ≤ n) (B : K ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (x : Fin n → ZMod 2) (l : Fin r) : Lam h B x l = B.symm (fun j => x (idx h l j)) := rfl

theorem Lam_surjective {n r k : ℕ} (h : r * k ≤ n) (B : K ≃ₗ[ZMod 2] (Fin k → ZMod 2)) :
    Function.Surjective (Lam (K := K) h B) := by
  intro y
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine ⟨0, ?_⟩
    funext l
    rw [Lam_apply]
    apply B.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    exact j.elim0
  refine ⟨fun i => if hi : i.val < r * k then
      B (y ⟨i.val / k, by rw [Nat.div_lt_iff_lt_mul hk]; exact hi⟩) ⟨i.val % k, Nat.mod_lt _ hk⟩ else 0, ?_⟩
  funext l
  rw [Lam_apply]
  apply B.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  have hlt : (idx h l j).val < r * k := by
    show l.val * k + j.val < r * k
    have h1 : l.val * k + j.val < (l.val + 1) * k := by rw [Nat.add_mul, one_mul]; omega
    have h2 : (l.val + 1) * k ≤ r * k := Nat.mul_le_mul_right k (by omega)
    omega
  rw [SP91.difp hlt]
  have e1 : (idx h l j).val / k = l.val := by
    show (l.val * k + j.val) / k = l.val
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]
  have e2 : (idx h l j).val % k = j.val := by
    show (l.val * k + j.val) % k = j.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have key : ∀ (p : Fin r) (q : Fin k), p = l → q = j → B (y p) q = B (y l) j := by
    rintro _ _ rfl rfl; rfl
  exact key _ _ (Fin.ext e1) (Fin.ext e2)

/-- The function on `n` bits. -/
noncomputable def fbits {n r k : ℕ} (h : r * k ≤ n) (B : K ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (φ : K →ₗ[ZMod 2] ZMod 2) (t : ℕ) : (Fin n → ZMod 2) → Bool :=
  fun x => decide (φ (Fd K r t (Lam h B x)) = 1)

/-- **The disperser on bits.** -/
theorem bits_disperser {n r : ℕ} (hp : (finrank (ZMod 2) K).Prime) (h : r * finrank (ZMod 2) K ≤ n)
    (B : K ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) K) → ZMod 2)) (φ : K →ₗ[ZMod 2] ZMod 2) (hφ : φ ≠ 0)
    (t g : ℕ) (ht : 1 ≤ t) (htg : finrank (ZMod 2) K ≤ t * g + 1) :
    SP91.IsAffineDisperser n
      ((t - 1) * finrank (ZMod 2) K + ∑ l : Fin r, (l.val + g) + 1 + (n - r * finrank (ZMod 2) K))
      (fbits h B φ t) := by
  intro A hne hd
  obtain ⟨a0, ha0⟩ := hne
  -- the image of the direction
  have hrn := LinearMap.finrank_range_add_finrank_ker ((Lam (K := K) h B).domRestrict A.direction)
  have hrange : LinearMap.range ((Lam (K := K) h B).domRestrict A.direction) = A.direction.map (Lam h B) :=
    LinearMap.range_domRestrict _ _
  rw [hrange] at hrn
  have hkerL : finrank (ZMod 2) (LinearMap.ker (Lam (K := K) h B)) = n - r * finrank (ZMod 2) K := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Lam (K := K) h B)
    rw [LinearMap.range_eq_top.mpr (Lam_surjective h B), finrank_top, Module.finrank_pi_fintype] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_fin_fun] at h1
    omega
  have hker : finrank (ZMod 2) (LinearMap.ker ((Lam (K := K) h B).domRestrict A.direction))
      ≤ n - r * finrank (ZMod 2) K := by
    have hle : (LinearMap.ker ((Lam (K := K) h B).domRestrict A.direction)).map A.direction.subtype
        ≤ LinearMap.ker (Lam (K := K) h B) := by
      rintro _ ⟨⟨u, hu⟩, hk, rfl⟩
      exact hk
    have e := (Submodule.equivMapOfInjective _ (Submodule.injective_subtype A.direction)
      (LinearMap.ker ((Lam (K := K) h B).domRestrict A.direction))).finrank_eq
    have h1 := Submodule.finrank_mono hle
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := field_disperser hp t g ht htg φ hφ (A.direction.map (Lam h B)) (Lam h B a0)
    (by omega)
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨u +ᵥ a0, AffineSubspace.vadd_mem_of_mem_direction hu ha0,
    v +ᵥ a0, AffineSubspace.vadd_mem_of_mem_direction hv ha0, ?_⟩
  unfold fbits
  have eu : Lam (K := K) h B (u +ᵥ a0) = Lam h B a0 + Lam h B u := by
    rw [vadd_eq_add, map_add, add_comm]
  have ev : Lam (K := K) h B (v +ᵥ a0) = Lam h B a0 + Lam h B v := by
    rw [vadd_eq_add, map_add, add_comm]
  rw [eu, ev]
  intro hdec
  apply hxy
  have h2 : ∀ p q : ZMod 2, decide (p = 1) = decide (q = 1) → p = q := by decide
  exact h2 _ _ hdec

/-- **The gate bound.** A house circuit of fan-in at most two that computes `fbits` on `n` bits
has at least `3n - 4d` gates, `d` the disperser dimension above. -/
theorem bits_gate_bound {n r : ℕ} (hp : (finrank (ZMod 2) K).Prime) (h : r * finrank (ZMod 2) K ≤ n)
    (B : K ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) K) → ZMod 2)) (φ : K →ₗ[ZMod 2] ZMod 2) (hφ : φ ≠ 0)
    (t g : ℕ) (ht : 1 ≤ t) (htg : finrank (ZMod 2) K ≤ t * g + 1)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (h2 : ∀ gt ∈ C.gates, gt.inputs.length ≤ 2)
    (hC : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = fbits h B φ t (fun i => if x i then 1 else 0)) :
    3 * n ≤ C.size + 4 * ((t - 1) * finrank (ZMod 2) K + ∑ l : Fin r, (l.val + g) + 1
      + (n - r * finrank (ZMod 2) K)) :=
  SP91.dk_house n _ (fbits h B φ t) (bits_disperser hp h B φ hφ t g ht htg) C h2 hC

end SP92



/-!
# The family on `n` bits and its parameters
-/

namespace SP92

open Module

/-- `s = ⌊n^(1/5)⌋`. -/
def sOf (n : ℕ) : ℕ := Nat.findGreatest (fun s => s ^ 5 ≤ n) n

theorem sOf_pow_le (n : ℕ) : sOf n ^ 5 ≤ n :=
  Nat.findGreatest_spec (P := fun s => s ^ 5 ≤ n) (m := 0) (Nat.zero_le _) (by simp)

theorem lt_succ_sOf_pow (n : ℕ) : n < (sOf n + 1) ^ 5 := by
  by_contra h
  push Not at h
  have hle : sOf n + 1 ≤ n := by
    calc sOf n + 1 ≤ (sOf n + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
      _ ≤ n := h
  have := Nat.le_findGreatest (P := fun s => s ^ 5 ≤ n) hle h
  unfold sOf at *
  omega

theorem sOf_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ sOf n :=
  Nat.le_findGreatest (P := fun s => s ^ 5 ≤ n) hn (by simpa using hn)

theorem exists_k (n : ℕ) (hn : 1 ≤ n) : ∃ p, p.Prime ∧ sOf n ^ 3 < p ∧ p ≤ 2 * sOf n ^ 3 :=
  Nat.exists_prime_lt_and_le_two_mul (sOf n ^ 3) (by have := sOf_pos hn; positivity)

/-- The field degree: the least prime in `(s³, 2s³]`. -/
noncomputable def kOf (n : ℕ) (hn : 1 ≤ n) : ℕ := Nat.find (exists_k n hn)

theorem kOf_spec (n : ℕ) (hn : 1 ≤ n) :
    (kOf n hn).Prime ∧ sOf n ^ 3 < kOf n hn ∧ kOf n hn ≤ 2 * sOf n ^ 3 := Nat.find_spec (exists_k n hn)

/-- The number of blocks, the growth parameter and the number of factors. -/
noncomputable def rOf (n : ℕ) (hn : 1 ≤ n) : ℕ := n / kOf n hn
def gOf (n : ℕ) : ℕ := sOf n ^ 2
noncomputable def tOf (n : ℕ) (hn : 1 ≤ n) : ℕ := (kOf n hn - 1) / gOf n + 1

/-- The disperser dimension. -/
noncomputable def dOf (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  (tOf n hn - 1) * kOf n hn + ∑ l : Fin (rOf n hn), (l.val + gOf n) + 1 + (n - rOf n hn * kOf n hn)

theorem tg_ge (n : ℕ) (hn : 1 ≤ n) : kOf n hn ≤ tOf n hn * gOf n + 1 := by
  unfold tOf
  have hg : 0 < gOf n := by unfold gOf; have := sOf_pos hn; positivity
  have h1 := Nat.div_add_mod (kOf n hn - 1) (gOf n)
  have h2 := Nat.mod_lt (kOf n hn - 1) hg
  have e : ((kOf n hn - 1) / gOf n + 1) * gOf n = gOf n * ((kOf n hn - 1) / gOf n) + gOf n := by ring
  omega

/-- `d(n) ≤ 1063·s⁴` with `s⁵ ≤ n`: the dimension is `O(n^(4/5))`. -/
theorem dOf_le (n : ℕ) (hn : 1 ≤ n) : dOf n hn ≤ 1063 * sOf n ^ 4 := by
  obtain ⟨_, hk1, hk2⟩ := kOf_spec n hn
  have hs := sOf_pos hn
  have hnlt := lt_succ_sOf_pow n
  have hkpos : 0 < (kOf n hn) := by omega
  -- r < 32 (sOf n)²
  have hrk : rOf n hn * (kOf n hn) ≤ n := Nat.div_mul_le_self n (kOf n hn)
  have h32 : ((sOf n) + 1) ^ 5 ≤ 32 * (sOf n) ^ 5 := by
    have : (sOf n) + 1 ≤ 2 * (sOf n) := by omega
    calc ((sOf n) + 1) ^ 5 ≤ (2 * (sOf n)) ^ 5 := Nat.pow_le_pow_left this 5
      _ = 32 * (sOf n) ^ 5 := by ring
  have hr : rOf n hn < 32 * (sOf n) ^ 2 := by
    by_contra hcon
    push Not at hcon
    have h1 : 32 * (sOf n) ^ 2 * (sOf n) ^ 3 ≤ rOf n hn * (kOf n hn) :=
      Nat.mul_le_mul hcon (le_of_lt hk1)
    have h2 : 32 * (sOf n) ^ 2 * (sOf n) ^ 3 = 32 * (sOf n) ^ 5 := by ring
    omega
  -- the sum over blocks
  have hsum : ∑ l : Fin (rOf n hn), (l.val + gOf n) ≤ rOf n hn * (rOf n hn + gOf n) := by
    calc ∑ l : Fin (rOf n hn), (l.val + gOf n) ≤ ∑ _l : Fin (rOf n hn), (rOf n hn + gOf n) :=
          Finset.sum_le_sum fun l _ => by have := l.isLt; omega
      _ = rOf n hn * (rOf n hn + gOf n) := by simp
  have hsum2 : rOf n hn * (rOf n hn + gOf n) ≤ 32 * (sOf n) ^ 2 * (33 * (sOf n) ^ 2) := by
    apply Nat.mul_le_mul (le_of_lt hr)
    show rOf n hn + (sOf n) ^ 2 ≤ 33 * (sOf n) ^ 2
    omega
  have hsum3 : 32 * (sOf n) ^ 2 * (33 * (sOf n) ^ 2) = 1056 * (sOf n) ^ 4 := by ring
  -- (t-1) (kOf n hn)
  have ht : tOf n hn - 1 ≤ 2 * (sOf n) := by
    unfold tOf gOf
    rw [Nat.add_sub_cancel]
    have hs2 : 0 < (sOf n) ^ 2 := by positivity
    rw [Nat.div_le_iff_le_mul_add_pred hs2]
    have : 2 * (sOf n) ^ 3 = (sOf n) ^ 2 * (2 * (sOf n)) := by ring
    omega
  have htk : (tOf n hn - 1) * (kOf n hn) ≤ 2 * (sOf n) * (2 * (sOf n) ^ 3) := Nat.mul_le_mul ht hk2
  have htk2 : 2 * (sOf n) * (2 * (sOf n) ^ 3) = 4 * (sOf n) ^ 4 := by ring
  -- the unused bits
  have hrest : n - rOf n hn * (kOf n hn) < (kOf n hn) := by
    have := Nat.div_add_mod n (kOf n hn)
    have hm := Nat.mod_lt n hkpos
    have e : rOf n hn * (kOf n hn) = (kOf n hn) * (n / (kOf n hn)) := by unfold rOf; ring
    omega
  have hs3 : 2 * (sOf n) ^ 3 ≤ 2 * (sOf n) ^ 4 := by
    have : (sOf n) ^ 3 ≤ (sOf n) ^ 4 := Nat.pow_le_pow_right hs (by norm_num)
    omega
  have hs4 : 1 ≤ (sOf n) ^ 4 := Nat.one_le_pow _ _ hs
  unfold dOf
  omega

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem finrank_gf (k : ℕ) (hk : k ≠ 0) : finrank (ZMod 2) (GaloisField 2 k) = k :=
  GaloisField.finrank 2 hk

/-- The coordinates of the field in a basis. -/
noncomputable def Bgf (k : ℕ) : GaloisField 2 k ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) (GaloisField 2 k)) → ZMod 2) :=
  (Module.finBasis (ZMod 2) (GaloisField 2 k)).equivFun

/-- A nonzero functional: the first coordinate. -/
noncomputable def phigf (k : ℕ) (hk : 0 < finrank (ZMod 2) (GaloisField 2 k)) :
    GaloisField 2 k →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj (⟨0, hk⟩ : Fin (finrank (ZMod 2) (GaloisField 2 k)))) ∘ₗ (Bgf k).toLinearMap

theorem phigf_ne (k : ℕ) (hk : 0 < finrank (ZMod 2) (GaloisField 2 k)) : phigf k hk ≠ 0 := by
  intro h
  have := congrArg (fun f => f ((Bgf k).symm (fun _ => 1))) h
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_13
  simp [phigf] at this

/-- **The family.** -/
noncomputable def Fam (n : ℕ) (hn : 1 ≤ n) : (Fin n → ZMod 2) → Bool :=
  have hk := (kOf_spec n hn).1
  have hfin := finrank_gf (kOf n hn) hk.ne_zero
  fbits (K := GaloisField 2 (kOf n hn)) (r := rOf n hn)
    (by rw [hfin]; exact Nat.div_mul_le_self n _) (Bgf (kOf n hn))
    (phigf (kOf n hn) (by rw [hfin]; exact hk.pos)) (tOf n hn)

/-- `Fam n` is an affine disperser for dimension `dOf n`. -/
theorem Fam_disperser (n : ℕ) (hn : 1 ≤ n) : SP91.IsAffineDisperser n (dOf n hn) (Fam n hn) := by
  have hk := (kOf_spec n hn).1
  have hfin := finrank_gf (kOf n hn) hk.ne_zero
  have h := bits_disperser (K := GaloisField 2 (kOf n hn)) (n := n) (r := rOf n hn)
    (by rw [hfin]; exact hk) (by rw [hfin]; exact Nat.div_mul_le_self n _) (Bgf (kOf n hn))
    (phigf (kOf n hn) (by rw [hfin]; exact hk.pos)) (phigf_ne _ _) (tOf n hn) (gOf n)
    (Nat.le_add_left 1 _) (by rw [hfin]; exact tg_ge n hn)
  have hd : (tOf n hn - 1) * finrank (ZMod 2) (GaloisField 2 (kOf n hn))
      + ∑ l : Fin (rOf n hn), (l.val + gOf n) + 1
      + (n - rOf n hn * finrank (ZMod 2) (GaloisField 2 (kOf n hn))) = dOf n hn := by
    rw [hfin]; rfl
  rw [hd] at h
  exact h

/-- **The headline.** For every `n ≥ 1`, a house circuit of fan-in at most two that computes
`Fam n` has at least `3n - 4·d(n)` gates, where `d(n) ≤ 1063·s⁴` and `s⁵ ≤ n`. -/
theorem Fam_gate_bound (n : ℕ) (hn : 1 ≤ n) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (h2 : ∀ gt ∈ C.gates, gt.inputs.length ≤ 2)
    (hC : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = Fam n hn (fun i => if x i then 1 else 0)) :
    3 * n ≤ C.size + 4 * dOf n hn ∧ dOf n hn ≤ 1063 * sOf n ^ 4 ∧ sOf n ^ 5 ≤ n :=
  ⟨SP91.dk_house n _ (Fam n hn) (Fam_disperser n hn) C h2 hC, dOf_le n hn, sOf_pow_le n⟩

end SP92



namespace SP92

/-- The headline with the `+1`. -/
theorem Fam_gate_bound1 (n : ℕ) (hn : 1 ≤ n) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (h2 : ∀ gt ∈ C.gates, gt.inputs.length ≤ 2)
    (hC : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = Fam n hn (fun i => if x i then 1 else 0)) :
    3 * n + 1 ≤ C.size + 4 * dOf n hn ∧ dOf n hn ≤ 1063 * sOf n ^ 4 ∧ sOf n ^ 5 ≤ n :=
  ⟨SP91.dk_house1 n _ (Fam n hn) (Fam_disperser n hn) C h2 hC, dOf_le n hn, sOf_pow_le n⟩

end SP92


/-!
# The concrete family: `F₂[X]/(p)` with the power basis
-/

namespace SP92

open Module Polynomial

/-- The monic polynomial of degree `k` over `F₂` whose lower coefficients are the bits of `m`. -/
noncomputable def polyOf (k m : ℕ) : (ZMod 2)[X] :=
  X ^ k + ∑ i ∈ Finset.range k, C (if m.testBit i then (1 : ZMod 2) else 0) * X ^ i

private theorem wm__gh_jkivilin_e4363736_13 : True := trivial

theorem polyOf_lower_degree (k m : ℕ) :
    (∑ i ∈ Finset.range k, C (if m.testBit i then (1 : ZMod 2) else 0) * X ^ i).degree < (k : WithBot ℕ) := by
  apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr ?_
  intro i hi
  apply lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
  exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)

theorem polyOf_monic (k m : ℕ) : (polyOf k m).Monic := Polynomial.monic_X_pow_add (polyOf_lower_degree k m)

theorem polyOf_natDegree (k m : ℕ) : (polyOf k m).natDegree = k := by
  unfold polyOf
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rw [Polynomial.degree_X_pow]; exact polyOf_lower_degree k m)]
  exact Polynomial.natDegree_X_pow k

/-- Every monic polynomial of degree `k` over `F₂` is some `polyOf k m`. -/
theorem polyOf_surj (k : ℕ) (q : (ZMod 2)[X]) (hq : q.Monic) (hd : q.natDegree = k) : ∃ m, polyOf k m = q := by
  refine ⟨Nat.ofBits (fun i : Fin k => decide (q.coeff i = 1)), ?_⟩
  have hz : ∀ c : ZMod 2, (if decide (c = 1) = true then (1 : ZMod 2) else 0) = c := by decide
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow q, hd, Finset.sum_range_succ]
  have hlead : q.coeff k = 1 := by rw [← hd]; exact hq
  unfold polyOf
  rw [hlead, C_1, one_mul, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hik := Finset.mem_range.mp hi
  rw [Nat.testBit_ofBits_lt _ _ hik, hz]

/-- An irreducible polynomial of every degree `k ≥ 1` exists over `F₂`. -/
theorem exists_irreducible_polyOf (k : ℕ) (hk : k ≠ 0) : ∃ m, Irreducible (polyOf k m) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod 2) (GaloisField 2 k)
  have hint : IsIntegral (ZMod 2) α := IsIntegral.of_finite _ _
  have hdeg : (minpoly (ZMod 2) α).natDegree = k := by
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top', finrank_gf k hk]
  obtain ⟨m, hm⟩ := polyOf_surj k _ (minpoly.monic hint) hdeg
  exact ⟨m, by rw [hm]; exact minpoly.irreducible hint⟩

open scoped Classical in
/-- The least `m` (lower coefficients read as a binary number) with `polyOf k m` irreducible. -/
noncomputable def pOf (k : ℕ) (hk : k ≠ 0) : (ZMod 2)[X] := polyOf k (Nat.find (exists_irreducible_polyOf k hk))

open scoped Classical in
theorem pOf_irreducible (k : ℕ) (hk : k ≠ 0) : Irreducible (pOf k hk) := Nat.find_spec (exists_irreducible_polyOf k hk)

theorem pOf_natDegree (k : ℕ) (hk : k ≠ 0) : (pOf k hk).natDegree = k := polyOf_natDegree _ _

section adjoin

variable (p : (ZMod 2)[X]) [hp : Fact (Irreducible p)]

noncomputable instance : CharP (AdjoinRoot p) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot p)).injective 2

noncomputable instance : FiniteDimensional (ZMod 2) (AdjoinRoot p) :=
  (AdjoinRoot.powerBasis hp.out.ne_zero).finite

theorem finrank_adjoin : finrank (ZMod 2) (AdjoinRoot p) = p.natDegree :=
  (AdjoinRoot.powerBasis hp.out.ne_zero).finrank

/-- Coordinates in the power basis `1, x, …, x^(deg p − 1)`. -/
noncomputable def Bpow : AdjoinRoot p ≃ₗ[ZMod 2] (Fin p.natDegree → ZMod 2) :=
  (AdjoinRoot.powerBasis hp.out.ne_zero).basis.equivFun

/-- The coefficient of `1` in the power basis. -/
noncomputable def phipow (h0 : 0 < p.natDegree) : AdjoinRoot p →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj (⟨0, h0⟩ : Fin p.natDegree)) ∘ₗ (Bpow p).toLinearMap

theorem phipow_ne (h0 : 0 < p.natDegree) : phipow p h0 ≠ 0 := by
  intro h
  have := congrArg (fun f => f ((Bpow p).symm (fun _ => 1))) h
  simp [phipow] at this

end adjoin

/-- `bits_disperser` with the degree named. -/
theorem bits_disperser_k {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {n r k : ℕ} (hfin : finrank (ZMod 2) K = k) (hp : k.Prime) (h : r * k ≤ n)
    (B : K ≃ₗ[ZMod 2] (Fin k → ZMod 2)) (φ : K →ₗ[ZMod 2] ZMod 2) (hφ : φ ≠ 0)
    (t g : ℕ) (ht : 1 ≤ t) (htg : k ≤ t * g + 1) :
    SP91.IsAffineDisperser n ((t - 1) * k + ∑ l : Fin r, (l.val + g) + 1 + (n - r * k)) (fbits h B φ t) := by
  subst hfin
  exact bits_disperser hp h B φ hφ t g ht htg

/-- **The concrete family.** `F₂[X]/(p)` for the least irreducible `p` of degree `kOf n`, bits read
in the power basis, the functional = the coefficient of `1`. -/
noncomputable def FamC (n : ℕ) (hn : 1 ≤ n) : (Fin n → ZMod 2) → Bool :=
  have hk := (kOf_spec n hn).1
  haveI : Fact (Irreducible (pOf (kOf n hn) hk.ne_zero)) := ⟨pOf_irreducible _ _⟩
  fbits (K := AdjoinRoot (pOf (kOf n hn) hk.ne_zero)) (r := rOf n hn) (k := (pOf (kOf n hn) hk.ne_zero).natDegree)
    (by rw [pOf_natDegree]; exact Nat.div_mul_le_self n _) (Bpow _)
    (phipow _ (by rw [pOf_natDegree]; exact hk.pos)) (tOf n hn)

theorem FamC_disperser (n : ℕ) (hn : 1 ≤ n) : SP91.IsAffineDisperser n (dOf n hn) (FamC n hn) := by
  have hk := (kOf_spec n hn).1
  have : Fact (Irreducible (pOf (kOf n hn) hk.ne_zero)) := ⟨pOf_irreducible _ _⟩
  have hdeg := pOf_natDegree (kOf n hn) hk.ne_zero
  have h := bits_disperser_k (K := AdjoinRoot (pOf (kOf n hn) hk.ne_zero)) (n := n) (r := rOf n hn)
    (finrank_adjoin _) (by rw [hdeg]; exact hk) (by rw [hdeg]; exact Nat.div_mul_le_self n _) (Bpow _)
    (phipow _ (by rw [hdeg]; exact hk.pos)) (phipow_ne _ _) (tOf n hn) (gOf n)
    (Nat.le_add_left 1 _) (by rw [hdeg]; exact tg_ge n hn)
  have hd : (tOf n hn - 1) * (pOf (kOf n hn) hk.ne_zero).natDegree
      + ∑ l : Fin (rOf n hn), (l.val + gOf n) + 1
      + (n - rOf n hn * (pOf (kOf n hn) hk.ne_zero).natDegree) = dOf n hn := by
    rw [hdeg]; rfl
  rw [hd] at h
  exact h

/-- **The headline for the concrete family**, with the `+1`. -/
theorem FamC_gate_bound (n : ℕ) (hn : 1 ≤ n) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (h2 : ∀ gt ∈ C.gates, gt.inputs.length ≤ 2)
    (hC : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = FamC n hn (fun i => if x i then 1 else 0)) :
    3 * n + 1 ≤ C.size + 4 * dOf n hn ∧ dOf n hn ≤ 1063 * sOf n ^ 4 ∧ sOf n ^ 5 ≤ n :=
  ⟨SP91.dk_house1 n _ (FamC n hn) (FamC_disperser n hn) C h2 hC, dOf_le n hn, sOf_pow_le n⟩

end SP92


/-!
# The bound for plain circuits over all binary gate functions (B₂)
-/

namespace SP91

/-- A gate of a plain circuit: an arbitrary binary Boolean function applied to two wires. -/
structure BGate where
  op : Bool → Bool → Bool
  a : ℕ
  b : ℕ

/-- A plain circuit over the full binary basis. On an input of length `n` the wires `0..n-1` are
the inputs and gate `j` writes wire `n + j`; a gate reads `false` from a wire that is not
earlier. `out` is the output wire. -/
structure BCircuit where
  gates : List BGate
  out : ℕ

def stepB (w : List Bool) (g : BGate) : List Bool := w ++ [g.op (w.getD g.a false) (w.getD g.b false)]

def BCircuit.wires (C : BCircuit) (x : List Bool) : List Bool := C.gates.foldl stepB x

def BCircuit.eval (C : BCircuit) (x : List Bool) : Bool := (C.wires x).getD C.out false

/-- The size: the number of gates. -/
def BCircuit.size (C : BCircuit) : ℕ := C.gates.length

theorem foldB_length : ∀ (l : List BGate) (w : List Bool),
    (l.foldl stepB w).length = w.length + l.length := by
  intro l
  induction l with
  | nil => intro w; simp
  | cons g l ih =>
    intro w
    rw [List.foldl_cons, ih]
    simp [stepB]; omega

theorem foldB_prefix : ∀ (l : List BGate) (w : List Bool), ∃ t, l.foldl stepB w = w ++ t := by
  intro l
  induction l with
  | nil => intro w; exact ⟨[], by simp⟩
  | cons g l ih =>
    intro w
    obtain ⟨t, ht⟩ := ih (stepB w g)
    refine ⟨[g.op (w.getD g.a false) (w.getD g.b false)] ++ t, ?_⟩
    rw [List.foldl_cons, ht]
    simp [stepB]

theorem foldB_at (l : List BGate) (w : List Bool) (j : ℕ) (hj : j < l.length) :
    ∃ t, l.foldl stepB w = stepB ((l.take j).foldl stepB w) l[j] ++ t := by
  have e : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  obtain ⟨t, ht⟩ := foldB_prefix (l.drop (j + 1)) (stepB ((l.take j).foldl stepB w) l[j])
  refine ⟨t, ?_⟩
  conv_lhs => rw [e]
  rw [List.foldl_append, List.foldl_cons]
  exact ht

theorem bwires_len (C : BCircuit) (xs : List Bool) :
    (C.wires xs).length = xs.length + C.gates.length := foldB_length _ _

theorem bwires_in (C : BCircuit) (xs : List Bool) (i : ℕ) (h : i < xs.length) :
    (C.wires xs).getD i false = xs.getD i false := by
  obtain ⟨t, ht⟩ := foldB_prefix C.gates xs
  unfold BCircuit.wires
  rw [ht]
  exact getD_app_lt _ _ _ h

theorem bwires_gate (C : BCircuit) (xs : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires xs).getD (xs.length + j) false =
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_14
      C.gates[j].op
        (if C.gates[j].a < xs.length + j then (C.wires xs).getD C.gates[j].a false else false)
        (if C.gates[j].b < xs.length + j then (C.wires xs).getD C.gates[j].b false else false) := by
  obtain ⟨t, ht⟩ := foldB_at C.gates xs j hj
  have hlen : ((C.gates.take j).foldl stepB xs).length = xs.length + j := by
    rw [foldB_length, List.length_take, Nat.min_eq_left (le_of_lt hj)]
  generalize (C.gates.take j).foldl stepB xs = W at ht hlen
  have es : stepB W C.gates[j] =
      W ++ [C.gates[j].op (W.getD C.gates[j].a false) (W.getD C.gates[j].b false)] := rfl
  have hrd : ∀ i, (if i < xs.length + j then (C.wires xs).getD i false else false) = W.getD i false := by
    intro i
    by_cases hi : i < W.length
    · rw [ifp (by omega : i < xs.length + j)]
      unfold BCircuit.wires
      rw [ht, es, List.append_assoc, getD_app_lt _ _ _ hi]
    · rw [ifn (by omega : ¬ i < xs.length + j)]
      exact (getD_ge _ _ (by omega)).symm
  rw [hrd, hrd]
  unfold BCircuit.wires
  rw [ht, es, ← hlen, getD_app_len]

variable {n : ℕ}

private theorem wm__gh_jkivilin_e4363736_14 : True := trivial

def bgateOf (n j : ℕ) (g : BGate) : Gate n := ⟨g.op, srcOf n j g.a, srcOf n j g.b⟩

/-- The port circuit of a plain circuit. -/
def convB (n : ℕ) (C : BCircuit) : Ckt n where
  G := Finset.range C.gates.length
  gate := fun j => bgateOf n j (C.gates.getD j ⟨fun _ _ => false, 0, 0⟩)
  out := srcOf n C.gates.length C.out
  neg := false

theorem bgateOf_src (j : ℕ) (g : BGate) (s : Src n) (h : (bgateOf n j g).reads s) :
    ∃ i, s = srcOf n j i := by
  rcases h with h | h
  · exact ⟨g.a, h.symm⟩
  · exact ⟨g.b, h.symm⟩

theorem convB_WF (C : BCircuit) : WF (convB n C) := by
  constructor
  · intro k hk j hr
    have hk' : k < C.gates.length := Finset.mem_range.mp hk
    obtain ⟨i, h⟩ := bgateOf_src k _ _ hr
    have := srcOf_g h.symm
    exact ⟨this, Finset.mem_range.mpr (by omega)⟩
  · intro j hj
    exact Finset.mem_range.mpr (srcOf_g hj)

theorem convB_np (C : BCircuit) : (convB n C).np ≤ n := by
  unfold Ckt.np
  have hsub : ports (convB n C) ⊆ Finset.univ.image (fun t : Fin n => (Src.p (single t) : Src n)) := by
    intro s hs
    obtain ⟨hp, ⟨k, _, hr⟩ | ho⟩ := mem_ports.mp hs
    · obtain ⟨i, h⟩ := bgateOf_src k _ _ hr
      rw [h] at hp
      obtain ⟨t, ht⟩ := srcOf_p hp
      rw [h, ht]
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    · have ho' : s = srcOf n C.gates.length C.out := ho
      rw [ho'] at hp
      obtain ⟨t, ht⟩ := srcOf_p hp
      rw [ho', ht]
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  calc (ports (convB n C)).card ≤ (Finset.univ.image (fun t : Fin n => (Src.p (single t) : Src n))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

theorem convB_val (C : BCircuit) (x : Pt n) :
    ∀ j, j < C.gates.length →
      val (convB n C) x j = (C.wires (List.ofFn x)).getD (n + j) false := by
  have hlen : (List.ofFn x).length = n := by simp
  have hin : ∀ i (h : i < n), (C.wires (List.ofFn x)).getD i false = x ⟨i, h⟩ := by
    intro i h
    rw [bwires_in C _ i (by rw [hlen]; exact h)]
    exact ofFn_getD x i h
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hw := bwires_gate C (List.ofFn x) j hj
    rw [hlen] at hw
    rw [hw, val_eq]
    have eg : (convB n C).gate j = bgateOf n j C.gates[j] := by
      show bgateOf n j (C.gates.getD j ⟨fun _ _ => false, 0, 0⟩) = _
      rw [List.getD_eq_getElem _ _ hj]
    rw [eg]
    show C.gates[j].op (rd x _ j (srcOf n j C.gates[j].a)) (rd x _ j (srcOf n j C.gates[j].b)) = _
    rw [slot x _ (fun i => (C.wires (List.ofFn x)).getD i false) j _ hin (fun k hk => ih k hk (by omega)),
      slot x _ (fun i => (C.wires (List.ofFn x)).getD i false) j _ hin (fun k hk => ih k hk (by omega))]

theorem convB_outv (C : BCircuit) (x : Pt n) : (convB n C).outv x = C.eval (List.ofFn x) := by
  have hlen : (List.ofFn x).length = n := by simp
  unfold Ckt.outv BCircuit.eval
  show xor (sv x (val (convB n C) x) (srcOf n C.gates.length C.out)) false = _
  rw [Bool.xor_false]
  unfold srcOf
  by_cases h1 : C.out < n
  · rw [difp h1, bwires_in C _ _ (by rw [hlen]; exact h1), ofFn_getD x _ h1]
    exact dot_single' _ x
  · rw [difn h1]
    by_cases h3 : C.out < n + C.gates.length
    · rw [ifp h3]
      show val (convB n C) x (C.out - n) = _
      rw [convB_val C x _ (by omega)]
      congr 1; omega
    · rw [ifn h3]
      symm
      apply getD_ge
      rw [bwires_len, hlen]; omega

/-- The bound for plain B₂ circuits, for the combinatorial disperser property. -/
theorem b2_bound1 (n d : ℕ) (f : Pt n → Bool) (hf : Disp n d f) (C : BCircuit)
    (hC : ∀ x : Pt n, C.eval (List.ofFn x) = f x) : 3 * n + 1 ≤ C.size + 4 * d := by
  by_cases hd : d ≤ n
  · have hb := port_bound1 hf ((convB n C).mu + (convB n C).sz + 1) (convB n C) [] (by omega)
      (convB_WF C) (by simpa using hd) ⟨fun _ => false, by intro q hq; cases hq⟩
      (fun x _ => (convB_outv C x).trans (hC x))
    have hnp := convB_np (n := n) C
    have hsz : (convB n C).sz = C.size := by
      show (Finset.range C.gates.length).card = C.gates.length
      simp
    unfold Ckt.mu at hb
    simp only [List.length_nil] at hb
    omega
  · omega

/-- **Demenkov–Kulikov with the `+1`, for circuits over all binary gate functions:** a B₂
circuit computing an affine disperser for dimension `d` on `n` bits has at least `3n + 1 − 4d`
gates. -/
theorem dk_house1_B2 (n d : ℕ) (f : (Fin n → ZMod 2) → Bool) (hf : IsAffineDisperser n d f)
    (C : BCircuit) (hC : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f (fun i => if x i then 1 else 0)) :
    3 * n + 1 ≤ C.size + 4 * d :=
  b2_bound1 n d (fun x => f (toZ x)) (disp_of_affine hf) C hC

end SP91

namespace SP92

/-- **The concrete family against B₂ circuits.** Every circuit over arbitrary binary gate
functions that computes `FamC n` has at least `3n + 1 − 4·dOf n` gates, and
`dOf n ≤ 1063·s⁴` with `s⁵ ≤ n`. -/
theorem FamC_gate_bound_B2 (n : ℕ) (hn : 1 ≤ n) (C : SP91.BCircuit)
    (hC : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = FamC n hn (fun i => if x i then 1 else 0)) :
    3 * n + 1 ≤ C.size + 4 * dOf n hn ∧ dOf n hn ≤ 1063 * sOf n ^ 4 ∧ sOf n ^ 5 ≤ n :=
  ⟨SP91.dk_house1_B2 n _ (FamC n hn) (FamC_disperser n hn) C hC, dOf_le n hn, sOf_pow_le n⟩

end SP92


/-!
# Read-once depth-2 quadratic sources (FGHK, Definition 1, Proposition 4, Corollary 2)
-/

namespace SP91

variable {n : ℕ}

theorem dot_congr (m x y : Pt n) (h : ∀ i, m i = true → x i = y i) : dot m x = dot m y := by
  unfold dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hm : m i
  · simp
  · rw [h i hm]

/-- An rdq-source: the variables are split into free (`F`), quadratic (`Q`) and linear (`L`)
ones. A quadratic variable `j` satisfies `x_j = (x_{qa j} ⊕ ca j)(x_{qb j} ⊕ cb j) ⊕ cq j`,
where `qa j`, `qb j` are free and all these free variables are pairwise distinct. A linear
variable `j` satisfies `x_j = ⟨lm j, x⟩ ⊕ lc j` with `lm j` supported on `F ∪ Q`. -/
structure RDQ (n : ℕ) where
  F : Finset (Fin n)
  Q : Finset (Fin n)
  L : Finset (Fin n)
  hFQ : Disjoint F Q
  hFL : Disjoint F L
  hQL : Disjoint Q L
  cover : ∀ i, i ∈ F ∨ i ∈ Q ∨ i ∈ L
  qa : Fin n → Fin n
  qb : Fin n → Fin n
  ca : Fin n → Bool
  cb : Fin n → Bool
  cq : Fin n → Bool
  qa_mem : ∀ j ∈ Q, qa j ∈ F
  qb_mem : ∀ j ∈ Q, qb j ∈ F
  qab : ∀ j ∈ Q, ∀ j' ∈ Q, qa j ≠ qb j'
  qaa : ∀ j ∈ Q, ∀ j' ∈ Q, qa j = qa j' → j = j'
  qbb : ∀ j ∈ Q, ∀ j' ∈ Q, qb j = qb j' → j = j'
  lm : Fin n → Pt n
  lc : Fin n → Bool
  lm_supp : ∀ j ∈ L, ∀ i, lm j i = true → i ∈ F ∨ i ∈ Q

/-- The dimension: the number of free variables. -/
def RDQ.dim (R : RDQ n) : ℕ := R.F.card

/-- The points of the source. -/
def RDQ.pts (R : RDQ n) : Set (Pt n) :=
  {x | (∀ j ∈ R.Q, x j = xor ((xor (x (R.qa j)) (R.ca j)) && (xor (x (R.qb j)) (R.cb j))) (R.cq j)) ∧
       ∀ j ∈ R.L, x j = xor (dot (R.lm j) x) (R.lc j)}

theorem RDQ.card_eq (R : RDQ n) : R.F.card + R.Q.card + R.L.card = n := by
  have h1 : (R.F ∪ R.Q ∪ R.L) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases R.cover i with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have h2 : Disjoint (R.F ∪ R.Q) R.L := Finset.disjoint_union_left.mpr ⟨R.hFL, R.hQL⟩
  have h3 := Finset.card_union_of_disjoint h2
  rw [h1, Finset.card_union_of_disjoint R.hFQ, Finset.card_univ, Fintype.card_fin] at h3
  omega

/-- The protected variables are distinct free variables: `2·|Q| ≤ |F|`. -/
theorem RDQ.two_Q_le (R : RDQ n) : 2 * R.Q.card ≤ R.dim := by
  have ha : (R.Q.image R.qa).card = R.Q.card :=
    Finset.card_image_of_injOn (fun j hj j' hj' h => R.qaa j hj j' hj' h)
  have hb : (R.Q.image R.qb).card = R.Q.card :=
    Finset.card_image_of_injOn (fun j hj j' hj' h => R.qbb j hj j' hj' h)
  have hd : Disjoint (R.Q.image R.qa) (R.Q.image R.qb) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j', hj', h⟩ := Finset.mem_image.mp hi'
    exact R.qab j hj j' hj' h.symm
  have hsub : R.Q.image R.qa ∪ R.Q.image R.qb ⊆ R.F := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h; exact R.qa_mem j hj
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h; exact R.qb_mem j hj
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, ha, hb] at this
  unfold RDQ.dim
  omega

/-- The linear constraints of Proposition 4: `x_{qa j} = 0`, the quadratic equations (now
affine), and the linear equations. -/
def RDQ.c1 (R : RDQ n) (j : Fin n) : Pt n × Bool := (single (R.qa j), false)

def RDQ.c2 (R : RDQ n) (j : Fin n) : Pt n × Bool :=
  if R.ca j = true then (mxor (single j) (single (R.qb j)), xor (R.cb j) (R.cq j)) else (single j, R.cq j)

def RDQ.c3 (R : RDQ n) (j : Fin n) : Pt n × Bool := (mxor (single j) (R.lm j), R.lc j)

noncomputable def RDQ.K (R : RDQ n) : List (Pt n × Bool) :=
  R.Q.toList.map R.c1 ++ R.Q.toList.map R.c2 ++ R.L.toList.map R.c3

theorem RDQ.K_length (R : RDQ n) : R.K.length = 2 * R.Q.card + R.L.card := by
  unfold RDQ.K
  simp only [List.length_append, List.length_map, Finset.length_toList]
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_15
  omega

private theorem wm__gh_jkivilin_e4363736_15 : True := trivial

theorem RDQ.mem_Sol_K (R : RDQ n) (x : Pt n) :
    x ∈ Sol R.K ↔ (∀ j ∈ R.Q, x (R.qa j) = false) ∧ (∀ j ∈ R.Q, dot (R.c2 j).1 x = (R.c2 j).2) ∧
      ∀ j ∈ R.L, xor (x j) (dot (R.lm j) x) = R.lc j := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · have := h (R.c1 j) (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩)))))
      rwa [RDQ.c1, dot_single'] at this
    · exact h (R.c2 j) (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩)))))
    · have := h (R.c3 j) (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩)))
      rwa [RDQ.c3, dot_mxor, dot_single'] at this
  · rintro ⟨h1, h2, h3⟩ q hq
    rcases List.mem_append.mp hq with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
        rw [RDQ.c1, dot_single']
        exact h1 j (Finset.mem_toList.mp hj)
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
        exact h2 j (Finset.mem_toList.mp hj)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      rw [RDQ.c3, dot_mxor, dot_single']
      exact h3 j (Finset.mem_toList.mp hj)

/-- **Proposition 4, inclusion:** the affine subspace lies in the source. -/
theorem RDQ.Sol_K_sub (R : RDQ n) : Sol R.K ⊆ R.pts := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := (R.mem_Sol_K x).mp hx
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have ha := h1 j hj
    have hc := h2 j hj
    unfold RDQ.c2 at hc
    rw [ha]
    cases hca : R.ca j
    · rw [hca] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, dot_single'] at hc
      rw [hc]; simp
    · rw [hca] at hc
      simp only [↓reduceIte, dot_mxor, dot_single'] at hc
      revert hc
      cases x j <;> cases x (R.qb j) <;> cases R.cb j <;> cases R.cq j <;> simp
  · have := h3 j hj
    revert this
    cases x j <;> cases dot (R.lm j) x <;> cases R.lc j <;> simp

/-- A point of the affine subspace: all free variables `false`. -/
def RDQ.z (R : RDQ n) : Pt n := fun j => if j ∈ R.Q then xor (R.ca j && R.cb j) (R.cq j) else false

def RDQ.x0 (R : RDQ n) : Pt n := fun j => if j ∈ R.L then xor (dot (R.lm j) R.z) (R.lc j) else R.z j

theorem RDQ.x0_F (R : RDQ n) {i : Fin n} (hi : i ∈ R.F) : R.x0 i = false := by
  unfold RDQ.x0 RDQ.z
  rw [ifn (Finset.disjoint_left.mp R.hFL hi), ifn (Finset.disjoint_left.mp R.hFQ hi)]

theorem RDQ.x0_Q (R : RDQ n) {j : Fin n} (hj : j ∈ R.Q) : R.x0 j = xor (R.ca j && R.cb j) (R.cq j) := by
  unfold RDQ.x0 RDQ.z
  rw [ifn (Finset.disjoint_left.mp R.hQL hj), ifp hj]

/-- **Proposition 4, non-emptiness.** -/
theorem RDQ.x0_mem (R : RDQ n) : R.x0 ∈ Sol R.K := by
  rw [R.mem_Sol_K]
  refine ⟨fun j hj => R.x0_F (R.qa_mem j hj), fun j hj => ?_, fun j hj => ?_⟩
  · unfold RDQ.c2
    cases hca : R.ca j
    · simp only [Bool.false_eq_true, ↓reduceIte, dot_single']
      rw [R.x0_Q hj, hca]; simp
    · simp only [↓reduceIte, dot_mxor, dot_single']
      rw [R.x0_Q hj, R.x0_F (R.qb_mem j hj), hca]; simp
  · have hd : dot (R.lm j) R.x0 = dot (R.lm j) R.z := by
      apply dot_congr
      intro i hi
      have hnL : i ∉ R.L := by
        rcases R.lm_supp j hj i hi with h | h
        · exact Finset.disjoint_left.mp R.hFL h
        · exact Finset.disjoint_left.mp R.hQL h
      unfold RDQ.x0
      rw [ifn hnL]
    rw [hd]
    have : R.x0 j = xor (dot (R.lm j) R.z) (R.lc j) := by unfold RDQ.x0; rw [ifp hj]
    rw [this]
    cases dot (R.lm j) R.z <;> cases R.lc j <;> rfl

/-- **Proposition 4.** An rdq-source of dimension `d` contains a nonempty solution set of
`n − (d − |Q|)` linear constraints, and `d − |Q| ≥ d/2`: an affine subspace of dimension at
least `d/2`. -/
theorem RDQ.contains_affine (R : RDQ n) :
    Sol R.K ⊆ R.pts ∧ (∃ x, x ∈ Sol R.K) ∧ R.K.length + (R.dim - R.Q.card) = n ∧ R.dim ≤ 2 * (R.dim - R.Q.card) := by
  have h1 := R.K_length
  have h2 := R.card_eq
  have h3 := R.two_Q_le
  unfold RDQ.dim at *
  exact ⟨R.Sol_K_sub, ⟨R.x0, R.x0_mem⟩, by omega, by omega⟩

/-- An rdq-disperser for dimension `d`: not constant on any rdq-source of dimension at least `d`. -/
def RdqDisp (n d : ℕ) (f : Pt n → Bool) : Prop :=
  ∀ R : RDQ n, d ≤ R.dim → ∀ x ∈ R.pts, ∃ y ∈ R.pts, f y ≠ f x

/-- **Corollary 2, with the dimensions explicit:** an affine disperser for dimension `d` is an
rdq-disperser for dimension `2d`. -/
theorem rdq_of_disp {d : ℕ} {f : Pt n → Bool} (hf : Disp n d f) : RdqDisp n (2 * d) f := by
  intro R hd x _
  obtain ⟨hsub, _, hlen, hdim⟩ := R.contains_affine
  obtain ⟨y, hy, hne⟩ := hf R.K (by omega) R.x0 R.x0_mem
  by_cases h : f R.x0 = f x
  · exact ⟨y, hsub hy, by rw [← h]; exact hne⟩
  · exact ⟨R.x0, hsub R.x0_mem, h⟩

end SP91

namespace SP92

/-- **The concrete family is an rdq-disperser** for dimension `2·dOf n`. -/
theorem FamC_rdq (n : ℕ) (hn : 1 ≤ n) :
    SP91.RdqDisp n (2 * dOf n hn) (fun x => FamC n hn (SP91.toZ x)) :=
  SP91.rdq_of_disp (SP91.disp_of_affine (FamC_disperser n hn))

end SP92


/-!
# Fair semicircuits, the measure, and FGHK's Theorem 1 conditional on the step lemma
-/

namespace SP101

open SP91
open scoped Classical

variable {n : ℕ}

/-- A node of a semicircuit: an input, a gate of the xor part, or an ordinary gate. -/
inductive Node (n : ℕ) where
  | inp (i : Fin n)
  | xg (k : ℕ)
  | og (k : ℕ)
deriving DecidableEq

/-- A gate of the xor part: `(ua ∧ a) ⊕ (ub ∧ b) ⊕ c`. With `ua = ub = true` it is `⊕` or `≡`;
the other choices are the passing and trivial gates. -/
structure XGate (n : ℕ) where
  a : Node n
  b : Node n
  ua : Bool
  ub : Bool
  c : Bool

/-- An ordinary gate: any binary function of two nodes. -/
structure OGate (n : ℕ) where
  op : Bool → Bool → Bool
  a : Node n
  b : Node n

/-- A semicircuit: `nx` gates forming a (possibly cyclic) xor-circuit, then a list of ordinary
gates; the output is a node, possibly negated. -/
structure Semi (n : ℕ) where
  nx : ℕ
  xgate : ℕ → XGate n
  ogates : List (OGate n)
  out : Node n
  neg : Bool

/-- What a gate of the xor part reads. -/
def rdX (x : Pt n) (v : ℕ → Bool) : Node n → Bool
  | .inp i => x i
  | .xg k => v k
  | .og _ => false

/-- `v` is consistent with the xor part on the input `x`. -/
def Semi.Consistent (C : Semi n) (x : Pt n) (v : ℕ → Bool) : Prop :=
  ∀ k, k < C.nx → v k = xor (xor ((C.xgate k).ua && rdX x v (C.xgate k).a)
    ((C.xgate k).ub && rdX x v (C.xgate k).b)) (C.xgate k).c

/-- **Fair:** for every input the xor part has exactly one consistent assignment (the square
linear system has full rank). -/
def Semi.Fair (C : Semi n) : Prop :=
  ∀ x, ∃ v, C.Consistent x v ∧ ∀ v', C.Consistent x v' → ∀ k, k < C.nx → v' k = v k

/-- The values of the xor part. -/
noncomputable def Semi.xval (C : Semi n) (x : Pt n) : ℕ → Bool :=
  if h : ∃ v, C.Consistent x v then Classical.choose h else fun _ => false

/-- What an ordinary gate reads, given the values `w` of the earlier ordinary gates. -/
def rdO (x : Pt n) (v : ℕ → Bool) (w : List Bool) : Node n → Bool
  | .inp i => x i
  | .xg k => v k
  | .og k => w.getD k false

def stepO (x : Pt n) (v : ℕ → Bool) (w : List Bool) (g : OGate n) : List Bool :=
  w ++ [g.op (rdO x v w g.a) (rdO x v w g.b)]

/-- The values of the ordinary gates. -/
noncomputable def Semi.oval (C : Semi n) (x : Pt n) : List Bool :=
  C.ogates.foldl (stepO x (C.xval x)) []

/-- The function computed. -/
noncomputable def Semi.eval (C : Semi n) (x : Pt n) : Bool :=
  xor (rdO x (C.xval x) (C.oval x) C.out) C.neg

/-- Well-formed: the xor part reads inputs and xor gates only; an ordinary gate reads inputs, xor
gates and earlier ordinary gates; the output is a node of the circuit. -/
def Node.okX (C : Semi n) : Node n → Prop
  | .inp _ => True
  | .xg k => k < C.nx
  | .og _ => False

def Node.okO (C : Semi n) (j : ℕ) : Node n → Prop
  | .inp _ => True
  | .xg k => k < C.nx
  | .og k => k < j

structure Semi.WF (C : Semi n) : Prop where
  x : ∀ k, k < C.nx → Node.okX C (C.xgate k).a ∧ Node.okX C (C.xgate k).b
  o : ∀ j (h : j < C.ogates.length), Node.okO C j C.ogates[j].a ∧ Node.okO C j C.ogates[j].b
  out : Node.okO C C.ogates.length C.out

/-- The number of gates. -/
def Semi.g (C : Semi n) : ℕ := C.nx + C.ogates.length

/-- Ordinary gate number `j` (a dummy gate beyond the list). -/
def Semi.ogate (C : Semi n) (j : ℕ) : OGate n := C.ogates.getD j ⟨fun _ _ => false, .og 0, .og 0⟩

/-- The out-degree of a node: the number of gate inputs that read it. -/
noncomputable def Semi.outdeg (C : Semi n) (s : Node n) : ℕ :=
  ((Finset.range C.nx).filter (fun k => (C.xgate k).a = s)).card +
  ((Finset.range C.nx).filter (fun k => (C.xgate k).b = s)).card +
  ((Finset.range C.ogates.length).filter (fun j => (C.ogate j).a = s)).card +
  ((Finset.range C.ogates.length).filter (fun j => (C.ogate j).b = s)).card

/-- An and-type operation: `(u ⊕ a)(v ⊕ b) ⊕ c`. -/
def IsAnd (op : Bool → Bool → Bool) : Prop := ∃ a b c, ∀ u v, op u v = xor (xor u a && xor v b) c

/-- **Troubled gate:** an and-type ordinary gate of out-degree 1 fed by two different inputs, each
of out-degree 2. -/
def Semi.Troubled (C : Semi n) (j : ℕ) : Prop :=
  j < C.ogates.length ∧ ∃ i i' : Fin n, i ≠ i' ∧ IsAnd (C.ogate j).op ∧
    (C.ogate j).a = .inp i ∧ (C.ogate j).b = .inp i' ∧
    C.outdeg (.og j) = 1 ∧ C.outdeg (.inp i) = 2 ∧ C.outdeg (.inp i') = 2

/-- The number of troubled gates. -/
noncomputable def Semi.t (C : Semi n) : ℕ := ((Finset.range C.ogates.length).filter C.Troubled).card

/-- An input is protected if it occurs on the right-hand side of a quadratic equation. -/
def IsProtected (R : RDQ n) (i : Fin n) : Prop := ∃ j ∈ R.Q, R.qa j = i ∨ R.qb j = i

/-- The number of influential inputs: those that feed a gate or are protected. -/
noncomputable def Semi.infl (C : Semi n) (R : RDQ n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => 1 ≤ C.outdeg (.inp i) ∨ IsProtected R i)).card
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_16

/-- `C` computes `f` on the source `R`: a fair, well-formed semicircuit that reads free variables
only and agrees with `f` on the points of `R`. -/
structure Computes (C : Semi n) (R : RDQ n) (f : Pt n → Bool) : Prop where
  fair : C.Fair
  wf : C.WF
  free : ∀ i, (1 ≤ C.outdeg (.inp i) ∨ C.out = .inp i) → i ∈ R.F
  val : ∀ x ∈ R.pts, C.eval x = f x

/-- **The measure, times 43:** `43·µ = 43·g + 65·q + t + 260·i`
(`α_Q = 65/43`, `α_T = 1/43`, `α_I = 260/43`). -/
noncomputable def mu43 (C : Semi n) (R : RDQ n) : ℕ := 43 * C.g + 65 * R.Q.card + C.t + 260 * C.infl R

/-- **The step lemma (FGHK, Theorem 2), as a statement about `n`, `d`, `f`.** For every source
of dimension `s ≥ d + 2` and every circuit of least measure for it there are a smaller source
and a circuit for it with `µ' ≤ µ − δ·(s − s')`, `δ = 390/43`. -/
def Step (n d : ℕ) (f : Pt n → Bool) : Prop :=
  ∀ (R : RDQ n) (C : Semi n), d + 2 ≤ R.dim → Computes C R f →
    (∀ C₂ : Semi n, Computes C₂ R f → mu43 C R ≤ mu43 C₂ R) →
    ∃ (R' : RDQ n) (C' : Semi n), R'.dim < R.dim ∧ Computes C' R' f ∧
      mu43 C' R' + 390 * (R.dim - R'.dim) ≤ mu43 C R

/-- **FGHK Theorem 1, from the step lemma:** `43·µ(C, R) ≥ 390·(s − d − 2)`. -/
theorem theorem1 {d : ℕ} {f : Pt n → Bool} (hstep : Step n d f) :
    ∀ (s : ℕ) (R : RDQ n) (C : Semi n), R.dim = s → Computes C R f → 390 * (s - d - 2) ≤ mu43 C R := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro R C hs hC
    by_cases hsd : d + 2 ≤ s
    · -- a circuit of least measure
      have hex : ∃ m, ∃ C₂ : Semi n, Computes C₂ R f ∧ mu43 C₂ R = m := ⟨_, C, hC, rfl⟩
      obtain ⟨C₀, hC₀, hm⟩ := Nat.find_spec hex
      have hmin : ∀ C₂ : Semi n, Computes C₂ R f → mu43 C₀ R ≤ mu43 C₂ R := by
        intro C₂ h₂
        rw [hm]
        exact Nat.find_min' hex ⟨C₂, h₂, rfl⟩
      obtain ⟨R', C', hlt, hC', hle⟩ := hstep R C₀ (by omega) hC₀ hmin
      have h1 := ih R'.dim (by omega) R' C' rfl hC'
      have h2 := hmin C hC
      have e : 390 * (s - d - 2) ≤ 390 * (R'.dim - d - 2) + 390 * (R.dim - R'.dim) := by
        rw [← Nat.mul_add]
        apply Nat.mul_le_mul_left
        omega
      omega
    · have : s - d - 2 = 0 := by omega
      rw [this]; omega

/-- The source with every variable free. -/
def fullSrc (n : ℕ) : RDQ n where
  F := Finset.univ
  Q := ∅
  L := ∅
  hFQ := Finset.disjoint_empty_right _
  hFL := Finset.disjoint_empty_right _
  hQL := Finset.disjoint_empty_right _
  cover := fun i => Or.inl (Finset.mem_univ i)
  qa := id
  qb := id
  ca := fun _ => false
  cb := fun _ => false
  cq := fun _ => false
  qa_mem := fun j hj => absurd hj (Finset.notMem_empty j)
  qb_mem := fun j hj => absurd hj (Finset.notMem_empty j)
  qab := fun j hj => absurd hj (Finset.notMem_empty j)
  qaa := fun j hj => absurd hj (Finset.notMem_empty j)
  qbb := fun j hj => absurd hj (Finset.notMem_empty j)
  lm := fun _ _ => false
  lc := fun _ => false
  lm_supp := fun j hj => absurd hj (Finset.notMem_empty j)

private theorem wm__gh_jkivilin_e4363736_16 : True := trivial

theorem fullSrc_dim : (fullSrc n).dim = n := by simp [RDQ.dim, fullSrc]

theorem infl_le (C : Semi n) (R : RDQ n) : C.infl R ≤ n := by
  unfold Semi.infl
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

/-- **FGHK Corollary 3 with explicit constants, from the step lemma and the bound of Lemma 3.**
If `f` is an affine disperser for dimension `d`, the step lemma holds for the rdq-dimension `2d`,
and the circuit `C` for `f` has fewer than `n/2 + 5d/2` troubled gates, then
`86·g > 259·n − 1565·d − 1560`, that is `g > (3 + 1/86)·n − 18.2·d − 18.2`. -/
theorem corollary3 {d : ℕ} {f : Pt n → Bool} (hstep : Step n (2 * d) f) (C : Semi n)
    (hC : Computes C (fullSrc n) f) (hL3 : 2 * C.t < n + 5 * d) :
    259 * n < 86 * C.g + 1565 * d + 1560 := by
  have h1 := theorem1 hstep n (fullSrc n) C fullSrc_dim hC
  have h2 := infl_le C (fullSrc n)
  have hq : (fullSrc n).Q.card = 0 := by simp [fullSrc]
  unfold mu43 at h1
  rw [hq] at h1
  omega

end SP101

namespace SP92

/-- **The conditional bound for the concrete family.** If the step lemma holds for `FamC n` at
rdq-dimension `2·dOf n`, then every fair semicircuit for `FamC n` with fewer than
`n/2 + 5·dOf n/2` troubled gates has more than `(259·n − 1565·dOf n − 1560)/86` gates. -/
theorem FamC_fghk_conditional (n : ℕ) (hn : 1 ≤ n)
    (hstep : SP101.Step n (2 * dOf n hn) (fun x => FamC n hn (SP91.toZ x)))
    (C : SP101.Semi n) (hC : SP101.Computes C (SP101.fullSrc n) (fun x => FamC n hn (SP91.toZ x)))
    (hL3 : 2 * C.t < n + 5 * dOf n hn) :
    259 * n < 86 * C.g + 1565 * dOf n hn + 1560 :=
  SP101.corollary3 hstep C hC hL3

end SP92


/-!
# Lemma 3 (FGHK): the number of troubled gates. Part A: values of ordinary circuits
-/

namespace SP101

open SP91
open scoped Classical

variable {n : ℕ}

theorem foldO_length (x : Pt n) (v : ℕ → Bool) : ∀ (l : List (OGate n)) (w : List Bool),
    (l.foldl (stepO x v) w).length = w.length + l.length := by
  intro l
  induction l with
  | nil => intro w; simp
  | cons g l ih =>
    intro w
    rw [List.foldl_cons, ih]
    simp [stepO]; omega

theorem foldO_prefix (x : Pt n) (v : ℕ → Bool) : ∀ (l : List (OGate n)) (w : List Bool),
    ∃ t, l.foldl (stepO x v) w = w ++ t := by
  intro l
  induction l with
  | nil => intro w; exact ⟨[], by simp⟩
  | cons g l ih =>
    intro w
    obtain ⟨t, ht⟩ := ih (stepO x v w g)
    refine ⟨[g.op (rdO x v w g.a) (rdO x v w g.b)] ++ t, ?_⟩
    rw [List.foldl_cons, ht]
    simp [stepO]

theorem foldO_at (x : Pt n) (v : ℕ → Bool) (l : List (OGate n)) (w : List Bool) (j : ℕ) (hj : j < l.length) :
    ∃ t, l.foldl (stepO x v) w = stepO x v ((l.take j).foldl (stepO x v) w) l[j] ++ t := by
  have e : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  obtain ⟨t, ht⟩ := foldO_prefix x v (l.drop (j + 1)) (stepO x v ((l.take j).foldl (stepO x v) w) l[j])
  refine ⟨t, ?_⟩
  conv_lhs => rw [e]
  rw [List.foldl_append, List.foldl_cons]
  exact ht

/-- The value of ordinary gate `j`. -/
noncomputable def Semi.val (C : Semi n) (x : Pt n) (j : ℕ) : Bool := (C.oval x).getD j false

/-- The value of a node. -/
noncomputable def Semi.nval (C : Semi n) (x : Pt n) (s : Node n) : Bool := rdO x (C.xval x) (C.oval x) s

theorem ogate_eq (C : Semi n) (j : ℕ) (hj : j < C.ogates.length) : C.ogate j = C.ogates[j] := by
  unfold Semi.ogate
  exact List.getD_eq_getElem _ _ hj

theorem rdO_prefix (x : Pt n) (v : ℕ → Bool) (W t : List Bool) (j : ℕ) (hW : W.length = j) (C : Semi n)
    (s : Node n) (hs : Node.okO C j s) : rdO x v (W ++ t) s = rdO x v W s := by
  cases s with
  | inp i => rfl
  | xg k => rfl
  | og k =>
    have hk : k < W.length := by rw [hW]; exact hs
    exact getD_app_lt W t k hk

/-- A gate's value from the values of the nodes it reads. -/
theorem val_eq (C : Semi n) (hW : C.WF) (x : Pt n) (j : ℕ) (hj : j < C.ogates.length) :
    C.val x j = (C.ogate j).op (C.nval x (C.ogate j).a) (C.nval x (C.ogate j).b) := by
  obtain ⟨t, ht⟩ := foldO_at x (C.xval x) C.ogates [] j hj
  have hlen : ((C.ogates.take j).foldl (stepO x (C.xval x)) []).length = j := by
    rw [foldO_length, List.length_take, Nat.min_eq_left (le_of_lt hj)]
    simp
  generalize (C.ogates.take j).foldl (stepO x (C.xval x)) [] = W at ht hlen
  obtain ⟨e, he⟩ : ∃ e, e = C.ogates[j].op (rdO x (C.xval x) W C.ogates[j].a) (rdO x (C.xval x) W C.ogates[j].b) :=
    ⟨_, rfl⟩
  have hov : C.oval x = W ++ ([e] ++ t) := by
    unfold Semi.oval
    rw [ht, he]
    show (W ++ [_]) ++ t = W ++ ([_] ++ t)
    rw [List.append_assoc]
  have h1 := (hW.o j hj).1
  have h2 := (hW.o j hj).2
  have ha : C.nval x C.ogates[j].a = rdO x (C.xval x) W C.ogates[j].a := by
    unfold Semi.nval
    rw [hov]
    exact rdO_prefix x _ W _ j hlen C _ h1
  have hb : C.nval x C.ogates[j].b = rdO x (C.xval x) W C.ogates[j].b := by
    unfold Semi.nval
    rw [hov]
    exact rdO_prefix x _ W _ j hlen C _ h2
  rw [ogate_eq C j hj, ha, hb, ← he]
  unfold Semi.val
  rw [hov, ← List.append_assoc, ← hlen]
  exact getD_app_len W t e

theorem oval_length (C : Semi n) (x : Pt n) : (C.oval x).length = C.ogates.length := by
  unfold Semi.oval
  rw [foldO_length]
  simp

/-- **Two inputs give the same gate values** if every gate that reads an input on which they
differ has the same value on both (ordinary circuits). -/
theorem val_congr (C : Semi n) (hW : C.WF) (hnx : C.nx = 0) (p p' : Pt n)
    (h : ∀ j, j < C.ogates.length → ∀ i, ((C.ogate j).a = .inp i ∨ (C.ogate j).b = .inp i) → p i ≠ p' i →
      C.val p j = C.val p' j) :
    ∀ j, j < C.ogates.length → C.val p j = C.val p' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases hd : ∃ i, ((C.ogate j).a = .inp i ∨ (C.ogate j).b = .inp i) ∧ p i ≠ p' i
    · obtain ⟨i, hi, hne⟩ := hd
      exact h j hj i hi hne
    · have hd' : ∀ i, ((C.ogate j).a = .inp i ∨ (C.ogate j).b = .inp i) → p i = p' i :=
        fun i hi => by_contra fun hne => hd ⟨i, hi, hne⟩
      rw [val_eq C hW p j hj, val_eq C hW p' j hj]
      have key : ∀ s : Node n, Node.okO C j s → (s = (C.ogate j).a ∨ s = (C.ogate j).b) →
          C.nval p s = C.nval p' s := by
        intro s hs hsab
        cases s with
        | inp i =>
          refine hd' i ?_
          rcases hsab with h1 | h1
          · exact Or.inl h1.symm
          · exact Or.inr h1.symm
        | xg k =>
          exfalso
          have hk : k < C.nx := hs
          omega
        | og k =>
          have hk : k < j := hs
          exact ih k hk (lt_trans hk hj)
      have ho := hW.o j hj
      rw [← ogate_eq C j hj] at ho
      rw [key _ ho.1 (Or.inl rfl), key _ ho.2 (Or.inr rfl)]

theorem eval_congr (C : Semi n) (hW : C.WF) (hnx : C.nx = 0) (p p' : Pt n)
    (h : ∀ j, j < C.ogates.length → ∀ i, ((C.ogate j).a = .inp i ∨ (C.ogate j).b = .inp i) → p i ≠ p' i →
      C.val p j = C.val p' j)
    (hout : ∀ i, C.out = .inp i → p i = p' i) : C.eval p = C.eval p' := by
  have hv := val_congr C hW hnx p p' h
  unfold Semi.eval
  congr 1
  have ho := hW.out
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_17
  cases hs : C.out with
  | inp i => exact hout i hs
  | xg k =>
    exfalso
    rw [hs] at ho
    have hk : k < C.nx := ho
    omega
  | og k =>
    rw [hs] at ho
    exact hv k ho

end SP101

/-!
# Lemma 3, part B: counting troubled gates
-/

namespace SP101

open SP91
open scoped Classical

variable {n : ℕ}

/-- Ordinary gate `j` reads input `i`. -/
def Semi.rdI (C : Semi n) (j : ℕ) (i : Fin n) : Prop := (C.ogate j).a = .inp i ∨ (C.ogate j).b = .inp i

private theorem wm__gh_jkivilin_e4363736_17 : True := trivial

noncomputable def Semi.Readers (C : Semi n) (i : Fin n) : Finset ℕ :=
  (Finset.range C.ogates.length).filter (fun j => C.rdI j i)

noncomputable def Semi.TG (C : Semi n) : Finset ℕ := (Finset.range C.ogates.length).filter C.Troubled

/-- The troubled gates that read input `i`. -/
noncomputable def Semi.Tg (C : Semi n) (i : Fin n) : Finset ℕ := C.TG.filter (fun j => C.rdI j i)

theorem mem_Tg {C : Semi n} {i : Fin n} {j : ℕ} : j ∈ C.Tg i ↔ C.Troubled j ∧ C.rdI j i := by
  unfold Semi.Tg Semi.TG
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1.1, h1⟩, h2⟩

theorem Tg_sub_Readers (C : Semi n) (i : Fin n) : C.Tg i ⊆ C.Readers i := by
  intro j hj
  obtain ⟨h1, h2⟩ := mem_Tg.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1.1, h2⟩

theorem Readers_card_le (C : Semi n) (i : Fin n) : (C.Readers i).card ≤ C.outdeg (.inp i) := by
  have hsub : C.Readers i ⊆ (Finset.range C.ogates.length).filter (fun j => (C.ogate j).a = .inp i) ∪
      (Finset.range C.ogates.length).filter (fun j => (C.ogate j).b = .inp i) := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
    rcases h2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, h⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((Finset.range C.ogates.length).filter (fun j => (C.ogate j).a = .inp i))
    ((Finset.range C.ogates.length).filter (fun j => (C.ogate j).b = .inp i))
  unfold Semi.outdeg
  omega

theorem troubled_reads {C : Semi n} {i : Fin n} {j : ℕ} (hT : C.Troubled j) (hr : C.rdI j i) :
    C.outdeg (.inp i) = 2 := by
  obtain ⟨_, i1, i2, _, _, ha, hb, _, h1, h2⟩ := hT
  rcases hr with h | h
  · rw [ha] at h; cases h; exact h1
  · rw [hb] at h; cases h; exact h2

theorem Readers_card_le_two {C : Semi n} {i : Fin n} {j : ℕ} (hj : j ∈ C.Tg i) : (C.Readers i).card ≤ 2 := by
  obtain ⟨h1, h2⟩ := mem_Tg.mp hj
  have := Readers_card_le C i
  rw [troubled_reads h1 h2] at this
  exact this

theorem Tg_card_le (C : Semi n) (i : Fin n) : (C.Tg i).card ≤ 2 := by
  by_cases h : C.Tg i = ∅
  · rw [h]; simp
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
    exact le_trans (Finset.card_le_card (Tg_sub_Readers C i)) (Readers_card_le_two hj)

theorem Readers_eq_Tg {C : Semi n} {i : Fin n} (h : (C.Tg i).card = 2) : C.Readers i = C.Tg i := by
  have hne : C.Tg i ≠ ∅ := by intro h0; rw [h0] at h; simp at h
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  exact (Finset.eq_of_subset_of_card_le (Tg_sub_Readers C i) (by rw [h]; exact Readers_card_le_two hj)).symm

/-- A troubled gate reads exactly two inputs. -/
theorem ins_card {C : Semi n} {j : ℕ} (hT : C.Troubled j) :
    (Finset.univ.filter (fun i : Fin n => C.rdI j i)).card = 2 := by
  obtain ⟨_, i1, i2, hne, _, ha, hb, _, _, _⟩ := hT
  have : Finset.univ.filter (fun i : Fin n => C.rdI j i) = {i1, i2} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h | h⟩
      · rw [ha] at h; cases h; exact Or.inl rfl
      · rw [hb] at h; cases h; exact Or.inr rfl
    · rintro (h | h)
      · exact ⟨Finset.mem_univ _, Or.inl (by rw [ha, h])⟩
      · exact ⟨Finset.mem_univ _, Or.inr (by rw [hb, h])⟩
  rw [this, Finset.card_pair hne]

/-- Double counting: the troubled gates, counted through the inputs they read. -/
theorem sum_Tg (C : Semi n) : ∑ i : Fin n, (C.Tg i).card = 2 * C.t := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (Fin n))) (t := C.TG) (r := fun i j => C.rdI j i)
  have e1 : ∀ i : Fin n, C.TG.bipartiteAbove (fun i j => C.rdI j i) i = C.Tg i := fun i => rfl
  have e2 : ∀ j ∈ C.TG, ((Finset.univ : Finset (Fin n)).bipartiteBelow (fun i j => C.rdI j i) j).card = 2 := by
    intro j hj
    exact ins_card (Finset.mem_filter.mp hj).2
  simp only [e1] at h
  rw [h, Finset.sum_congr rfl e2, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- The inputs both of whose readers are troubled gates. -/
noncomputable def Semi.T2 (C : Semi n) : Finset (Fin n) := Finset.univ.filter (fun i => (C.Tg i).card = 2)

theorem T2_card (C : Semi n) : 2 * C.t ≤ n + C.T2.card := by
  rw [← sum_Tg]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), (C.Tg i).card ≤ 1 + (if (C.Tg i).card = 2 then 1 else 0) := by
    intro i _
    have := Tg_card_le C i
    by_cases h : (C.Tg i).card = 2
    · rw [ifp h]; omega
    · rw [ifn h]; omega
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Finset.sum_boole] at h2
  exact_mod_cast h2

/-- The neighbours of an input: the other inputs of its troubled gates. -/
noncomputable def Semi.Nb (C : Semi n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun y => y ≠ i ∧ ∃ j ∈ C.Tg i, C.rdI j y)

theorem mem_Nb {C : Semi n} {i y : Fin n} : y ∈ C.Nb i ↔ y ≠ i ∧ ∃ j, C.Troubled j ∧ C.rdI j i ∧ C.rdI j y := by
  unfold Semi.Nb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, j, hj, h2⟩
    obtain ⟨h3, h4⟩ := mem_Tg.mp hj
    exact ⟨h1, j, h3, h4, h2⟩
  · rintro ⟨h1, j, h3, h4, h2⟩
    exact ⟨h1, j, mem_Tg.mpr ⟨h3, h4⟩, h2⟩

theorem Nb_symm {C : Semi n} {i y : Fin n} (h : y ∈ C.Nb i) : i ∈ C.Nb y := by
  obtain ⟨h1, j, h2, h3, h4⟩ := mem_Nb.mp h
  exact mem_Nb.mpr ⟨fun e => h1 e.symm, j, h2, h4, h3⟩

theorem Nb_card_le (C : Semi n) (i : Fin n) : (C.Nb i).card ≤ 2 := by
  have hsub : C.Nb i ⊆ (C.Tg i).biUnion (fun j => (Finset.univ.filter (fun y : Fin n => C.rdI j y)).erase i) := by
    intro y hy
    obtain ⟨h1, j, h2, h3, h4⟩ := mem_Nb.mp hy
    exact Finset.mem_biUnion.mpr ⟨j, mem_Tg.mpr ⟨h2, h3⟩,
      Finset.mem_erase.mpr ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩⟩⟩
  have h1 : ∀ j ∈ C.Tg i, ((Finset.univ.filter (fun y : Fin n => C.rdI j y)).erase i).card ≤ 1 := by
    intro j hj
    obtain ⟨h2, h3⟩ := mem_Tg.mp hj
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩), ins_card h2]
  calc (C.Nb i).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ C.Tg i, ((Finset.univ.filter (fun y : Fin n => C.rdI j y)).erase i).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ C.Tg i, 1 := Finset.sum_le_sum h1
    _ = (C.Tg i).card := by simp
    _ ≤ 2 := Tg_card_le C i

/-- The inputs within distance two of `i`. -/
noncomputable def Semi.Rem (C : Semi n) (i : Fin n) : Finset (Fin n) :=
  insert i (C.Nb i ∪ (C.Nb i).biUnion (fun y => (C.Nb y).erase i))

theorem Rem_card_le (C : Semi n) (i : Fin n) : (C.Rem i).card ≤ 5 := by
  have h1 : ∀ y ∈ C.Nb i, ((C.Nb y).erase i).card ≤ 1 := by
    intro y hy
    rw [Finset.card_erase_of_mem (Nb_symm hy)]
    have := Nb_card_le C y
    omega
  have h2 : ((C.Nb i).biUnion (fun y => (C.Nb y).erase i)).card ≤ 2 :=
    calc _ ≤ ∑ y ∈ C.Nb i, ((C.Nb y).erase i).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ C.Nb i, 1 := Finset.sum_le_sum h1
      _ = (C.Nb i).card := by simp
      _ ≤ 2 := Nb_card_le C i
  have h3 := Finset.card_insert_le i (C.Nb i ∪ (C.Nb i).biUnion (fun y => (C.Nb y).erase i))
  have h4 := Finset.card_union_le (C.Nb i) ((C.Nb i).biUnion (fun y => (C.Nb y).erase i))
  have h5 := Nb_card_le C i
  unfold Semi.Rem
  omega

theorem mem_Rem {C : Semi n} {i x : Fin n} :
    x ∈ C.Rem i ↔ x = i ∨ x ∈ C.Nb i ∨ ∃ y ∈ C.Nb i, x ≠ i ∧ x ∈ C.Nb y := by
  unfold Semi.Rem
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase]

theorem Rem_symm {C : Semi n} {i x : Fin n} (h : x ∈ C.Rem i) : i ∈ C.Rem x := by
  rcases mem_Rem.mp h with h | h | ⟨y, hy, hne, hx⟩
  · exact mem_Rem.mpr (Or.inl h.symm)
  · exact mem_Rem.mpr (Or.inr (Or.inl (Nb_symm h)))
  · exact mem_Rem.mpr (Or.inr (Or.inr ⟨y, Nb_symm hx, fun e => hne e.symm, Nb_symm hy⟩))

/-- From `5d` inputs one can pick `d` that are pairwise at distance at least three. -/
theorem far_select (C : Semi n) : ∀ (d : ℕ) (S : Finset (Fin n)), 5 * d ≤ S.card →
    ∃ X, X ⊆ S ∧ X.card = d ∧ ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → x' ∉ C.Rem x := by
  intro d
  induction d with
  | zero => intro S _; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ d ih =>
    intro S hS
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨x, hx⟩ := hne
    have hcard : 5 * d ≤ (S \ C.Rem x).card := by
      have h1 := Finset.card_sdiff_add_card_inter S (C.Rem x)
      have h2 : (S ∩ C.Rem x).card ≤ 5 := le_trans (Finset.card_le_card Finset.inter_subset_right) (Rem_card_le C x)
      omega
    obtain ⟨X, hXS, hXc, hfar⟩ := ih (S \ C.Rem x) hcard
    have hxX : x ∉ X := by
      intro h
      have := (Finset.mem_sdiff.mp (hXS h)).2
      exact this (mem_Rem.mpr (Or.inl rfl))
    refine ⟨insert x X, ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]; exact hx
      · exact (Finset.mem_sdiff.mp (hXS h)).1
    · rw [Finset.card_insert_of_notMem hxX, hXc]
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with h | h
      · rcases Finset.mem_insert.mp hb with h' | h'
        · exact absurd (h.trans h'.symm) hab
        · rw [h]; exact (Finset.mem_sdiff.mp (hXS h')).2
      · rcases Finset.mem_insert.mp hb with h' | h'
        · rw [h']
          intro hc
          exact (Finset.mem_sdiff.mp (hXS h)).2 (Rem_symm hc)
        · exact hfar a h b h' hab

end SP101

/-!
# Lemma 3, part C: killing the two troubled gates of an input
-/

namespace SP101

open SP91
open scoped Classical

variable {n : ℕ}

theorem bk1 (u α β γ : Bool) : xor ((xor u α) && (xor β β)) γ = γ := by
  cases u <;> cases α <;> cases β <;> cases γ <;> rfl

theorem bk2 (w α β γ : Bool) : xor ((xor α α) && (xor w β)) γ = γ := by
  cases w <;> cases α <;> cases β <;> cases γ <;> rfl
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_18

private theorem wm__gh_jkivilin_e4363736_18 : True := trivial

theorem bk3 (u w α β γ : Bool) (h : xor u w = !(xor α β)) : xor ((xor u α) && (xor w β)) γ = γ := by
  revert h
  cases u <;> cases w <;> cases α <;> cases β <;> cases γ <;> simp

theorem bk4 (u w α β γ : Bool) (h : xor u w = !(xor α β)) : xor ((xor u (!α)) && (xor w (!β))) γ = γ := by
  revert h
  cases u <;> cases w <;> cases α <;> cases β <;> cases γ <;> simp

theorem bne {a b : Bool} (h : a ≠ b) : b = !a := by
  revert h
  cases a <;> cases b <;> simp

/-- A troubled gate reads nothing but its two inputs. -/
theorem reads3 {C : Semi n} {j : ℕ} (hT : C.Troubled j) {a b c : Fin n} (ha : C.rdI j a) (hb : C.rdI j b)
    (hab : a ≠ b) (hc : C.rdI j c) : c = a ∨ c = b := by
  obtain ⟨_, i1, i2, _, _, h1, h2, _, _, _⟩ := hT
  have key : ∀ z, C.rdI j z → z = i1 ∨ z = i2 := by
    intro z hz
    rcases hz with h | h
    · rw [h1] at h; cases h; exact Or.inl rfl
    · rw [h2] at h; cases h; exact Or.inr rfl
  rcases key a ha with ea | ea <;> rcases key b hb with eb | eb <;> rcases key c hc with ec | ec
  all_goals first
    | exact Or.inl (ec.trans ea.symm)
    | exact Or.inr (ec.trans eb.symm)
    | exact absurd (ea.trans eb.symm) hab

/-- The value of a troubled gate as a function of the input `i` it reads and its other input. -/
theorem kill_data {C : Semi n} (hW : C.WF) {j : ℕ} (hT : C.Troubled j) {i : Fin n} (hr : C.rdI j i) :
    ∃ y, y ≠ i ∧ C.rdI j y ∧ ∃ α β γ : Bool, ∀ p : Pt n,
      C.val p j = xor ((xor (p i) α) && (xor (p y) β)) γ := by
  have hT' := hT
  obtain ⟨hj, i1, i2, hne, ⟨a0, b0, c0, hop⟩, h1, h2, _, _, _⟩ := hT
  have hv : ∀ p : Pt n, C.val p j = xor ((xor (p i1) a0) && (xor (p i2) b0)) c0 := by
    intro p
    rw [val_eq C hW p j hj, h1, h2, hop]
    rfl
  rcases hr with h | h
  · rw [h1] at h; cases h
    exact ⟨i2, fun e => hne e.symm, Or.inr h2, a0, b0, c0, hv⟩
  · rw [h2] at h; cases h
    refine ⟨i1, hne, Or.inl h1, b0, a0, c0, fun p => ?_⟩
    rw [hv p, Bool.and_comm]

/-- **The cell of an input both of whose readers are troubled.** There are at most `|N[x]| − 1`
linear constraints on the coordinates `N[x] = {x} ∪ Nb x`, satisfiable by a point supported
there, such that any two points satisfying them give equal values to every gate that reads a
coordinate of `N[x]` on which they differ. -/
theorem cell {C : Semi n} (hW : C.WF) (x : Fin n) (hx : (C.Tg x).card = 2) :
    ∃ (K : List (Pt n × Bool)) (q : Pt n),
      (∀ i, q i = true → i ∈ insert x (C.Nb x)) ∧
      (∀ c ∈ K, ∀ i, c.1 i = true → i ∈ insert x (C.Nb x)) ∧
      q ∈ Sol K ∧ K.length + 1 ≤ (insert x (C.Nb x)).card ∧
      ∀ p p' : Pt n, p ∈ Sol K → p' ∈ Sol K → ∀ i ∈ insert x (C.Nb x), p i ≠ p' i →
        ∀ j, j < C.ogates.length → C.rdI j i → C.val p j = C.val p' j := by
  obtain ⟨j1, j2, hj12, hTg⟩ := Finset.card_eq_two.mp hx
  have hj1 : j1 ∈ C.Tg x := by rw [hTg]; simp
  have hj2 : j2 ∈ C.Tg x := by rw [hTg]; simp
  obtain ⟨hT1, hr1⟩ := mem_Tg.mp hj1
  obtain ⟨hT2, hr2⟩ := mem_Tg.mp hj2
  obtain ⟨y1, hy1, hry1, α1, β1, γ1, hv1⟩ := kill_data hW hT1 hr1
  obtain ⟨y2, hy2, hry2, α2, β2, γ2, hv2⟩ := kill_data hW hT2 hr2
  -- the readers of x
  have hRx : ∀ j, j < C.ogates.length → C.rdI j x → j = j1 ∨ j = j2 := by
    intro j hj hr
    have : j ∈ C.Readers x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hr⟩
    rw [Readers_eq_Tg hx, hTg] at this
    simpa using this
  -- the neighbours of x
  have hNb : ∀ y, y ∈ C.Nb x ↔ y = y1 ∨ y = y2 := by
    intro y
    constructor
    · intro hy
      obtain ⟨hne, j, hT, hrx, hry⟩ := mem_Nb.mp hy
      rcases hRx j hT.1 hrx with e | e
      · subst e
        rcases reads3 hT hr1 hry1 (fun e => hy1 e.symm) hry with h | h
        · exact absurd h hne
        · exact Or.inl h
      · subst e
        rcases reads3 hT hr2 hry2 (fun e => hy2 e.symm) hry with h | h
        · exact absurd h hne
        · exact Or.inr h
    · rintro (h | h)
      · rw [h]; exact mem_Nb.mpr ⟨hy1, j1, hT1, hr1, hry1⟩
      · rw [h]; exact mem_Nb.mpr ⟨hy2, j2, hT2, hr2, hry2⟩
  have hN : ∀ i, i ∈ insert x (C.Nb x) ↔ i = x ∨ i = y1 ∨ i = y2 := by
    intro i
    rw [Finset.mem_insert, hNb]
  have hsingle : ∀ (a : Fin n) (i : Fin n), single a i = true → i = a := by
    intro a i h
    simpa [single] using h
  by_cases hy : y1 = y2
  · -- both gates read x and y := y1
    subst hy
    have hRy : ∀ j, j < C.ogates.length → C.rdI j y1 → j = j1 ∨ j = j2 := by
      intro j hj hr
      have h1 : j1 ∈ C.Tg y1 := mem_Tg.mpr ⟨hT1, hry1⟩
      have h2 : j2 ∈ C.Tg y1 := mem_Tg.mpr ⟨hT2, hry2⟩
      have hc : (C.Tg y1).card = 2 := by
        have hle := Tg_card_le C y1
        have hsub : ({j1, j2} : Finset ℕ) ⊆ C.Tg y1 := by
          intro z hz
          rcases Finset.mem_insert.mp hz with e | e
          · rw [e]; exact h1
          · rw [Finset.mem_singleton.mp e]; exact h2
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hj12] at this
        omega
      have : j ∈ C.Readers y1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hr⟩
      rw [Readers_eq_Tg hc] at this
      have hsub : C.Tg y1 = {j1, j2} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rcases Finset.mem_insert.mp hz with e | e
          · rw [e]; exact h1
          · rw [Finset.mem_singleton.mp e]; exact h2
        · rw [hc, Finset.card_pair hj12]
      rw [hsub] at this
      simpa using this
    have hcard : 2 ≤ (insert x (C.Nb x)).card := by
      have hsub : ({x, y1} : Finset (Fin n)) ⊆ insert x (C.Nb x) := by
        intro z hz
        rw [hN]
        rcases Finset.mem_insert.mp hz with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp e))
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (fun e => hy1 e.symm)] at this
      exact this
    -- it suffices to make both gates constant
    have fin : ∀ (K : List (Pt n × Bool)), (∀ p : Pt n, p ∈ Sol K → C.val p j1 = γ1 ∧ C.val p j2 = γ2) →
        ∀ p p' : Pt n, p ∈ Sol K → p' ∈ Sol K → ∀ i ∈ insert x (C.Nb x), p i ≠ p' i →
          ∀ j, j < C.ogates.length → C.rdI j i → C.val p j = C.val p' j := by
      intro K hK p p' hp hp' i hi _ j hj hr
      have hjj : j = j1 ∨ j = j2 := by
        rcases (hN i).mp hi with e | e | e
        · rw [e] at hr; exact hRx j hj hr
        · rw [e] at hr; exact hRy j hj hr
        · rw [e] at hr; exact hRy j hj hr
      rcases hjj with e | e
      · rw [e, (hK p hp).1, (hK p' hp').1]
      · rw [e, (hK p hp).2, (hK p' hp').2]
    by_cases hβ : β1 = β2
    · subst hβ
      refine ⟨[(single y1, β1)], fun i => decide (i = y1) && β1, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [hN]
        have : i = y1 := by
          by_contra hne
          simp [hne] at hi
        exact Or.inr (Or.inl this)
      · intro c hc i hi
        rw [List.mem_singleton] at hc
        rw [hc] at hi
        rw [hN]
        exact Or.inr (Or.inl (hsingle _ _ hi))
      · intro c hc
        rw [List.mem_singleton] at hc
        rw [hc, dot_single']
        simp
      · simpa using hcard
      · apply fin
        intro p hp
        have h := hp (single y1, β1) (List.mem_singleton.mpr rfl)
        rw [dot_single'] at h
        dsimp only at h
        rw [hv1 p, hv2 p, h]
        exact ⟨bk1 _ _ _ _, bk1 _ _ _ _⟩
    · by_cases hα : α1 = α2
      · subst hα
        refine ⟨[(single x, α1)], fun i => decide (i = x) && α1, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [hN]
          have : i = x := by
            by_contra hne
            simp [hne] at hi
          exact Or.inl this
        · intro c hc i hi
          rw [List.mem_singleton] at hc
          rw [hc] at hi
          rw [hN]
          exact Or.inl (hsingle _ _ hi)
        · intro c hc
          rw [List.mem_singleton] at hc
          rw [hc, dot_single']
          simp
        · simpa using hcard
        · apply fin
          intro p hp
          have h := hp (single x, α1) (List.mem_singleton.mpr rfl)
          rw [dot_single'] at h
          dsimp only at h
          rw [hv1 p, hv2 p, h]
          exact ⟨bk2 _ _ _ _, bk2 _ _ _ _⟩
      · have e2 : α2 = !α1 := bne hα
        have e3 : β2 = !β1 := bne hβ
        refine ⟨[(mxor (single x) (single y1), !(xor α1 β1))], fun i => decide (i = y1) && !(xor α1 β1),
          ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [hN]
          have : i = y1 := by
            by_contra hne
            simp [hne] at hi
          exact Or.inr (Or.inl this)
        · intro c hc i hi
          rw [List.mem_singleton] at hc
          rw [hc] at hi
          rw [hN]
          have : single x i = true ∨ single y1 i = true := by
            revert hi
            simp only [mxor]
            cases single x i <;> cases single y1 i <;> simp
          rcases this with h | h
          · exact Or.inl (hsingle _ _ h)
          · exact Or.inr (Or.inl (hsingle _ _ h))
        · intro c hc
          rw [List.mem_singleton] at hc
          rw [hc, dot_mxor, dot_single', dot_single']
          have : decide (x = y1) = false := by simpa using fun e : x = y1 => hy1 e.symm
          simp [this]
        · simpa using hcard
        · apply fin
          intro p hp
          have h := hp (mxor (single x) (single y1), !(xor α1 β1)) (List.mem_singleton.mpr rfl)
          rw [dot_mxor, dot_single', dot_single'] at h
          dsimp only at h
          rw [hv1 p, hv2 p, e2, e3]
          exact ⟨bk3 _ _ _ _ _ h, bk4 _ _ _ _ _ h⟩
  · -- two different neighbours: fix both
    have hy12 : decide (y1 = y2) = false := by simpa using hy
    have hy21 : decide (y2 = y1) = false := by simpa using fun e : y2 = y1 => hy e.symm
    refine ⟨[(single y1, β1), (single y2, β2)],
      fun i => (decide (i = y1) && β1) || (decide (i = y2) && β2), ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hN]
      by_cases h1 : i = y1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : i = y2
        · exact Or.inr (Or.inr h2)
        · simp [h1, h2] at hi
    · intro c hc i hi
      rw [hN]
      rcases List.mem_cons.mp hc with e | e
      · rw [e] at hi; exact Or.inr (Or.inl (hsingle _ _ hi))
      · rw [List.mem_singleton.mp e] at hi; exact Or.inr (Or.inr (hsingle _ _ hi))
    · intro c hc
      rcases List.mem_cons.mp hc with e | e
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_19
      · rw [e, dot_single']; simp [hy12]
      · rw [List.mem_singleton.mp e, dot_single']; simp [hy21]
    · have hsub : ({x, y1, y2} : Finset (Fin n)) ⊆ insert x (C.Nb x) := by
        intro z hz
        rw [hN]
        simpa using hz
      have := Finset.card_le_card hsub
      have hnm : x ∉ ({y1, y2} : Finset (Fin n)) := by
        rw [Finset.mem_insert, Finset.mem_singleton]
        rintro (e | e)
        · exact hy1 e.symm
        · exact hy2 e.symm
      rw [Finset.card_insert_of_notMem hnm, Finset.card_pair hy] at this
      simpa using this
    · intro p p' hp hp' i hi hne j hj hr
      have h1 := hp (single y1, β1) (by simp)
      have h2 := hp (single y2, β2) (by simp)
      have h1' := hp' (single y1, β1) (by simp)
      have h2' := hp' (single y2, β2) (by simp)
      rw [dot_single'] at h1 h2 h1' h2'
      dsimp only at h1 h2 h1' h2'
      have hix : i = x := by
        rcases (hN i).mp hi with e | e | e
        · exact e
        · exfalso; apply hne; rw [e, h1, h1']
        · exfalso; apply hne; rw [e, h2, h2']
      rw [hix] at hr
      rcases hRx j hj hr with e | e
      · rw [e, hv1 p, hv1 p', h1, h1', bk1, bk1]
      · rw [e, hv2 p, hv2 p', h2, h2', bk1, bk1]

end SP101

/-!
# Lemma 3, part D: the bound
-/

namespace SP101

open SP91
open scoped Classical

variable {n : ℕ}

private theorem wm__gh_jkivilin_e4363736_19 : True := trivial

theorem mem_Sol_append {A B : List (Pt n × Bool)} {x : Pt n} : x ∈ Sol (A ++ B) ↔ x ∈ Sol A ∧ x ∈ Sol B := by
  unfold Sol
  simp only [Set.mem_ofPred_eq, List.mem_append]
  constructor
  · intro h; exact ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩
  · rintro ⟨h1, h2⟩ q (hq | hq)
    · exact h1 q hq
    · exact h2 q hq

/-- **Lemma 3 (FGHK), for ordinary circuits.** A well-formed circuit without xor part that
computes an affine disperser for dimension `d` on `n` inputs has fewer than `n/2 + 5d/2`
troubled gates. -/
theorem lemma3 {d : ℕ} {f : Pt n → Bool} (hf : Disp n d f) (C : Semi n) (hW : C.WF) (hnx : C.nx = 0)
    (hC : ∀ x, C.eval x = f x) : 2 * C.t < n + 5 * d := by
  by_contra hcon
  have hT2 := T2_card C
  have h5 : 5 * d ≤ C.T2.card := by omega
  have hT2n : C.T2.card ≤ n := by
    calc C.T2.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  -- the output is not an input
  have hout : ∀ i, C.out ≠ .inp i := by
    intro i ho
    have hn : 1 ≤ n := by
      have := i.isLt; omega
    have hfi : ∀ p : Pt n, f p = xor (p i) C.neg := by
      intro p
      rw [← hC p]
      unfold Semi.eval
      rw [ho]
      rfl
    have hp0 : (fun _ => false : Pt n) ∈ Sol [(single i, false)] := by
      intro c hc
      rw [List.mem_singleton] at hc
      rw [hc, dot_single']
    obtain ⟨y, hy, hne⟩ := hf [(single i, false)] (by simp only [List.length_singleton]; omega) _ hp0
    apply hne
    have hyi := hy (single i, false) (List.mem_singleton.mpr rfl)
    rw [dot_single'] at hyi
    dsimp only at hyi
    rw [hfi, hfi, hyi]
  obtain ⟨X, hXT, hXc, hfar⟩ := far_select C d C.T2 h5
  have hcell : ∀ x ∈ X, ∃ (K : List (Pt n × Bool)) (q : Pt n),
      (∀ i, q i = true → i ∈ insert x (C.Nb x)) ∧
      (∀ c ∈ K, ∀ i, c.1 i = true → i ∈ insert x (C.Nb x)) ∧
      q ∈ Sol K ∧ K.length + 1 ≤ (insert x (C.Nb x)).card ∧
      ∀ p p' : Pt n, p ∈ Sol K → p' ∈ Sol K → ∀ i ∈ insert x (C.Nb x), p i ≠ p' i →
        ∀ j, j < C.ogates.length → C.rdI j i → C.val p j = C.val p' j :=
    fun x hx => cell hW x (Finset.mem_filter.mp (hXT hx)).2
  choose! KK QQ hq hKs hqS hlen hsem using hcell
  -- the cells are disjoint
  have hdis : ∀ x ∈ X, ∀ x' ∈ X, ∀ i, i ∈ insert x (C.Nb x) → i ∈ insert x' (C.Nb x') → x = x' := by
    intro x hx x' hx' i hi hi'
    by_contra hne
    have h1 : x' ∉ C.Rem x := hfar x hx x' hx' hne
    have h2 : x ∉ C.Rem x' := hfar x' hx' x hx (fun e => hne e.symm)
    rcases Finset.mem_insert.mp hi with e | e
    · rcases Finset.mem_insert.mp hi' with e' | e'
      · exact hne (e.symm.trans e')
      · rw [e] at e'
        exact h2 (mem_Rem.mpr (Or.inr (Or.inl e')))
    · rcases Finset.mem_insert.mp hi' with e' | e'
      · rw [e'] at e
        exact h1 (mem_Rem.mpr (Or.inr (Or.inl e)))
      · exact h1 (mem_Rem.mpr (Or.inr (Or.inr ⟨i, e, fun e0 => hne e0.symm, Nb_symm e'⟩)))
  obtain ⟨NN, hNN⟩ : ∃ NN : Finset (Fin n), NN = X.biUnion (fun x => insert x (C.Nb x)) := ⟨_, rfl⟩
  have hmemNN : ∀ i, i ∈ NN ↔ ∃ x ∈ X, i ∈ insert x (C.Nb x) := by
    intro i; rw [hNN, Finset.mem_biUnion]
  obtain ⟨P0, hP0⟩ : ∃ P0 : Pt n, P0 = fun i => decide (∃ x ∈ X, QQ x i = true) := ⟨_, rfl⟩
  have hPa : ∀ x ∈ X, ∀ i ∈ insert x (C.Nb x), P0 i = QQ x i := by
    intro x hx i hi
    rw [hP0]
    by_cases h : QQ x i = true
    · rw [h]; exact decide_eq_true ⟨x, hx, h⟩
    · have hfalse : QQ x i = false := by simpa using h
      rw [hfalse]
      apply decide_eq_false
      rintro ⟨x', hx', h'⟩
      have := hdis x hx x' hx' i hi (hq x' hx' i h')
      rw [← this] at h'
      exact h h'
  have hPb : ∀ i, i ∉ NN → P0 i = false := by
    intro i hi
    rw [hP0]
    apply decide_eq_false
    rintro ⟨x, hx, h⟩
    exact hi ((hmemNN i).mpr ⟨x, hx, hq x hx i h⟩)
  obtain ⟨K, hK⟩ : ∃ K : List (Pt n × Bool),
      K = X.toList.flatMap KK ++ (Finset.univ \ NN).toList.map (fun i => (single i, false)) := ⟨_, rfl⟩
  have hSolK : ∀ p : Pt n, p ∈ Sol K ↔ (∀ x ∈ X, p ∈ Sol (KK x)) ∧ ∀ i, i ∉ NN → p i = false := by
    intro p
    rw [hK, mem_Sol_append]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx c hc => h1 c (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr hx, hc⟩), fun i hi => ?_⟩
      have := h2 (single i, false) (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩), rfl⟩)
      rwa [dot_single'] at this
    · rintro ⟨h1, h2⟩
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc
        exact h1 x (Finset.mem_toList.mp hx) c hcx
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
        rw [dot_single']
        exact h2 i (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2
  have hP0K : P0 ∈ Sol K := by
    rw [hSolK]
    refine ⟨fun x hx c hc => ?_, hPb⟩
    rw [dot_congr c.1 P0 (QQ x) (fun i hi => hPa x hx i (hKs x hx c hc i hi))]
    exact hqS x hx c hc
  -- the number of constraints
  have hKlen : K.length + d ≤ n := by
    have h1 : (X.toList.flatMap KK).length = ∑ x ∈ X, (KK x).length := by
      rw [List.length_flatMap, ← Finset.sum_map_toList]
    have h2 : NN.card = ∑ x ∈ X, (insert x (C.Nb x)).card := by
      rw [hNN]
      apply Finset.card_biUnion
      intro x hx x' hx' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi hi'
      exact hne (hdis x hx x' hx' i hi hi')
    have h3 : ∑ x ∈ X, ((KK x).length + 1) ≤ ∑ x ∈ X, (insert x (C.Nb x)).card :=
      Finset.sum_le_sum (fun x hx => hlen x hx)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hXc] at h3
    have h4 : (Finset.univ \ NN).card + NN.card = n := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) NN
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
      exact this
    rw [hK, List.length_append, List.length_map, Finset.length_toList, h1]
    omega
  obtain ⟨y, hy, hne⟩ := hf K hKlen P0 hP0K
  apply hne
  rw [← hC y, ← hC P0]
  symm
  obtain ⟨hy1, hy2⟩ := (hSolK y).mp hy
  obtain ⟨hp1, hp2⟩ := (hSolK P0).mp hP0K
  apply eval_congr C hW hnx P0 y
  · intro j hj i hr hdiff
    by_cases hi : i ∈ NN
    · obtain ⟨x, hx, hix⟩ := (hmemNN i).mp hi
      exact hsem x hx P0 y (hp1 x hx) (hy1 x hx) i hix hdiff j hj hr
    · exfalso
      apply hdiff
      rw [hp2 i hi, hy2 i hi]
  · intro i ho
    exact absurd ho (hout i)

end SP101


/-!
# The conditional bound for ordinary circuits and for plain B₂ circuits
-/

namespace SP101

open SP91
open scoped Classical

variable {n : ℕ}

theorem fullSrc_pts (x : Pt n) : x ∈ (fullSrc n).pts := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · exact absurd hj (Finset.notMem_empty j)
  · exact absurd hj (Finset.notMem_empty j)

/-- **Corollary 3 for ordinary circuits, with Lemma 3 discharged:** only the step lemma is
assumed. -/
theorem corollary3_ordinary {d : ℕ} {f : Pt n → Bool} (hf : Disp n d f) (hstep : Step n (2 * d) f)
    (C : Semi n) (hnx : C.nx = 0) (hC : Computes C (fullSrc n) f) :
    259 * n < 86 * C.g + 1565 * d + 1560 :=
  corollary3 hstep C hC (lemma3 hf C hC.wf hnx (fun x => hC.val x (fullSrc_pts x)))

/-- A plain circuit is well-formed on `n` inputs if every gate reads earlier wires and the
output is a wire. -/
structure BWF (n : ℕ) (B : BCircuit) : Prop where
  gate : ∀ j (h : j < B.gates.length), B.gates[j].a < n + j ∧ B.gates[j].b < n + j
  out : B.out < n + B.gates.length

/-- The node of a wire. -/
def nodeOf (n w : ℕ) : Node n := if h : w < n then .inp ⟨w, h⟩ else .og (w - n)

/-- A plain circuit as a semicircuit without xor part. -/
def toSemi (n : ℕ) (B : BCircuit) : Semi n where
  nx := 0
  xgate := fun _ => ⟨.og 0, .og 0, false, false, false⟩
  ogates := B.gates.map (fun g => ⟨g.op, nodeOf n g.a, nodeOf n g.b⟩)
  out := nodeOf n B.out
  neg := false

theorem nodeOf_ok (C : Semi n) (j w : ℕ) (h : w < n + j) : Node.okO C j (nodeOf n w) := by
  unfold nodeOf
  by_cases hw : w < n
  · rw [difp hw]; trivial
  · rw [difn hw]
    show w - n < j
    omega

theorem toSemi_len (B : BCircuit) : (toSemi n B).ogates.length = B.gates.length := by
  simp [toSemi]

theorem toSemi_gate (B : BCircuit) (j : ℕ) (hj : j < B.gates.length) :
    (toSemi n B).ogate j = ⟨B.gates[j].op, nodeOf n B.gates[j].a, nodeOf n B.gates[j].b⟩ := by
  rw [ogate_eq _ j (by rw [toSemi_len]; exact hj)]
  simp [toSemi]

-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/FGHKConditional.lean · wm__gh_jkivilin_e4363736_20
private theorem wm__gh_jkivilin_e4363736_20 : True := trivial

theorem toSemi_WF (B : BCircuit) (hB : BWF n B) : (toSemi n B).WF := by
  refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun j hj => ?_, ?_⟩
  · have hj' : j < B.gates.length := by rw [toSemi_len] at hj; exact hj
    have h := toSemi_gate (n := n) B j hj'
    rw [ogate_eq _ j hj] at h
    rw [h]
    exact ⟨nodeOf_ok _ j _ (hB.gate j hj').1, nodeOf_ok _ j _ (hB.gate j hj').2⟩
  · rw [toSemi_len]
    exact nodeOf_ok _ _ _ hB.out

theorem toSemi_Fair (B : BCircuit) : (toSemi n B).Fair := by
  intro x
  refine ⟨fun _ => false, fun k hk => absurd hk (Nat.not_lt_zero k), fun v' _ k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- The value of a wire of the plain circuit is the value of its node. -/
theorem toSemi_nval (B : BCircuit) (hB : BWF n B) (x : Pt n) :
    ∀ j, j < B.gates.length → (toSemi n B).val x j = (B.wires (List.ofFn x)).getD (n + j) false := by
  have hlen : (List.ofFn x).length = n := by simp
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hnode : ∀ w, w < n + j → (toSemi n B).nval x (nodeOf n w) = (B.wires (List.ofFn x)).getD w false := by
      intro w hw
      unfold nodeOf
      by_cases h : w < n
      · rw [difp h, bwires_in B _ w (by rw [hlen]; exact h), ofFn_getD x w h]
        rfl
      · rw [difn h]
        have := ih (w - n) (by omega) (by omega)
        have e : n + (w - n) = w := by omega
        rw [e] at this
        exact this
    have hw := bwires_gate B (List.ofFn x) j hj
    rw [hlen] at hw
    rw [hw, ifp (hB.gate j hj).1, ifp (hB.gate j hj).2,
      val_eq _ (toSemi_WF B hB) x j (by rw [toSemi_len]; exact hj), toSemi_gate B j hj]
    dsimp only
    rw [hnode _ (hB.gate j hj).1, hnode _ (hB.gate j hj).2]

theorem toSemi_eval (B : BCircuit) (hB : BWF n B) (x : Pt n) :
    (toSemi n B).eval x = B.eval (List.ofFn x) := by
  have hlen : (List.ofFn x).length = n := by simp
  unfold Semi.eval BCircuit.eval
  show xor ((toSemi n B).nval x (nodeOf n B.out)) false = _
  rw [Bool.xor_false]
  unfold nodeOf
  by_cases h : B.out < n
  · rw [difp h, bwires_in B _ _ (by rw [hlen]; exact h), ofFn_getD x _ h]
    rfl
  · rw [difn h]
    have := toSemi_nval B hB x (B.out - n) (by have := hB.out; omega)
    have e : n + (B.out - n) = B.out := by omega
    rw [e] at this
    exact this

theorem toSemi_computes (B : BCircuit) (hB : BWF n B) (f : Pt n → Bool)
    (hf : ∀ x : Pt n, B.eval (List.ofFn x) = f x) : Computes (toSemi n B) (fullSrc n) f :=
  ⟨toSemi_Fair B, toSemi_WF B hB, fun i _ => Finset.mem_univ i,
    fun x _ => (toSemi_eval B hB x).trans (hf x)⟩

/-- **FGHK's bound for plain B₂ circuits, conditional on the step lemma only.** A well-formed
circuit over all binary gate functions that computes an affine disperser for dimension `d` has
more than `(259·n − 1565·d − 1560)/86` gates, i.e. `(3 + 1/86)·n − 18.2·d − 18.1`. -/
theorem fghk_B2_conditional {d : ℕ} {f : Pt n → Bool} (hf : Disp n d f) (hstep : Step n (2 * d) f)
    (B : BCircuit) (hB : BWF n B) (hBf : ∀ x : Pt n, B.eval (List.ofFn x) = f x) :
    259 * n < 86 * B.size + 1565 * d + 1560 := by
  have h := corollary3_ordinary hf hstep (toSemi n B) rfl (toSemi_computes B hB f hBf)
  have hg : (toSemi n B).g = B.size := by
    unfold Semi.g BCircuit.size
    rw [toSemi_len]
    show 0 + B.gates.length = B.gates.length
    omega
  rw [hg] at h
  exact h

end SP101

namespace SP92

/-- **The concrete family, conditional on the step lemma only.** -/
theorem FamC_fghk_B2 (n : ℕ) (hn : 1 ≤ n)
    (hstep : SP101.Step n (2 * dOf n hn) (fun x => FamC n hn (SP91.toZ x)))
    (B : SP91.BCircuit) (hB : SP101.BWF n B)
    (hBf : ∀ x : Fin n → Bool, B.eval (List.ofFn x) = FamC n hn (fun i => if x i then 1 else 0)) :
    259 * n < 86 * B.size + 1565 * dOf n hn + 1560 :=
  SP101.fghk_B2_conditional (SP91.disp_of_affine (FamC_disperser n hn)) hstep B hB hBf

end SP92

#print axioms SP101.lemma3
#print axioms SP101.fghk_B2_conditional
#print axioms SP92.FamC_fghk_B2

-- End of affine-disperser-3n/FGHKConditional.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_e4363736
