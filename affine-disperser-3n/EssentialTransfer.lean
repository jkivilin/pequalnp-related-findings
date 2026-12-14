import Mathlib
import PEqualNP.Defs.CircuitLowerBounds

/-
  affine-disperser-3n/EssentialTransfer.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_abed91af.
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
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/EssentialTransfer.lean · wm__gh_jkivilin_abed91af_1

private theorem wm__gh_jkivilin_abed91af_1 : True := trivial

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

/-- The sources read by live gates. -/
def U {n : ℕ} (C : Ckt n) : Finset (Src n) :=
  C.G.image (fun k => (C.gate k).a) ∪ C.G.image (fun k => (C.gate k).b)

theorem mem_U {n : ℕ} {C : Ckt n} {s : Src n} : s ∈ U C ↔ ∃ k ∈ C.G, (C.gate k).reads s := by
  unfold U Gate.reads
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · exact ⟨k, hk, Or.inl h⟩
    · exact ⟨k, hk, Or.inr h⟩
  · rintro ⟨k, hk, h | h⟩
    · exact Or.inl ⟨k, hk, h⟩
    · exact Or.inr ⟨k, hk, h⟩

/-- The ports read by live gates. -/
def ports {n : ℕ} (C : Ckt n) : Finset (Src n) := (U C).filter (fun s => s.isP = true)

theorem mem_ports {n : ℕ} {C : Ckt n} {s : Src n} :
    s ∈ ports C ↔ s.isP = true ∧ ∃ k ∈ C.G, (C.gate k).reads s := by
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
  obtain ⟨hp, k, hk, hr⟩ := h
  have hr' : ((C.gate k).sub u t b).reads s := hr
  rcases Gate.reads_sub hr' with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Or.inl ⟨mem_ports.mpr ⟨hp, k, hk, h1⟩, h2⟩
  · exact Or.inr h1

theorem mem_ports_kill {C : Ckt n} {g : ℕ} {s : Src n} (h : s ∈ ports (C.kill g)) :
    s.isP = true ∧ ∃ k ∈ C.G, k ≠ g ∧ (C.gate k).reads s := by
  rw [mem_ports] at h
  obtain ⟨hp, k, hk, hr⟩ := h
  exact ⟨hp, k, Finset.mem_of_mem_erase hk, Finset.ne_of_mem_erase hk, hr⟩

theorem mem_ports_byp {C : Ckt n} {g : ℕ} {t s : Src n} {b : Bool}
    (h : s ∈ ports (C.byp g t b)) :
    (s.isP = true ∧ ∃ k ∈ C.G, k ≠ g ∧ (C.gate k).reads s) ∨ s = t := by
  obtain ⟨hp, k, hk, hkg, hr⟩ := mem_ports_kill h
  have hr' : ((C.gate k).sub (.g g) t b).reads s := hr
  rcases Gate.reads_sub hr' with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl ⟨hp, k, hk, hkg, h1⟩
  · exact Or.inr h1

/-- A reduction that is valid at every point: same function, measure not larger, fewer gates. -/
def Red2 (C C' : Ckt n) : Prop :=
  WF C' ∧ (∀ x, C'.outv x = C.outv x) ∧ C'.mu ≤ C.mu ∧ C'.sz < C.sz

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
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/EssentialTransfer.lean · wm__gh_jkivilin_abed91af_2
  have hp : (C.byp g t b).np ≤ C.np + 1 := by
    apply np_le_succ t
    intro s hs
    rcases mem_ports_byp hs with ⟨hp, k, hk, _, hr⟩ | h
    · exact Or.inl (mem_ports.mpr ⟨hp, k, hk, hr⟩)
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
      rcases mem_ports_byp (hports s hs) with ⟨hp', k, hk, _, hr⟩ | h
      · exact mem_ports.mpr ⟨hp', k, hk, hr⟩
      · have hsp : s.isP = true := (mem_ports.mp (hports s hs)).1
        rw [h] at hsp
        rw [h]
        exact mem_ports.mpr ⟨hsp, z, hsub hz, hp hsp⟩

end SP91

namespace SP91

variable {n : ℕ}

/-- On the hyperplane `dot m = e`: the circuit is constant, or there is a circuit that agrees
with it there, with measure smaller by `k` and fewer gates. -/
def StepOn (C : Ckt n) (m : Pt n) (e : Bool) (k : ℕ) : Prop :=
  (∃ c, ∀ x, dot m x = e → C.outv x = c) ∨
  ∃ C' : Ckt n, WF C' ∧ (∀ x, dot m x = e → C'.outv x = C.outv x) ∧
    C'.mu + k ≤ C.mu ∧ C'.sz < C.sz

private theorem wm__gh_jkivilin_abed91af_2 : True := trivial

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
    obtain ⟨hp, k', hk', _, hr'⟩ := mem_ports_kill hs
    exact mem_ports.mpr ⟨hp, k', hk', hr'⟩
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
    s.isP = true ∧ ∃ k ∈ C.G, k ≠ g ∧ (C.gate k).reads s := by
  rcases mem_ports_byp hs with h | h
  · exact h
  · have := (mem_ports.mp hs).1
    rw [h] at this
    exact absurd this (by simp [Src.isP])

theorem ports_byp_c' {C : Ckt n} {g : ℕ} {c b : Bool} {s : Src n}
    (hs : s ∈ ports (C.byp g (.c c) b)) : s ∈ ports C := by
  obtain ⟨hp, k, hk, _, hr⟩ := ports_byp_c hs
  exact mem_ports.mpr ⟨hp, k, hk, hr⟩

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
  have hσ : (.p mσ : Src n) ∈ ports C := mem_ports.mpr ⟨rfl, P, hP, hr⟩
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
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/EssentialTransfer.lean · wm__gh_jkivilin_abed91af_3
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
    (honly : ∀ k ∈ C.G, (C.gate k).reads (.p mτ) → k = P) :
    StepOn C mσ e 4 := by
  obtain ⟨hW1, ho1, hp1⟩ := sub1 hW mσ e
  have hTO : TOk (C.sub (.p mσ) (.c e) false) (.g P) (.c c0) := TOk_c _ _ _
  have hW2 : WF ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false) := byp_WF hW1 false hTO
  have ho2 : ∀ x, ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).outv x =
      (C.sub (.p mσ) (.c e) false).outv x :=
    fun x => byp_outv hW1 false hTO x (by rw [hc1 x]; simp [sv])
  have hG2 : ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false).G = C.G.erase P := rfl
  have hσ : (.p mσ : Src n) ∈ ports C := mem_ports.mpr ⟨rfl, P, hP, hr⟩
  have hτ : (.p mτ : Src n) ∈ ports C := mem_ports.mpr ⟨rfl, P, hP, hrτ⟩
  have hp2 : ∀ s ∈ ports ((C.sub (.p mσ) (.c e) false).byp P (.c c0) false),
      s ∈ ports C ∧ s ≠ .p mσ ∧ s ≠ .p mτ := by
    intro s hs
    obtain ⟨hp, k, hk, hkP, hrk⟩ := ports_byp_c hs
    have hrk' : ((C.gate k).sub (.p mσ) (.c e) false).reads s := hrk
    rcases Gate.reads_sub hrk' with ⟨h1, h2⟩ | ⟨h1, _⟩
    · refine ⟨mem_ports.mpr ⟨hp, k, hk, h1⟩, h2, ?_⟩
      intro h
      rw [h] at h1
      exact hkP (honly k hk h1)
    · rw [h1] at hp
      exact absurd hp (by simp [Src.isP])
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
            · refine ⟨ma, a0, ctrl3 hW hN4 hP ma hra a0 c0 hca mb hrb hab ?_, ctrl0 hW hP ma hra _⟩
              intro k hk hrk
              by_contra hkP
              exact h2 ⟨k, hk, hkP, hrk⟩

end SP91

namespace SP91

variable {n : ℕ}

/-- The solution set of a list of linear constraints `dot m x = c`. -/
def Sol (K : List (Pt n × Bool)) : Set (Pt n) := {x | ∀ q ∈ K, dot q.1 x = q.2}

private theorem wm__gh_jkivilin_abed91af_3 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/EssentialTransfer.lean · wm__gh_jkivilin_abed91af_4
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

private theorem wm__gh_jkivilin_abed91af_4 : True := trivial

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
    obtain ⟨hp, k, _, hr⟩ := mem_ports.mp hs
    rcases gateOf_src k _ _ hr with h | ⟨i, h⟩
    · rw [h] at hp; simp [Src.isP] at hp
    · rw [h] at hp
      obtain ⟨t, ht⟩ := srcOf_p hp
      rw [h, ht]
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  calc (ports (conv n C)).card ≤ (Finset.univ.image (fun t : Fin n => (Src.p (single t) : Src n))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

theorem dot_single' (i : Fin n) (x : Pt n) : dot (single i) x = x i := dot_single i x

/-- The value of a converted source, given the values of the earlier gates. -/
theorem slot (x : Pt n) (v wf : ℕ → Bool) (j i : ℕ)
    (hin : ∀ i (h : i < n), wf i = x ⟨i, h⟩) (hv : ∀ k, k < j → v k = wf (n + k)) :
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
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/EssentialTransfer.lean · wm__gh_jkivilin_abed91af_5
    subst hl
    dsimp only
    rw [slot x v wf j i hin hv, slot x v wf j i' hin hv]; rfl

private theorem wm__gh_jkivilin_abed91af_5 : True := trivial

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

/-! ## Restrictions -/

/-- The subcube of a partial assignment. -/
def Restr (ρ : Fin n → Option Bool) : Set (Pt n) := {x | ∀ i b, ρ i = some b → x i = b}

/-- Input `i` is essential for `g` on the subcube of `ρ`. -/
def Ess (g : Pt n → Bool) (ρ : Fin n → Option Bool) (i : Fin n) : Prop :=
  ∃ x ∈ Restr ρ, g (Function.update x i (!x i)) ≠ g x

/-- `g` is not constant on the subcube of `ρ`. -/
def NonConst (g : Pt n → Bool) (ρ : Fin n → Option Bool) : Prop :=
  ∃ x ∈ Restr ρ, ∃ y ∈ Restr ρ, g x ≠ g y

/-- A plain B₂ circuit under `ρ`: every port that is read, and the output if it is a port, is
a single input variable that `ρ` leaves free. -/
def PlainOn (C : Ckt n) (ρ : Fin n → Option Bool) : Prop :=
  (∀ k ∈ C.G, ∀ s, (C.gate k).reads s → s.isP = true → ∃ j, s = .p (single j) ∧ ρ j = none) ∧
  (C.out.isP = true → ∃ j, C.out = .p (single j) ∧ ρ j = none)

/-- `C` is a well-formed plain circuit that computes `g` on the subcube of `ρ`. -/
def Comp (C : Ckt n) (g : Pt n → Bool) (ρ : Fin n → Option Bool) : Prop :=
  WF C ∧ PlainOn C ρ ∧ ∀ x ∈ Restr ρ, C.outv x = g x

theorem mem_Restr_update {ρ : Fin n → Option Bool} {i : Fin n} (hi : ρ i = none) (b : Bool)
    (x : Pt n) : x ∈ Restr (Function.update ρ i (some b)) ↔ x ∈ Restr ρ ∧ x i = b := by
  constructor
  · intro h
    refine ⟨fun j c hj => h j c ?_, h i b (by simp)⟩
    by_cases hji : j = i
    · subst hji; rw [hi] at hj; cases hj
    · rw [Function.update_of_ne hji]; exact hj
  · rintro ⟨h1, h2⟩ j c hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self] at hj
      cases hj; exact h2
    · rw [Function.update_of_ne hji] at hj
      exact h1 j c hj

theorem flip_mem_Restr {ρ : Fin n → Option Bool} {i : Fin n} (hi : ρ i = none) {x : Pt n}
    (hx : x ∈ Restr ρ) (c : Bool) : Function.update x i c ∈ Restr ρ := by
  intro j b hj
  by_cases hji : j = i
  · subst hji; rw [hi] at hj; cases hj
  · rw [Function.update_of_ne hji]; exact hx j b hj

/-- A plain circuit in which no live gate reads `x_i` and whose output is not `x_i` does not
depend on `x_i`. -/
theorem indep {C : Ckt n} {ρ : Fin n → Option Bool} (hW : WF C) (hP : PlainOn C ρ) (i : Fin n)
    (hno : ∀ k ∈ C.G, ¬ (C.gate k).reads (.p (single i))) (hout : C.out ≠ .p (single i))
    (x : Pt n) (c : Bool) : C.outv (Function.update x i c) = C.outv x := by
  have hdot : ∀ j : Fin n, j ≠ i → dot (single j) (Function.update x i c) = dot (single j) x := by
    intro j hj
    rw [dot_single', dot_single', Function.update_of_ne hj]
  have hval : ∀ k, k ∈ C.G → val C (Function.update x i c) k = val C x k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have slot : ∀ s : Src n, (C.gate k).reads s →
          rd (Function.update x i c) (val C (Function.update x i c)) k s = rd x (val C x) k s := by
        intro s hs
        cases s with
        | c b' => rfl
        | p m =>
          obtain ⟨j, hj, _⟩ := hP.1 k hk _ hs rfl
          cases hj
          have hji : j ≠ i := fun e => hno k hk (e ▸ hs)
          exact hdot j hji
        | g j =>
          have hj := hW.lt k hk j hs
          simp only [rd, ifp hj.1]
          exact ih j hj.1 hj.2
      rw [val_eq, val_eq C x, slot _ (Or.inl rfl), slot _ (Or.inr rfl)]
  unfold Ckt.outv
  congr 1
  cases ho : C.out with
  | c b' => rfl
  | p m =>
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/EssentialTransfer.lean · wm__gh_jkivilin_abed91af_6
    obtain ⟨j, hj, _⟩ := hP.2 (by rw [ho]; rfl)
    rw [ho] at hj hout
    cases hj
    have hji : j ≠ i := fun e => hout (by rw [e])
    exact hdot j hji
  | g j => exact hval j (hW.out j ho)

/-- **Fixing an essential input saves a gate.** If a plain circuit computes `g` on the subcube
of `ρ`, input `i` is free and essential there, and `g` is not constant after fixing `x_i := b`,
then some plain circuit with at least one gate fewer computes `g` on the smaller subcube. -/
theorem essential_fix {C : Ckt n} {g : Pt n → Bool} {ρ : Fin n → Option Bool} (hC : Comp C g ρ)
    {i : Fin n} (hi : ρ i = none) (hess : Ess g ρ i) (b : Bool)
    (hnc : NonConst g (Function.update ρ i (some b))) :
    ∃ C' : Ckt n, Comp C' g (Function.update ρ i (some b)) ∧ C'.sz + 1 ≤ C.sz := by
  obtain ⟨hW, hP, hg⟩ := hC
  -- the output is not `x_i`
  have hout : C.out ≠ .p (single i) := by
    intro ho
    obtain ⟨x, hx, y, hy, hne⟩ := hnc
    rw [mem_Restr_update hi] at hx hy
    apply hne
    rw [← hg x hx.1, ← hg y hy.1]
    unfold Ckt.outv
    rw [ho]
    show xor (dot (single i) x) C.neg = xor (dot (single i) y) C.neg
    rw [dot_single', dot_single', hx.2, hy.2]
  -- some live gate reads `x_i`
  have hread : ∃ P ∈ C.G, (C.gate P).reads (.p (single i)) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, hne⟩ := hess
    apply hne
    rw [← hg x hx, ← hg _ (flip_mem_Restr hi hx _)]
    exact indep hW hP i hcon hout x _
  obtain ⟨P, hPG, hPr⟩ := hread
  obtain ⟨hW1, ho1, _⟩ := sub1 hW (single i) b
  have hP1 : P ∈ (C.sub (.p (single i)) (.c b) false).G := hPG
  obtain ⟨t, b', hTO, hv, hp⟩ := touched_byp hW1 hP1 ⟨b, Gate.sub_reads_t hPr⟩
  refine ⟨(C.sub (.p (single i)) (.c b) false).byp P t b', ⟨byp_WF hW1 b' hTO, ?_, ?_⟩, ?_⟩
  · -- plain under the new restriction
    have key : ∀ k ∈ C.G, ∀ s : Src n, ((C.gate k).sub (.p (single i)) (.c b) false).reads s →
        s.isP = true → ∃ j, s = .p (single j) ∧ Function.update ρ i (some b) j = none := by
      intro k hk s hs hsp
      rcases Gate.reads_sub hs with ⟨h1, h2⟩ | ⟨h1, _⟩
      · obtain ⟨j, hj, hρ⟩ := hP.1 k hk s h1 hsp
        refine ⟨j, hj, ?_⟩
        have hji : j ≠ i := fun e => h2 (by rw [hj, e])
        rw [Function.update_of_ne hji]; exact hρ
      · rw [h1] at hsp; exact absurd hsp (by simp [Src.isP])
    constructor
    · intro k hk s hs hsp
      have hk' : k ∈ C.G := Finset.mem_of_mem_erase hk
      have hs' : (((C.gate k).sub (.p (single i)) (.c b) false).sub (.g P) t b').reads s := hs
      rcases Gate.reads_sub hs' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact key k hk' s h1 hsp
      · rw [h1] at hsp ⊢
        exact key P hPG t (hp hsp) hsp
    · intro hsp
      have e1 : (C.sub (.p (single i)) (.c b) false).out = C.out := ifn hout
      have e2 : ((C.sub (.p (single i)) (.c b) false).byp P t b').out =
          if C.out = .g P then t else C.out := by
        show (if (C.sub (.p (single i)) (.c b) false).out = .g P then t
          else (C.sub (.p (single i)) (.c b) false).out) = _
        rw [e1]
      rw [e2] at hsp ⊢
      by_cases h : C.out = .g P
      · rw [ifp h] at hsp ⊢
        exact key P hPG t (hp hsp) hsp
      · rw [ifn h] at hsp ⊢
        obtain ⟨j, hj, hρ⟩ := hP.2 hsp
        refine ⟨j, hj, ?_⟩
        have hji : j ≠ i := fun e => hout (by rw [hj, e])
        rw [Function.update_of_ne hji]; exact hρ
  · intro x hx
    rw [mem_Restr_update hi] at hx
    rw [byp_outv hW1 b' hTO x (hv x), ho1 x (by rw [dot_single']; exact hx.2)]
    exact hg x hx.1
  · have := byp_sz hP1 t b'
    have e : (C.sub (.p (single i)) (.c b) false).sz = C.sz := rfl
    omega

/-! ## Chains of fixings -/

/-- A chain of fixings from `ρ` to `ρ'`: each fixed input is free and essential at its turn. -/
def Chain (g : Pt n → Bool) :
    (Fin n → Option Bool) → List (Fin n × Bool) → (Fin n → Option Bool) → Prop
  | ρ, [], ρ' => ρ' = ρ
  | ρ, q :: l, ρ' => ρ q.1 = none ∧ Ess g ρ q.1 ∧ Chain g (Function.update ρ q.1 (some q.2)) l ρ'

private theorem wm__gh_jkivilin_abed91af_6 : True := trivial

theorem chain_sub {g : Pt n → Bool} : ∀ (l : List (Fin n × Bool)) (ρ ρ' : Fin n → Option Bool),
    Chain g ρ l ρ' → Restr ρ' ⊆ Restr ρ := by
  intro l
  induction l with
  | nil => intro ρ ρ' h; rw [show ρ' = ρ from h]
  | cons q l ih =>
    intro ρ ρ' h x hx
    obtain ⟨h1, _, h3⟩ := h
    exact ((mem_Restr_update h1 q.2 x).mp (ih _ _ h3 hx)).1

/-- **Transfer.** Along a chain of `k` fixings whose final restriction is not constant, the
circuit loses at least `k` gates. -/
theorem essential_chain {g : Pt n → Bool} : ∀ (l : List (Fin n × Bool))
    (ρ ρ' : Fin n → Option Bool) (C : Ckt n), Chain g ρ l ρ' → NonConst g ρ' → Comp C g ρ →
    ∃ C' : Ckt n, Comp C' g ρ' ∧ C'.sz + l.length ≤ C.sz := by
  intro l
  induction l with
  | nil =>
    intro ρ ρ' C h _ hC
    rw [show ρ' = ρ from h]
    exact ⟨C, hC, by simp⟩
  | cons q l ih =>
    intro ρ ρ' C h hnc hC
    obtain ⟨h1, h2, h3⟩ := h
    have hnc1 : NonConst g (Function.update ρ q.1 (some q.2)) := by
      obtain ⟨x, hx, y, hy, hne⟩ := hnc
      exact ⟨x, chain_sub l _ _ h3 hx, y, chain_sub l _ _ h3 hy, hne⟩
    obtain ⟨C1, hC1, hs1⟩ := essential_fix hC h1 h2 q.2 hnc1
    obtain ⟨C', hC', hs'⟩ := ih _ ρ' C1 h3 hnc hC1
    refine ⟨C', hC', ?_⟩
    simp only [List.length_cons]; omega

/-! ## With the disperser bound -/

/-- The number of inputs that `ρ` leaves free. -/
def free (ρ : Fin n → Option Bool) : ℕ := (Finset.univ.filter fun j => ρ j = none).card

/-- `g` restricted to the subcube of `ρ` is an affine disperser for dimension `d` on the free
inputs: it is not constant on the solutions, inside the subcube, of at most `free ρ - d` linear
constraints. -/
def RelDisp (g : Pt n → Bool) (ρ : Fin n → Option Bool) (d : ℕ) : Prop :=
  ∀ K : List (Pt n × Bool), K.length + d ≤ free ρ →
    ∀ x, x ∈ Sol K → x ∈ Restr ρ → ∃ y, y ∈ Sol K ∧ y ∈ Restr ρ ∧ g y ≠ g x

theorem comp_np {C : Ckt n} {g : Pt n → Bool} {ρ : Fin n → Option Bool} (hC : Comp C g ρ) :
    C.np ≤ free ρ := by
  unfold Ckt.np free
  have hsub : ports C ⊆ (Finset.univ.filter fun j => ρ j = none).image
      (fun t : Fin n => (Src.p (single t) : Src n)) := by
    intro s hs
    obtain ⟨hp, k, hk, hr⟩ := mem_ports.mp hs
    obtain ⟨j, hj, hρ⟩ := hC.2.1.1 k hk s hr hp
    rw [hj]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The induction of `port_bound`, inside an arbitrary set `X`. -/
theorem port_bound_gen {D : ℕ} {g : Pt n → Bool} (X : Set (Pt n))
    (hf : ∀ K : List (Pt n × Bool), K.length + D ≤ n →
      ∀ x, x ∈ Sol K → x ∈ X → ∃ y, y ∈ Sol K ∧ y ∈ X ∧ g y ≠ g x) :
    ∀ (T : ℕ) (C : Ckt n) (K : List (Pt n × Bool)), C.mu + C.sz < T → WF C →
      (∃ x, x ∈ Sol K ∧ x ∈ X) → (∀ x, x ∈ Sol K → x ∈ X → C.outv x = g x) →
      4 * n ≤ C.mu + 4 * D + 4 * K.length := by
  intro T
  induction T with
  | zero => intro C K h; omega
  | succ T ih =>
    intro C K hT hW hne hC
    by_cases hK : n ≤ D + K.length
    · omega
    obtain ⟨x0, hx0, hX0⟩ := hne
    rcases step C hW with ⟨m, c, h⟩ | ⟨C', hW', ho', hmu, hsz⟩ | ⟨m, e, h4, h0⟩
    · exfalso
      have hx0' : x0 ∈ Sol ((m, dot m x0) :: K) := mem_Sol_cons.mpr ⟨rfl, hx0⟩
      obtain ⟨y, hy, hyX, hne⟩ := hf ((m, dot m x0) :: K)
        (by simp only [List.length_cons]; omega) x0 hx0' hX0
      obtain ⟨hy1, hy2⟩ := mem_Sol_cons.mp hy
      apply hne
      rw [← hC y hy2 hyX, ← hC x0 hx0 hX0, h, h]
      have : dot m y = dot m x0 := hy1
      rw [this]
    · have := ih C' K (by omega) hW' ⟨x0, hx0, hX0⟩
        (fun x hx hxX => (ho' x).trans (hC x hx hxX))
      omega
    · by_cases hx : ∃ x, x ∈ Sol K ∧ x ∈ X ∧ dot m x = e
      · obtain ⟨x1, hx1, hX1, hx1e⟩ := hx
        have hx1' : x1 ∈ Sol ((m, e) :: K) := mem_Sol_cons.mpr ⟨hx1e, hx1⟩
        rcases h4 with ⟨c, hc⟩ | ⟨C', hW', ho', hmu, hsz⟩
        · exfalso
          obtain ⟨y, hy, hyX, hne⟩ := hf ((m, e) :: K)
            (by simp only [List.length_cons]; omega) x1 hx1' hX1
          obtain ⟨hy1, hy2⟩ := mem_Sol_cons.mp hy
          apply hne
          rw [← hC y hy2 hyX, ← hC x1 hx1 hX1, hc y hy1, hc x1 hx1e]
        · have := ih C' ((m, e) :: K) (by omega) hW' ⟨x1, hx1', hX1⟩ (fun x hx hxX => by
            obtain ⟨h1, h2⟩ := mem_Sol_cons.mp hx
            exact (ho' x h1).trans (hC x h2 hxX))
          simp only [List.length_cons] at this
          omega
      · have hall : ∀ x, x ∈ Sol K → x ∈ X → dot m x = !e := by
          intro x hx' hxX
          have : dot m x ≠ e := fun h => hx ⟨x, hx', hxX, h⟩
          revert this
          cases dot m x <;> cases e <;> simp
        rcases h0 with ⟨c, hc⟩ | ⟨C', hW', ho', hmu, hsz⟩
        · exfalso
          obtain ⟨y, hy, hyX, hne⟩ := hf K (by omega) x0 hx0 hX0
          apply hne
          rw [← hC y hy hyX, ← hC x0 hx0 hX0, hc y (hall y hy hyX), hc x0 (hall x0 hx0 hX0)]
        · have := ih C' K (by omega) hW' ⟨x0, hx0, hX0⟩
            (fun x hx hxX => (ho' x (hall x hx hxX)).trans (hC x hx hxX))
          omega

theorem free_le (ρ : Fin n → Option Bool) : free ρ ≤ n := by
  unfold free
  calc (Finset.univ.filter fun j => ρ j = none).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
    _ = n := by simp

theorem Restr_nonempty (ρ : Fin n → Option Bool) : ∃ x, x ∈ Restr ρ :=
  ⟨fun i => (ρ i).getD false, fun i b h => by simp [h]⟩

/-- A plain circuit computing, on the subcube of `ρ`, a function that is a disperser for
dimension `d` there has at least `3 · free ρ - 4d` gates. -/
theorem comp_disp_bound {C : Ckt n} {g : Pt n → Bool} {ρ : Fin n → Option Bool} {d : ℕ}
    (hC : Comp C g ρ) (hd : RelDisp g ρ d) : 3 * free ρ ≤ C.sz + 4 * d := by
  have hfl := free_le ρ
  have hb := port_bound_gen (D := d + (n - free ρ)) (g := g) (Restr ρ)
    (fun K hK x hx hxX => hd K (by omega) x hx hxX)
    (C.mu + C.sz + 1) C [] (by omega) hC.1
    (by obtain ⟨x, hx⟩ := Restr_nonempty ρ; exact ⟨x, (by intro q hq; cases hq), hx⟩)
    (fun x _ hxX => hC.2.2 x hxX)
  have hnp := comp_np hC
  unfold Ckt.mu at hb
  simp only [List.length_nil] at hb
  omega

/-- **Fixings plus the disperser bound.** If `C` computes `g` on the subcube of `ρ`, a chain of
`k` fixings of essential inputs leads to `ρ'`, and `g` on the subcube of `ρ'` is an affine
disperser for dimension `d ≤ m`, where `m` inputs are still free, then `C` has at least
`k + 3m - 4d` gates. -/
theorem chain_disp_bound {C : Ckt n} {g : Pt n → Bool} {ρ ρ' : Fin n → Option Bool} {d : ℕ}
    {l : List (Fin n × Bool)} (hC : Comp C g ρ) (hch : Chain g ρ l ρ') (hd : RelDisp g ρ' d)
    (hdm : d ≤ free ρ') : l.length + 3 * free ρ' ≤ C.sz + 4 * d := by
  have hnc : NonConst g ρ' := by
    obtain ⟨x, hx⟩ := Restr_nonempty ρ'
    obtain ⟨y, _, hy, hne⟩ := hd [] (by simpa using hdm) x (by intro q hq; cases hq) hx
    exact ⟨y, hy, x, hx, hne⟩
  obtain ⟨C', hC', hs⟩ := essential_chain l ρ ρ' C hch hnc hC
  have := comp_disp_bound hC' hd
  omega

/-! ## House circuits -/

theorem conv_plain (C : HCircuit) : PlainOn (conv n C) (fun _ => none) := by
  constructor
  · intro k _ s hs hsp
    rcases gateOf_src k _ _ hs with h | ⟨i, h⟩
    · rw [h] at hsp; exact absurd hsp (by simp [Src.isP])
    · rw [h] at hsp ⊢
      obtain ⟨t, ht⟩ := srcOf_p hsp
-- github.com/jkivilin/pequalnp-related-findings · affine-disperser-3n/EssentialTransfer.lean · wm__gh_jkivilin_abed91af_7
      exact ⟨t, ht, rfl⟩
  · intro hsp
    obtain ⟨t, ht⟩ := srcOf_p (j := C.gates.length) (i := C.output) hsp
    exact ⟨t, ht, rfl⟩

private theorem wm__gh_jkivilin_abed91af_7 : True := trivial

theorem conv_comp (C : HCircuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (g : Pt n → Bool)
    (hC : ∀ x : Pt n, C.eval (List.ofFn x) = g x) : Comp (conv n C) g (fun _ => none) :=
  ⟨conv_WF C, conv_plain C, fun x _ => (conv_outv C h2 x).trans (hC x)⟩

/-- **The transfer on house circuits.** A house circuit of fan-in at most two computes `g`.
Starting from all inputs free, `k` inputs are fixed one at a time, each essential for the
current restriction, and the final restriction, with `m` free inputs, is an affine disperser
for dimension `d ≤ m`. Then the circuit has at least `k + 3m - 4d` gates. -/
theorem essential_transfer_house (n d : ℕ) (g : Pt n → Bool)
    (l : List (Fin n × Bool)) (ρ' : Fin n → Option Bool)
    (hch : Chain g (fun _ => none) l ρ') (hd : RelDisp g ρ' d) (hdm : d ≤ free ρ')
    (C : PEqualNP.CircuitLowerBounds.Circuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hC : ∀ x : Pt n, C.eval (List.ofFn x) = g x) :
    l.length + 3 * free ρ' ≤ C.size + 4 * d := by
  have h := chain_disp_bound (conv_comp C h2 g hC) hch hd hdm
  have hsz : (conv n C).sz = C.size := by
    show (Finset.range C.gates.length).card = C.gates.length
    simp
  omega

/-- One fixing on house circuits, in terms of the least number of gates: if every plain circuit
for the restriction needs `s` gates, a house circuit for `g` needs `s + 1`. -/
theorem essential_fix_house (n : ℕ) (g : Pt n → Bool) (i : Fin n) (b : Bool) (s : ℕ)
    (hess : Ess g (fun _ => none) i)
    (hnc : NonConst g (Function.update (fun _ => none) i (some b)))
    (hs : ∀ C' : Ckt n, Comp C' g (Function.update (fun _ => none) i (some b)) → s ≤ C'.sz)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hC : ∀ x : Pt n, C.eval (List.ofFn x) = g x) : s + 1 ≤ C.size := by
  obtain ⟨C', hC', hsz'⟩ := essential_fix (conv_comp C h2 g hC) rfl hess b hnc
  have := hs C' hC'
  have hsz : (conv n C).sz = C.size := by
    show (Finset.range C.gates.length).card = C.gates.length
    simp
  omega

end SP91


namespace SP91

variable {n m : ℕ}

/-! ## The restriction as a disperser on its free inputs -/

/-- The part of the linear form `q` at `x` that lies outside the range of `e`. -/
def rest (e : Fin m → Fin n) (q x : Pt n) : Bool :=
  zb (∑ i ∈ Finset.univ \ Finset.univ.image e, bz (q i && x i))

theorem dot_split (e : Fin m → Fin n) (he : Function.Injective e) (q x : Pt n) :
    dot q x = xor (dot (fun j => q (e j)) (fun j => x (e j))) (rest e q x) := by
  unfold dot rest
  rw [← zb_add]
  congr 1
  rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image e)),
    Finset.sum_image (fun a _ b _ h => he h), add_comm]

theorem rest_congr (e : Fin m → Fin n) (q x y : Pt n)
    (h : ∀ i, (∀ j, e j ≠ i) → x i = y i) : rest e q x = rest e q y := by
  unfold rest
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_sdiff, Finset.mem_image] at hi
  rw [h i (fun j hj => hi.2 ⟨j, Finset.mem_univ _, hj⟩)]

/-- Extend a point on the free inputs by the values of `x0` elsewhere. -/
noncomputable def ext (e : Fin m → Fin n) (x0 : Pt n) (y : Pt m) : Pt n :=
  fun i => if h : ∃ j, e j = i then y h.choose else x0 i

theorem ext_e (e : Fin m → Fin n) (he : Function.Injective e) (x0 : Pt n) (y : Pt m) (j : Fin m) :
    ext e x0 y (e j) = y j := by
  have h : ∃ j', e j' = e j := ⟨j, rfl⟩
  unfold ext
  rw [difp h]
  exact congrArg y (he h.choose_spec)

theorem ext_off (e : Fin m → Fin n) (x0 : Pt n) (y : Pt m) (i : Fin n) (h : ∀ j, e j ≠ i) :
    ext e x0 y i = x0 i := by
  have h' : ¬ ∃ j, e j = i := fun ⟨j, hj⟩ => h j hj
  unfold ext
  rw [difn h']

theorem free_of_embed (ρ : Fin n → Option Bool) (e : Fin m → Fin n) (he : Function.Injective e)
    (hr : ∀ i, ρ i = none ↔ ∃ j, e j = i) : free ρ = m := by
  unfold free
  have : (Finset.univ.filter fun j => ρ j = none) = Finset.univ.image e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact hr i
  rw [this, Finset.card_image_of_injective _ he]
  simp

/-- If the free inputs of `ρ` are enumerated by `e` and `g` on the subcube is `f` of the free
inputs, with `f` a disperser on `m` bits, then `g` is a disperser on the subcube. -/
theorem relDisp_of_embed {d : ℕ} (g : Pt n → Bool) (ρ : Fin n → Option Bool) (e : Fin m → Fin n)
    (he : Function.Injective e) (hr : ∀ i, ρ i = none ↔ ∃ j, e j = i) (f : Pt m → Bool)
    (hf : Disp m d f) (hg : ∀ x ∈ Restr ρ, g x = f (fun j => x (e j))) : RelDisp g ρ d := by
  intro K hK x hx hxR
  rw [free_of_embed ρ e he hr] at hK
  have hlen : (K.map fun q : Pt n × Bool =>
      ((fun j => q.1 (e j) : Pt m), xor q.2 (rest e q.1 x))).length + d ≤ m := by
    rw [List.length_map]; exact hK
  have hx' : (fun j => x (e j)) ∈ Sol (K.map fun q : Pt n × Bool =>
      ((fun j => q.1 (e j) : Pt m), xor q.2 (rest e q.1 x))) := by
    intro q' hq'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    have h1 := dot_split e he q.1 x
    have h2 : dot q.1 x = q.2 := hx q hq
    show dot (fun j => q.1 (e j)) (fun j => x (e j)) = xor q.2 (rest e q.1 x)
    rw [← h2, h1]
    cases dot (fun j => q.1 (e j)) (fun j => x (e j)) <;> cases rest e q.1 x <;> rfl
  obtain ⟨y', hy', hne⟩ := hf _ hlen _ hx'
  have hoff : ∀ i, (∀ j, e j ≠ i) → ext e x y' i = x i := fun i h => ext_off e x y' i h
  have hye : (fun j => ext e x y' (e j)) = y' := funext fun j => ext_e e he x y' j
  have hyR : ext e x y' ∈ Restr ρ := by
    intro i b hi
    have hno : ∀ j, e j ≠ i := by
      intro j hj
      have := (hr i).mpr ⟨j, hj⟩
      rw [this] at hi; cases hi
    rw [hoff i hno]; exact hxR i b hi
  refine ⟨ext e x y', ?_, hyR, ?_⟩
  · intro q hq
    have h1 := dot_split e he q.1 (ext e x y')
    rw [hye, rest_congr e q.1 _ x hoff] at h1
    have h3 : dot (fun j => q.1 (e j)) y' = xor q.2 (rest e q.1 x) :=
      hy' _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rw [h1, h3]
    cases q.2 <;> cases rest e q.1 x <;> rfl
  · rw [hg _ hyR, hg x hxR, hye]
    exact hne

/-- **The transfer on house circuits, with a disperser in Mathlib's terms.** A house circuit of
fan-in at most two computes `g` on `n` bits. `k` inputs are fixed one at a time, each essential
for the current restriction. The `m` inputs left free are enumerated by `e`, and on the final
subcube `g` is `f` of those inputs, with `f` an affine disperser for dimension `d ≤ m`. Then
the circuit has at least `k + 3m - 4d` gates. -/
theorem essential_transfer_affine (n m d : ℕ) (g : Pt n → Bool)
    (l : List (Fin n × Bool)) (ρ' : Fin n → Option Bool)
    (hch : Chain g (fun _ => none) l ρ')
    (e : Fin m → Fin n) (he : Function.Injective e) (hr : ∀ i, ρ' i = none ↔ ∃ j, e j = i)
    (f : (Fin m → ZMod 2) → Bool) (hf : IsAffineDisperser m d f) (hdm : d ≤ m)
    (hg : ∀ x ∈ Restr ρ', g x = f (fun j => if x (e j) then 1 else 0))
    (C : PEqualNP.CircuitLowerBounds.Circuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hC : ∀ x : Pt n, C.eval (List.ofFn x) = g x) :
    l.length + 3 * m ≤ C.size + 4 * d := by
  have hfree := free_of_embed ρ' e he hr
  have hd : RelDisp g ρ' d :=
    relDisp_of_embed g ρ' e he hr (fun y => f (toZ y)) (disp_of_affine hf) hg
  have := essential_transfer_house n d g l ρ' hch hd (by rw [hfree]; exact hdm) C h2 hC
  rw [hfree] at this
  exact this

/-- The shape used for the universal language: `L + p` essential bits are fixed and the
restriction is a disperser on `L - 1` bits. -/
theorem essential_transfer_U (n L p d : ℕ) (g : Pt n → Bool)
    (l : List (Fin n × Bool)) (hl : l.length = L + p) (ρ' : Fin n → Option Bool)
    (hch : Chain g (fun _ => none) l ρ')
    (e : Fin (L - 1) → Fin n) (he : Function.Injective e)
    (hr : ∀ i, ρ' i = none ↔ ∃ j, e j = i)
    (f : (Fin (L - 1) → ZMod 2) → Bool) (hf : IsAffineDisperser (L - 1) d f) (hdm : d ≤ L - 1)
    (hg : ∀ x ∈ Restr ρ', g x = f (fun j => if x (e j) then 1 else 0))
    (C : PEqualNP.CircuitLowerBounds.Circuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hC : ∀ x : Pt n, C.eval (List.ofFn x) = g x) :
    L + p + 3 * (L - 1) ≤ C.size + 4 * d := by
  have := essential_transfer_affine n (L - 1) d g l ρ' hch e he hr f hf hdm hg C h2 hC
  omega

end SP91

#print axioms SP91.essential_fix
#print axioms SP91.essential_transfer_house
#print axioms SP91.essential_transfer_affine
#print axioms SP91.essential_transfer_U

-- End of affine-disperser-3n/EssentialTransfer.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_abed91af
