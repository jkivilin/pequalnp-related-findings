import PEqualNP.Library.NotProfileWeightBand
import PEqualNP.Library.Helpers.FiniteGateBank

/-
  pathfinding/sp358/lean/SliceBank.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_dd6b4c89.
-/

/-!
# Part 1: simulation of gate lists inside a `FiniteGateBank.Net`

Two simulations that copy a gate list of the hub's circuit type into a NOT-free `Net`:
* `sim1`: a NOT-free gate list, one new gate per gate, its input wires read from any available
  functions (used to copy a monotone circuit with an input fixed to `false`);
* `sim2`: a gate list with AND, OR and NOT gates anywhere, pushed down to the inputs in dual-rail
  form: every wire gets a positive and a negative rail, two new gates per AND/OR gate and none per
  NOT gate. The negative rails of the inputs are read from any available functions.
-/

namespace SP358

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.FiniteGateBank
open PEqualNP.MetaComplexity.CoverCircuit (run run_length run_append run_singleton getD_run
  eval_and2 eval_or2)

variable {X : Type} {n : ℕ} {raw : X → List Bool}

theorem has_congr {p : Net n} {f g : X → Bool} (h : p.has raw f) (e : ∀ x, f x = g x) :
    p.has raw g := by
  obtain ⟨i, hi, ev⟩ := h
  exact ⟨i, hi, fun x => (ev x).trans (e x)⟩

theorem getD_snoc {α : Type} (L : List α) (a d : α) (j : ℕ) :
    (L ++ [a]).getD j d = if j = L.length then a else L.getD j d := by
  split_ifs with h
  · subst h; simp
  · by_cases hj : j < L.length
    · exact List.getD_append _ _ _ _ hj
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_at {α : Type} (L : List α) (a d : α) (j : ℕ) (h : j = L.length) :
    (L ++ [a]).getD j d = a := by
  rw [getD_snoc]; simp [h]

theorem getD_snoc_ne' {α : Type} (L : List α) (a d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [a]).getD j d = L.getD j d := by
  rw [getD_snoc]; simp [h]

/-! ## Single rail -/

theorem has_snoc {p : Net n} {st : X → List Bool} {L : ℕ} (hL : ∀ x, (st x).length = L)
    {v : X → Bool} (hst : ∀ w, p.has raw (fun x => (st x).getD w false)) (hv : p.has raw v) :
    ∀ w, p.has raw (fun x => (st x ++ [v x]).getD w false) := by
  intro w
  by_cases hw : w = L
  · subst hw
    exact has_congr hv (fun x => by rw [getD_snoc_at _ _ _ _ (hL x).symm])
  · exact has_congr (hst w) (fun x => by rw [getD_snoc_ne' _ _ _ _ (by rw [hL x]; exact hw)])

theorem gate1 (width : ∀ x, (raw x).length = n) {p : Net n} {st : X → List Bool} (g : Gate)
    (hg : (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (hst : ∀ w, p.has raw (fun x => (st x).getD w false))
    (zero : p.has raw (fun _ => false)) (one : p.has raw (fun _ => true)) :
    ∃ q, Grow raw p q 1 0 ∧
      q.has raw (fun x => g.op.eval (g.inputs.map fun i => (st x).getD i false)) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only at hop hlen ⊢
  match ins, hlen with
  | [], _ =>
    refine ⟨p, allowance (start raw p) (by omega), ?_⟩
    rcases hop with rfl | rfl
    · exact has_congr one (fun x => by simp [GateOp.eval])
    · exact has_congr zero (fun x => by simp [GateOp.eval])
  | [i], _ =>
    refine ⟨p, allowance (start raw p) (by omega), ?_⟩
    rcases hop with rfl | rfl
    · exact has_congr (hst i) (fun x => by simp [GateOp.eval])
    · exact has_congr (hst i) (fun x => by simp [GateOp.eval])
  | [i, j], _ =>
    rcases hop with rfl | rfl
    · obtain ⟨q, gq, hq⟩ := binary width p _ _ (hst i) (hst j) true
      exact ⟨q, gq, has_congr hq (fun x => by simp [eval_and2])⟩
    · obtain ⟨q, gq, hq⟩ := binary width p _ _ (hst i) (hst j) false
      exact ⟨q, gq, has_congr hq (fun x => by simp [eval_or2])⟩
  | _ :: _ :: _ :: _, h => simp at h

theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

/-- Copy a NOT-free gate list into a net, its input wires read from available functions. -/
theorem sim1 (width : ∀ x, (raw x).length = n) (gs : List Gate)
    (hgs : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) :
    ∀ (L : ℕ) (st : X → List Bool) (p : Net n), (∀ x, (st x).length = L) →
      p.has raw (fun _ => false) → p.has raw (fun _ => true) →
      (∀ w, p.has raw (fun x => (st x).getD w false)) →
      ∃ q, Grow raw p q gs.length 0 ∧ ∀ w, q.has raw (fun x => (run gs (st x)).getD w false) := by
  induction gs with
  | nil =>
    intro L st p _ _ _ hst
    exact ⟨p, start raw p, fun w => has_congr (hst w) (fun x => rfl)⟩
  | cons g gs ih =>
    intro L st p hL zero one hst
    obtain ⟨q, gq, hv⟩ := gate1 width g (hgs g (by simp)) hst zero one
    have hst' := has_snoc hL (fun w => gq.1 _ (hst w)) hv
    obtain ⟨r, gr, hr⟩ := ih (fun g' hg' => hgs g' (by simp [hg'])) (L + 1) _ q
      (fun x => by simp [hL x]) (gq.1 _ zero) (gq.1 _ one) hst'
    refine ⟨r, ?_, fun w => has_congr (hr w) (fun x => rfl)⟩
    have := chain gq gr
    simpa [Nat.add_comm] using this

/-! ## Dual rail -/

def dflt : Bool × Bool := (false, true)

def dl (b : Bool) : Bool × Bool := (b, !b)

/-- One gate on dual-rail values: AND and OR swap roles on the negative rail, NOT swaps rails. -/
def drOp : GateOp → List (Bool × Bool) → Bool × Bool
  | .and, l => (l.all (·.1), l.any (·.2))
  | .or, l => (l.any (·.1), l.all (·.2))
  | .not, l => ((l.headD dflt).2, (l.headD dflt).1)
  | _, _ => dflt

/-- Dual-rail run of a gate list. A wire that does not exist reads `dflt = (false, true)`. -/
def drRun (gs : List Gate) (v : List (Bool × Bool)) : List (Bool × Bool) :=
  gs.foldl (fun v g => v ++ [drOp g.op (g.inputs.map fun i => v.getD i dflt)]) v

theorem drRun_cons (g : Gate) (gs : List Gate) (v : List (Bool × Bool)) :
    drRun (g :: gs) v = drRun gs (v ++ [drOp g.op (g.inputs.map fun i => v.getD i dflt)]) := rfl

theorem drOp_dl (op : GateOp) (hop : op = .and ∨ op = .or ∨ op = .not) (l : List Bool) :
    drOp op (l.map dl) = dl (op.eval l) := by
  rcases hop with rfl | rfl | rfl
  · induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [drOp, dl, GateOp.eval, List.map_cons, List.all_cons, List.any_cons] at ih ⊢
      rw [Prod.mk.injEq] at ih ⊢
      rw [ih.1, ih.2]; cases b <;> simp
  · induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [drOp, dl, GateOp.eval, List.map_cons, List.all_cons, List.any_cons] at ih ⊢
      rw [Prod.mk.injEq] at ih ⊢
      rw [ih.1, ih.2]; cases b <;> simp
  · cases l with
    | nil => rfl
    | cons b l => simp [drOp, dl, GateOp.eval]

theorem getD_map_dl (w : List Bool) (i : ℕ) : (w.map dl).getD i dflt = dl (w.getD i false) := by
  rw [show dflt = dl false from rfl, List.getD_map]

/-- On the honest negative rail the dual-rail run is the ordinary run. -/
theorem dr_neg (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not) :
    ∀ w : List Bool, drRun gs (w.map dl) = (run gs w).map dl := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    rw [drRun_cons, run_cons]
    have e : (g.inputs.map fun i => (w.map dl).getD i dflt)
        = (g.inputs.map fun i => w.getD i false).map dl := by
      simp only [List.map_map]
      congr 1
      funext i
      exact getD_map_dl w i
    rw [e, drOp_dl _ (hgs g (by simp)), ← ih (fun g' hg' => hgs g' (by simp [hg']))]
    simp

def PLe (v v' : List (Bool × Bool)) : Prop :=
  v.length = v'.length ∧
    ∀ i, (v.getD i dflt).1 ≤ (v'.getD i dflt).1 ∧ (v.getD i dflt).2 ≤ (v'.getD i dflt).2

theorem band_le {a a' b b' : Bool} (ha : a ≤ a') (hb : b ≤ b') : (a && b) ≤ (a' && b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all

theorem bor_le {a a' b b' : Bool} (ha : a ≤ a') (hb : b ≤ b') : (a || b) ≤ (a' || b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all

theorem drOp_mono (op : GateOp) (ins : List ℕ) (F F' : ℕ → Bool × Bool)
    (h : ∀ i, (F i).1 ≤ (F' i).1 ∧ (F i).2 ≤ (F' i).2) :
    (drOp op (ins.map F)).1 ≤ (drOp op (ins.map F')).1 ∧
      (drOp op (ins.map F)).2 ≤ (drOp op (ins.map F')).2 := by
  cases op with
  | and =>
    induction ins with
    | nil => simp [drOp]
    | cons i ins ih =>
      simp only [drOp, List.map_cons, List.all_cons, List.any_cons] at ih ⊢
      exact ⟨band_le (h i).1 ih.1, bor_le (h i).2 ih.2⟩
  | or =>
    induction ins with
    | nil => simp [drOp]
    | cons i ins ih =>
      simp only [drOp, List.map_cons, List.all_cons, List.any_cons] at ih ⊢
      exact ⟨bor_le (h i).1 ih.1, band_le (h i).2 ih.2⟩
  | not =>
    cases ins with
    | nil => simp [drOp]
    | cons i ins => simp only [drOp, List.map_cons, List.headD_cons]; exact ⟨(h i).2, (h i).1⟩
  | mod m => simp [drOp]
  | maj => simp [drOp]

/-- The dual-rail run is monotone in both rails. -/
theorem dr_mono (gs : List Gate) : ∀ v v', PLe v v' → PLe (drRun gs v) (drRun gs v') := by
  induction gs with
  | nil => intro v v' h; exact h
  | cons g gs ih =>
    intro v v' h
    rw [drRun_cons, drRun_cons]
    apply ih
    refine ⟨by simp [h.1], fun i => ?_⟩
    rw [getD_snoc, getD_snoc, h.1]
    split_ifs
    · exact drOp_mono g.op g.inputs _ _ (fun j => h.2 j)
    · rw [← h.1] at *; exact h.2 i

def Avail2 (p : Net n) (raw : X → List Bool) (st : X → List (Bool × Bool)) : Prop :=
  ∀ w, p.has raw (fun x => ((st x).getD w dflt).1) ∧ p.has raw (fun x => ((st x).getD w dflt).2)

theorem has_snoc2 {p : Net n} {st : X → List (Bool × Bool)} {L : ℕ}
    (hL : ∀ x, (st x).length = L) {v : X → Bool × Bool} (hst : Avail2 p raw st)
    (h1 : p.has raw (fun x => (v x).1)) (h2 : p.has raw (fun x => (v x).2)) :
    Avail2 p raw (fun x => st x ++ [v x]) := by
  intro w
  by_cases hw : w = L
  · subst hw
    exact ⟨has_congr h1 (fun x => by rw [getD_snoc_at _ _ _ _ (hL x).symm]),
      has_congr h2 (fun x => by rw [getD_snoc_at _ _ _ _ (hL x).symm])⟩
  · exact ⟨has_congr (hst w).1 (fun x => by rw [getD_snoc_ne' _ _ _ _ (by rw [hL x]; exact hw)]),
      has_congr (hst w).2 (fun x => by rw [getD_snoc_ne' _ _ _ _ (by rw [hL x]; exact hw)])⟩

theorem avail2_mono {p q : Net n} {st : X → List (Bool × Bool)} (hst : Avail2 p raw st)
    (keep : ∀ f, p.has raw f → q.has raw f) : Avail2 q raw st :=
  fun w => ⟨keep _ (hst w).1, keep _ (hst w).2⟩

theorem gate2 (width : ∀ x, (raw x).length = n) {p : Net n} {st : X → List (Bool × Bool)}
    (g : Gate) (hg : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hst : Avail2 p raw st)
    (zero : p.has raw (fun _ => false)) (one : p.has raw (fun _ => true)) :
    ∃ q, Grow raw p q 2 0 ∧
      q.has raw (fun x => (drOp g.op (g.inputs.map fun i => (st x).getD i dflt)).1) ∧
      q.has raw (fun x => (drOp g.op (g.inputs.map fun i => (st x).getD i dflt)).2) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only at hop hlen ⊢
  match ins, hlen with
  | [], _ =>
    refine ⟨p, allowance (start raw p) (by omega), ?_⟩
    rcases hop with rfl | rfl | rfl
    · exact ⟨has_congr one (fun x => by simp [drOp]), has_congr zero (fun x => by simp [drOp])⟩
    · exact ⟨has_congr zero (fun x => by simp [drOp]), has_congr one (fun x => by simp [drOp])⟩
    · exact ⟨has_congr one (fun x => by simp [drOp, dflt]),
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp358/lean/SliceBank.lean · wm__gh_jkivilin_dd6b4c89_1
        has_congr zero (fun x => by simp [drOp, dflt])⟩
  | [i], _ =>
    refine ⟨p, allowance (start raw p) (by omega), ?_⟩
    rcases hop with rfl | rfl | rfl
    · exact ⟨has_congr (hst i).1 (fun x => by simp [drOp]),
        has_congr (hst i).2 (fun x => by simp [drOp])⟩
    · exact ⟨has_congr (hst i).1 (fun x => by simp [drOp]),
        has_congr (hst i).2 (fun x => by simp [drOp])⟩
    · exact ⟨has_congr (hst i).2 (fun x => by simp [drOp]),
        has_congr (hst i).1 (fun x => by simp [drOp])⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · obtain ⟨q, gq, hq⟩ := binary width p _ _ (hst i).1 (hst j).1 true
      obtain ⟨r, gr, hr⟩ := binary width q _ _ (gq.1 _ (hst i).2) (gq.1 _ (hst j).2) false
      refine ⟨r, chain gq gr, gr.1 _ (has_congr hq (fun x => by simp [drOp])),
        has_congr hr (fun x => by simp [drOp])⟩
    · obtain ⟨q, gq, hq⟩ := binary width p _ _ (hst i).1 (hst j).1 false
      obtain ⟨r, gr, hr⟩ := binary width q _ _ (gq.1 _ (hst i).2) (gq.1 _ (hst j).2) true
      refine ⟨r, chain gq gr, gr.1 _ (has_congr hq (fun x => by simp [drOp])),
        has_congr hr (fun x => by simp [drOp])⟩
    · refine ⟨p, allowance (start raw p) (by omega), ?_⟩
      exact ⟨has_congr (hst i).2 (fun x => by simp [drOp]),
        has_congr (hst i).1 (fun x => by simp [drOp])⟩
  | _ :: _ :: _ :: _, h => simp at h

/-- Dual-rail copy of a gate list with NOT gates anywhere: two new gates per gate at most. -/
theorem sim2 (width : ∀ x, (raw x).length = n) (gs : List Gate)
    (hgs : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    ∀ (L : ℕ) (st : X → List (Bool × Bool)) (p : Net n), (∀ x, (st x).length = L) →
      p.has raw (fun _ => false) → p.has raw (fun _ => true) → Avail2 p raw st →
      ∃ q, Grow raw p q (2 * gs.length) 0 ∧ Avail2 q raw (fun x => drRun gs (st x)) := by
  induction gs with
  | nil =>
    intro L st p _ _ _ hst
    exact ⟨p, by simpa using start raw p, hst⟩
  | cons g gs ih =>
    intro L st p hL zero one hst
    obtain ⟨q, gq, h1, h2⟩ := gate2 width g (hgs g (by simp)) hst zero one
    have hst' := has_snoc2 hL (avail2_mono hst gq.1) h1 h2
    obtain ⟨r, gr, hr⟩ := ih (fun g' hg' => hgs g' (by simp [hg'])) (L + 1) _ q
      (fun x => by simp [hL x]) (gq.1 _ zero) (gq.1 _ one) hst'
    refine ⟨r, ?_, fun w => ⟨has_congr (hr w).1 (fun x => rfl), has_congr (hr w).2 (fun x => rfl)⟩⟩
    have := chain gq gr
    refine allowance (by simpa using this) (by simp; omega)

/-! # Part 2: nets on the hub's inputs, the threshold bank, Dunne's lemma, the slice and band bounds -/

open NotProfileComposition NotProfileWeightBand

private theorem wm__gh_jkivilin_dd6b4c89_1 : True := trivial

abbrev Pt (n : ℕ) := Fin n → Bool

/-- The hub's input convention: the circuit reads `List.ofFn x`. -/
def ofFnRaw (n : ℕ) : Pt n → List Bool := fun x => List.ofFn x

theorem ofFnRaw_width (n : ℕ) : ∀ x : Pt n, (ofFnRaw n x).length = n := by
  intro x; simp [ofFnRaw]

theorem getD_ofFn_lt {α : Type} {m : ℕ} (F : Fin m → α) (d : α) (v : ℕ) (hv : v < m) :
    (List.ofFn F).getD v d = F ⟨v, hv⟩ := by
  simp [List.getD_eq_getElem?_getD, hv]

theorem getD_ofFn_ge {α : Type} {m : ℕ} (F : Fin m → α) (d : α) (v : ℕ) (hv : m ≤ v) :
    (List.ofFn F).getD v d = d :=
  List.getD_eq_default _ _ (by simpa using hv)

theorem has_input (p : Net n) (i : Fin n) : p.has (ofFnRaw n) (fun x => x i) := by
  refine ⟨i, by have := i.isLt; omega, fun x => ?_⟩
  rw [getD_run _ _ _ (by simp [ofFnRaw])]
  exact getD_ofFn_lt x false i i.isLt

/-- The starting net: the constants `false` (wire `n`) and `true` (wire `n + 1`). -/
def base (n : ℕ) : Net n where
  gates := [⟨.or, []⟩, ⟨.and, []⟩]
  fan := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp
  back := by
    intro j hj i hi
    have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl <;> simp at hi

theorem base_zero : (base n).has (ofFnRaw n) (fun _ => false) := by
  refine ⟨n, by simp [base], fun x => ?_⟩
  simp [base, run, ofFnRaw, GateOp.eval]

theorem base_one : (base n).has (ofFnRaw n) (fun _ => true) := by
  refine ⟨n + 1, by simp [base], fun x => ?_⟩
  simp [base, run, ofFnRaw, GateOp.eval]

theorem base_cost : (base n).cost = 0 := rfl

theorem base_length : (base n).gates.length = 2 := rfl

theorem budget_mono {f : Rule n} {k s s' : ℕ} (h : Budget f k s) (hs : s ≤ s') : Budget f k s' := by
  obtain ⟨C, a, b, c, d⟩ := h
  exact ⟨C, a, b, c.trans hs, d⟩

/-- A NOT-free net computing `F` is a hub circuit with no NOT gate. -/
theorem budget_of_net {F : Rule n} (q : Net n) (hc : q.cost = 0) (hF : q.has (ofFnRaw n) F) :
    Budget F 0 q.gates.length := by
  obtain ⟨i, _, ev⟩ := hF
  refine ⟨⟨q.gates, i⟩, fun g hg => q.fan g hg, ?_, le_rfl, fun x => ev x⟩
  have : NotBracket.notCount ⟨q.gates, i⟩ = q.cost := rfl
  omega

/-! ## Counting bank -/

/-- The number of true functions of `us` at `x`. -/
def cnt (us : List (X → Bool)) (x : X) : ℕ := (us.map fun u => (u x).toNat).sum

theorem cnt_cons_step (u : X → Bool) (us : List (X → Bool)) (j : ℕ) (x : X) :
    (decide (j + 1 ≤ cnt us x) || (u x && decide (j ≤ cnt us x))) =
      decide (j + 1 ≤ cnt (u :: us) x) := by
  have e : cnt (u :: us) x = (u x).toNat + cnt us x := by simp [cnt]
  rw [e]
  cases u x
  · simp
  · simp only [Bool.toNat_true, Bool.true_and, ← Bool.decide_or, decide_eq_decide]
    constructor
    · intro h; omega
    · intro h; omega

/-- All thresholds `k ≤ K` of a list of available functions, two gates per function and level. -/
theorem countBank (width : ∀ x, (raw x).length = n) (K : ℕ) :
    ∀ (us : List (X → Bool)) (p : Net n), p.has raw (fun _ => false) →
      p.has raw (fun _ => true) → (∀ u ∈ us, p.has raw u) →
      ∃ q, Grow raw p q (us.length * (2 * K)) 0 ∧
        ∀ k, k ≤ K → q.has raw (fun x => decide (k ≤ cnt us x)) := by
  intro us
  induction us with
  | nil =>
    intro p zero one _
    refine ⟨p, by simpa using start raw p, fun k _ => ?_⟩
    cases k with
    | zero => exact has_congr one (fun x => by simp [cnt])
    | succ k => exact has_congr zero (fun x => by simp [cnt])
  | cons u us ih =>
    intro p zero one hus
    obtain ⟨q, gq, hq⟩ := ih p zero one (fun v hv => hus v (by simp [hv]))
    have hu : q.has raw u := gq.1 _ (hus u (by simp))
    obtain ⟨r, gr, hr⟩ := batch (raw := raw) q (List.range K)
      (fun j x => decide (j + 1 ≤ cnt (u :: us) x)) 2 0 (by
        intro j hj q' keep
        have jK : j < K := List.mem_range.mp hj
        obtain ⟨v1, g1, h1⟩ := binary width q' _ _ (keep _ hu) (keep _ (hq j (by omega))) true
        obtain ⟨v2, g2, h2⟩ := binary width v1 _ _ (g1.1 _ (keep _ (hq (j + 1) (by omega)))) h1
          false
        refine ⟨v2, chain g1 g2, has_congr h2 (fun x => ?_)⟩
        rw [← cnt_cons_step u us j x]
        simp)
    refine ⟨r, ?_, fun k hk => ?_⟩
    · have h := chain gq gr
      rw [List.length_range, Nat.mul_zero, Nat.add_zero] at h
      exact allowance h (le_of_eq (by simp only [List.length_cons]; ring))
    · cases k with
      | zero => exact gr.1 _ (gq.1 _ (has_congr one (fun x => by simp)))
      | succ k => exact hr k (List.mem_range.mpr (by omega))

/-- The threshold `Th_k`: at least `k` of the `n` inputs are true. -/
def th (k : ℕ) (x : Pt n) : Bool := decide (k ≤ weight x)

theorem cnt_inputs (x : Pt n) :
    cnt (List.ofFn (fun j : Fin n => fun y : Pt n => y j)) x = weight x := by
  simp [cnt, weight, List.map_ofFn, List.sum_ofFn, Function.comp]

/-- All thresholds `Th_k`, `k ≤ K`, of the inputs: `2 n K` gates. -/
theorem thBank (K : ℕ) (p : Net n) (zero : p.has (ofFnRaw n) (fun _ => false))
    (one : p.has (ofFnRaw n) (fun _ => true)) :
    ∃ q, Grow (ofFnRaw n) p q (n * (2 * K)) 0 ∧ ∀ k, k ≤ K → q.has (ofFnRaw n) (th k) := by
  obtain ⟨q, gq, hq⟩ := countBank (ofFnRaw_width n) K
    (List.ofFn (fun j : Fin n => fun y : Pt n => y j)) p zero one (by
      intro u hu
      rw [List.mem_ofFn] at hu
      obtain ⟨j, rfl⟩ := hu
      exact has_input p j)
  refine ⟨q, by simpa using gq, fun k hk => has_congr (hq k hk) (fun x => ?_)⟩
  rw [cnt_inputs]; rfl

theorem th_budget (a : ℕ) : Budget (th (n := n) a) 0 (2 + n * (2 * a)) := by
  obtain ⟨q, gq, hq⟩ := thBank a (base n) base_zero base_one
  refine budget_mono (budget_of_net q (by rw [gq.2.2, base_cost]) (hq a le_rfl)) ?_
  have := gq.2.1
  rw [base_length] at this
  exact this

/-! ## Dunne's pseudo-complement lemma (the direction used) -/

/-- **(L1), semantic form.** `Φ x y` is any function that is monotone in the block `y` of
negated literals, and agrees with `F` when `y` is the honest negation of `x`. If `h i` lies
between the two restrictions of `F` at `x i`, then `y := h x` also gives `F`. Neither `F` nor `h`
needs to be monotone here; a DeMorgan circuit computes such a `Φ`. -/
theorem pseudo (F : Rule n) (Φ : Pt n → Pt n → Bool) (hΦ : ∀ x, Monotone (Φ x))
    (hrep : ∀ x, Φ x (fun i => !x i) = F x) (h : Fin n → Rule n)
    (lo : ∀ i x, F (Function.update x i false) ≤ h i x)
    (hi : ∀ i x, h i x ≤ F (Function.update x i true)) :
    ∀ x, Φ x (fun i => h i x) = F x := by
  intro x
  cases hF : F x with
  | true =>
    have le : (fun i => !x i) ≤ (fun i => h i x) := by
      intro i
      cases hx : x i with
      | false =>
        have := lo i x
        rw [Function.update_eq_self_iff.mpr hx.symm, hF] at this
        simpa [hx] using this
      | true => simp [hx]
    have := hΦ x le
    rw [hrep, hF] at this
    exact le_antisymm (Bool.le_true _) this
  | false =>
    have le : (fun i => h i x) ≤ (fun i => !x i) := by
      intro i
      cases hx : x i with
      | true =>
        have := hi i x
        rw [Function.update_eq_self_iff.mpr hx.symm, hF] at this
        simpa [hx] using this
      | false => simp [hx]
    have := hΦ x le
    rw [hrep, hF] at this
    exact le_antisymm this (Bool.false_le _)

/-! ## The ceiling step for weight bands -/

theorem band_split (f : Rule n) (a w : ℕ) (x : Pt n) :
    ((f x && th a x) || th (a + w) x) = band f a w x := by
  unfold band th
  by_cases h1 : weight x < a
  · simp [h1, show ¬ a + w ≤ weight x by omega, show ¬ a ≤ weight x by omega]
  · by_cases h2 : a + w ≤ weight x
    · simp [h1, h2]
    · simp [h1, h2, show a ≤ weight x by omega]

/-- The gates of a NOT-free hub circuit are AND and OR gates of fan-in at most two. -/
theorem notFree_ops {E : Circuit} (Efan : FanInTwo E) (Enot : NotBracket.notCount E ≤ 0) :
    ∀ g ∈ E.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨hop, hlen⟩ := Efan g hg
  refine ⟨?_, hlen⟩
  have nn : g.op ≠ .not := by
    intro hn
    have h0 := Nat.eq_zero_of_le_zero Enot
    unfold NotBracket.notCount at h0
    have := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp h0) g hg
    simp [hn] at this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · exact Or.inl h
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp358/lean/SliceBank.lean · wm__gh_jkivilin_dd6b4c89_2
  · exact Or.inr h
  · exact absurd h nn

private theorem wm__gh_jkivilin_dd6b4c89_2 : True := trivial

theorem fanInTwo_ops {C : Circuit} (Cfan : FanInTwo C) :
    ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨hop, hlen⟩ := Cfan g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  exact ⟨hop, hlen⟩

/-- Copy a NOT-free circuit of size `t` for `G` into a net, its input `j` read from any available
function `σ · j`: at most `t` new gates. -/
theorem copyNet {G : Rule n} {t : ℕ} (hG : Budget G 0 t) (σ : Pt n → Pt n) (p : Net n)
    (zero : p.has (ofFnRaw n) (fun _ => false)) (one : p.has (ofFnRaw n) (fun _ => true))
    (hσ : ∀ j, p.has (ofFnRaw n) (fun x => σ x j)) :
    ∃ q, Grow (ofFnRaw n) p q t 0 ∧ q.has (ofFnRaw n) (fun x => G (σ x)) := by
  obtain ⟨E, Efan, Enot, Esize, Eev⟩ := hG
  obtain ⟨r, gr, hr⟩ := sim1 (ofFnRaw_width n) E.gates (notFree_ops Efan Enot) n
    (fun x => List.ofFn (σ x)) p (fun x => by simp) zero one (by
      intro v
      by_cases hv : v < n
      · exact has_congr (hσ ⟨v, hv⟩) (fun x => (getD_ofFn_lt _ _ _ hv).symm)
      · exact has_congr zero (fun x => (getD_ofFn_ge _ _ _ (by omega)).symm))
  exact ⟨r, allowance gr Esize, has_congr (hr E.output) (fun x => Eev _)⟩

/-- The function computed by the dual-rail push-down of `C`, with the negated literal of input
`j` read from `y j`. -/
def drFun (C : Circuit) (x y : Pt n) : Bool :=
  ((drRun C.gates (List.ofFn fun j => (x j, y j))).getD C.output dflt).1

theorem drFun_mono (C : Circuit) (x : Pt n) : Monotone (drFun C x) := by
  intro y y' hy
  have hp : PLe (List.ofFn fun j => (x j, y j)) (List.ofFn fun j => (x j, y' j)) := by
    refine ⟨by simp, fun i => ?_⟩
    by_cases hi : i < n
    · rw [getD_ofFn_lt _ _ _ hi, getD_ofFn_lt _ _ _ hi]
      exact ⟨le_rfl, hy ⟨i, hi⟩⟩
    · rw [getD_ofFn_ge _ _ _ (by omega), getD_ofFn_ge _ _ _ (by omega)]
      exact ⟨le_rfl, le_rfl⟩
  exact ((dr_mono C.gates _ _ hp).2 C.output).1

theorem drFun_neg {C : Circuit} (Cfan : FanInTwo C) (x : Pt n) :
    drFun C x (fun i => !x i) = C.eval (List.ofFn x) := by
  have e : (List.ofFn fun j => (x j, (fun i => !x i) j)) = (List.ofFn x).map dl := by
    rw [List.map_ofFn]; rfl
  unfold drFun
  rw [e, dr_neg C.gates (fun g hg => (fanInTwo_ops Cfan g hg).1), getD_map_dl]
  rfl

/-- The dual-rail push-down of a circuit `C` with NOT gates anywhere, built in a net that has
the functions `h j` for the negated literals: at most `2 |C|` new gates, none of them NOT. -/
theorem drNet {C : Circuit} (Cfan : FanInTwo C) (h : Fin n → Rule n) (p : Net n)
    (zero : p.has (ofFnRaw n) (fun _ => false)) (one : p.has (ofFnRaw n) (fun _ => true))
    (hh : ∀ j, p.has (ofFnRaw n) (h j)) :
    ∃ q, Grow (ofFnRaw n) p q (2 * C.size) 0 ∧
      q.has (ofFnRaw n) (fun x => drFun C x (fun j => h j x)) := by
  let st : Pt n → List (Bool × Bool) := fun x => List.ofFn (fun j : Fin n => (x j, h j x))
  have avail : Avail2 p (ofFnRaw n) st := by
    intro v
    by_cases hv : v < n
    · refine ⟨has_congr (has_input p ⟨v, hv⟩) (fun x => ?_), has_congr (hh ⟨v, hv⟩) (fun x => ?_)⟩
      · simp only [st]; rw [getD_ofFn_lt _ _ _ hv]
      · simp only [st]; rw [getD_ofFn_lt _ _ _ hv]
    · refine ⟨has_congr zero (fun x => ?_), has_congr one (fun x => ?_)⟩
      · simp only [st]; rw [getD_ofFn_ge _ _ _ (by omega)]; rfl
      · simp only [st]; rw [getD_ofFn_ge _ _ _ (by omega)]; rfl
  obtain ⟨q, gq, hq⟩ := sim2 (ofFnRaw_width n) C.gates (fanInTwo_ops Cfan) n st p
    (fun x => by simp [st]) zero one avail
  exact ⟨q, gq, has_congr (hq C.output).1 (fun x => rfl)⟩

/-- **(L1), circuit form in hub types (Dunne's pseudo-complement lemma, the direction used, with
the push-down of NOT gates).** `F` has a fan-in-two circuit of size `s` with NOT gates anywhere;
each `h i` has a NOT-free circuit of size `t`, and `F (x with x i := 0) ≤ h i x ≤ F (x with
x i := 1)`. Then `F` has a NOT-free fan-in-two circuit of size `2 s + n t + 2`: the dual-rail
push-down of the circuit (at most two gates per gate) with `h i` in place of the literal
`NOT x i`, the `n` circuits for `h i`, and two constant gates. -/
theorem dunne_replace {k s t : ℕ} {F : Rule n} (hC : Budget F k s) (h : Fin n → Rule n)
    (hh : ∀ i, Budget (h i) 0 t)
    (lo : ∀ i x, F (Function.update x i false) ≤ h i x)
    (hi : ∀ i x, h i x ≤ F (Function.update x i true)) :
    Budget F 0 (2 * s + n * t + 2) := by
  obtain ⟨p1, g1, hcop⟩ := batch (raw := ofFnRaw n) (base n) (List.finRange n) h t 0 (by
    intro i _ q keep
    exact copyNet (hh i) id q (keep _ base_zero) (keep _ base_one) (fun j => has_input q j))
  obtain ⟨C, Cfan, -, Csize, Cev⟩ := hC
  obtain ⟨p2, g2, h2⟩ := drNet Cfan h p1 (g1.1 _ base_zero) (g1.1 _ base_one)
    (fun j => hcop j (List.mem_finRange _))
  have key := pseudo F (drFun C) (drFun_mono C) (fun x => (drFun_neg Cfan x).trans (Cev x)) h lo hi
  have gall := chain g1 g2
  have hb := budget_of_net p2 (by simp [gall.2.2, base_cost])
    (has_congr h2 (fun x => key x))
  refine budget_mono hb ?_
  have len := gall.2.1
  rw [base_length, List.length_finRange] at len
  have : C.size ≤ s := Csize
  omega

/-- **The ceiling step.** `f` has a circuit of size `s` with any number of NOT gates; `G` has a
NOT-free circuit of size `t`; the functions `h i x = G (x with x i := false)` are
pseudo-complements for `band f a (w + 1)`. Then `band f a (w + 1)` has a NOT-free circuit of size
`2 s + n t + 2 n (a + w + 1) + 4`: two constants, a threshold bank, `n` copies of `G`, the
dual-rail push-down of the circuit of `f` with `h i` in place of `NOT x i`, and two gates. -/
theorem ceilingStep {k s t a w : ℕ} {f : Rule n} (hC : Budget f k s) (G : Rule n)
    (hG : Budget G 0 t)
    (lo : ∀ i x, band f a (w + 1) (Function.update x i false) ≤ G (Function.update x i false))
    (hi : ∀ i x, G (Function.update x i false) ≤ band f a (w + 1) (Function.update x i true)) :
    Budget (band f a (w + 1)) 0 (2 * s + n * t + n * (2 * (a + w + 1)) + 4) := by
  have width := ofFnRaw_width n
  obtain ⟨p1, g1, hth⟩ := thBank (a + w + 1) (base n) base_zero base_one
  have zero1 := g1.1 _ base_zero
  have one1 := g1.1 _ base_one
  let hfun : Fin n → Rule n := fun i x => G (Function.update x i false)
  obtain ⟨p2, g2, hcop⟩ := batch (raw := ofFnRaw n) p1 (List.finRange n) hfun t 0 (by
    intro i _ q keep
    refine copyNet hG (fun x => Function.update x i false) q (keep _ zero1) (keep _ one1)
      (fun j => ?_)
    by_cases hj : j = i
    · subst hj; exact has_congr (keep _ zero1) (fun x => by simp)
    · exact has_congr (has_input q j) (fun x => by rw [Function.update_of_ne hj]))
  obtain ⟨C, Cfan, -, Csize, Cev⟩ := hC
  obtain ⟨p3, g3, h3⟩ := drNet Cfan hfun p2 (g2.1 _ zero1) (g2.1 _ one1)
    (fun j => hcop j (List.mem_finRange _))
  obtain ⟨p4, g4, h4⟩ := binary width p3 _ _ h3 (g3.1 _ (g2.1 _ (hth a (by omega)))) true
  obtain ⟨p5, g5, h5⟩ := binary width p4 _ _ h4
    (g4.1 _ (g3.1 _ (g2.1 _ (hth (a + w + 1) le_rfl)))) false
  let Φ : Pt n → Pt n → Bool := fun x y => ((drFun C x y && th a x) || th (a + w + 1) x)
  have hΦ : ∀ x, Monotone (Φ x) :=
    fun x y y' hy => bor_le (band_le (drFun_mono C x hy) le_rfl) le_rfl
  have hrep : ∀ x, Φ x (fun i => !x i) = band f a (w + 1) x := by
    intro x
    simp only [Φ]
    rw [drFun_neg Cfan x, Cev x, ← band_split f a (w + 1) x, Nat.add_assoc]
  have key := pseudo (band f a (w + 1)) Φ hΦ hrep hfun lo hi
  have final : p5.has (ofFnRaw n) (band f a (w + 1)) := by
    refine has_congr h5 (fun x => ?_)
    rw [← key x]
    simp [Φ]
  have gall := chain (chain (chain (chain g1 g2) g3) g4) g5
  have hb := budget_of_net p5 (by simp [gall.2.2, base_cost]) final
  refine budget_mono hb ?_
  have len := gall.2.1
  rw [base_length, List.length_finRange] at len
  have : C.size ≤ s := Csize
  omega

/-! ## (L2) Berkowitz's slice theorem -/

theorem weight_update (x : Pt n) (i : Fin n) (b : Bool) :
    weight (Function.update x i b) + (x i).toNat = weight x + b.toNat := by
  unfold weight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : ∑ j ∈ Finset.univ.erase i, (Function.update x i b j).toNat
      = ∑ j ∈ Finset.univ.erase i, (x j).toNat :=
    Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [this, Function.update_self]
  omega

theorem weight_update_true (x : Pt n) (i : Fin n) :
    weight (Function.update x i true) = weight (Function.update x i false) + 1 := by
  have h1 := weight_update x i true
  have h2 := weight_update x i false
  simp at h1 h2
  omega

theorem update_le_update (x : Pt n) (i : Fin n) :
    Function.update x i false ≤ Function.update x i true := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem band_zero (f : Rule n) (a : ℕ) : band f a 0 = th a := by
  funext x
  unfold band th
  by_cases h : weight x < a
  · simp [h, show ¬ a ≤ weight x by omega]
  · simp [h, show a ≤ weight x by omega]

/-- **(L2) Berkowitz's slice theorem in hub types.** Any `f` (monotone or not) with a fan-in-two
circuit of size `s` and any number of NOT gates: its slice `band f a 1` has a NOT-free fan-in-two
circuit of size `2 s + T`, `T = n (2 + 2 n a) + 2 n (a + 1) + 4`. -/
theorem berkowitz_slice {k s : ℕ} (f : Rule n) (a : ℕ) (hC : Budget f k s) :
    Budget (band f a 1) 0 (2 * s + (n * (2 + n * (2 * a)) + n * (2 * (a + 1)) + 4)) := by
  have h := ceilingStep (a := a) (w := 0) hC (th a) (th_budget a)
    (fun i x => by
      rw [← band_zero f a]
      unfold band
      split_ifs <;> simp_all)
    (fun i x => by
      unfold th band
      have := weight_update_true x i
      by_cases h : a ≤ weight (Function.update x i false)
      · simp [h, show ¬ weight (Function.update x i true) < a by omega,
          show a + (0 + 1) ≤ weight (Function.update x i true) by omega]
      · simp [h])
  simpa [Nat.add_assoc] using h

theorem slice_lo (f : Rule n) (a : ℕ) (i : Fin n) (x : Pt n) :
    band f a (0 + 1) (Function.update x i false) ≤ th a (Function.update x i false) := by
  rw [← band_zero f a]
  unfold band
  split_ifs <;> simp_all

theorem slice_hi (f : Rule n) (a : ℕ) (i : Fin n) (x : Pt n) :
    th a (Function.update x i false) ≤ band f a (0 + 1) (Function.update x i true) := by
  unfold th band
  have := weight_update_true x i
  by_cases h : a ≤ weight (Function.update x i false)
  · simp [h, show ¬ weight (Function.update x i true) < a by omega,
      show a + (0 + 1) ≤ weight (Function.update x i true) by omega]
  · simp [h]

/-! ## (L3) Kardes's Lemma 5.1 -/

/-- The size recurrence of the band bound: `S 0 = 2 + 2 n a` (the threshold `Th_a`),
`S (w + 1) = 2 s + n S w + 2 n (a + w + 1) + 4`. -/
def bandSize (n s a : ℕ) : ℕ → ℕ
  | 0 => 2 + n * (2 * a)
  | w + 1 => 2 * s + n * bandSize n s a w + n * (2 * (a + w + 1)) + 4

theorem band_succ_le (f : Rule n) (a w : ℕ) (x : Pt n) : band f a (w + 1) x ≤ band f a w x := by
  unfold band
  split_ifs <;> simp_all
  omega

theorem band_step_hi {f : Rule n} (hf : Monotone f) (a w : ℕ) (x : Pt n) (i : Fin n) :
    band f a w (Function.update x i false) ≤ band f a (w + 1) (Function.update x i true) := by
  have hw := weight_update_true x i
  have hm := hf (update_le_update x i)
  unfold band
  split_ifs <;> simp_all <;> omega

/-- **(L3) Kardes's Lemma 5.1 in hub types**, as the exact recurrence: a monotone `f` with a
fan-in-two circuit of size `s` (any number of NOT gates) has, for every `a` and `w`, a NOT-free
fan-in-two circuit for `band f a w` of size `bandSize n s a w`. -/
theorem kardes_band {k s : ℕ} (f : Rule n) (hf : Monotone f) (a : ℕ) (hC : Budget f k s) :
    ∀ w, Budget (band f a w) 0 (bandSize n s a w)
  | 0 => by rw [band_zero]; exact th_budget a
  | w + 1 => ceilingStep hC (band f a w) (kardes_band f hf a hC w)
      (fun i x => band_succ_le f a w _) (fun i x => band_step_hi hf a w x i)

/-- Closed form of the recurrence: `S w ≤ (n + 1) ^ w (2 s + 2 n (a + w) + 2 n a + 6)`. -/
theorem bandSize_le (n s a w : ℕ) :
    bandSize n s a w ≤ (n + 1) ^ w * (2 * s + 2 * n * (a + w) + 2 * n * a + 6) := by
  set B := 2 * s + 2 * n * (a + w) + 4
  have hB : ∀ j, j < w → 2 * s + n * (2 * (a + j + 1)) + 4 ≤ B := by
    intro j hj
    have : n * (2 * (a + j + 1)) ≤ 2 * n * (a + w) := by
      have : a + j + 1 ≤ a + w := by omega
      calc n * (2 * (a + j + 1)) = 2 * n * (a + j + 1) := by ring
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp358/lean/SliceBank.lean · wm__gh_jkivilin_dd6b4c89_3
        _ ≤ 2 * n * (a + w) := Nat.mul_le_mul_left _ this
    omega
  have claim : ∀ j, j ≤ w → bandSize n s a j ≤ (n + 1) ^ j * (2 + n * (2 * a) + B) := by
    intro j
    induction j with
    | zero => intro _; simp [bandSize]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hBj := hB j (by omega)
      have one : 1 ≤ (n + 1) ^ j := Nat.one_le_pow _ _ (by omega)
      have hpos : B ≤ (n + 1) ^ j * (2 + n * (2 * a) + B) := by
        calc B ≤ 1 * (2 + n * (2 * a) + B) := by omega
          _ ≤ (n + 1) ^ j * (2 + n * (2 * a) + B) := Nat.mul_le_mul_right _ one
      have step : n * bandSize n s a j ≤ n * ((n + 1) ^ j * (2 + n * (2 * a) + B)) :=
        Nat.mul_le_mul_left _ ih'
      calc bandSize n s a (j + 1) = 2 * s + n * bandSize n s a j + n * (2 * (a + j + 1)) + 4 := rfl
        _ ≤ n * ((n + 1) ^ j * (2 + n * (2 * a) + B)) + (n + 1) ^ j * (2 + n * (2 * a) + B) := by
          omega
        _ = (n + 1) ^ (j + 1) * (2 + n * (2 * a) + B) := by ring
  have := claim w le_rfl
  calc bandSize n s a w ≤ (n + 1) ^ w * (2 + n * (2 * a) + B) := this
    _ = (n + 1) ^ w * (2 * s + 2 * n * (a + w) + 2 * n * a + 6) := by
      congr 1; simp only [B]; ring

/-! ## Jointly computed pseudo-complements (Jukna's Remark 1) and the all-deletions cost -/

/-- Multi-output NOT-free cost, in the convention of `NotBracket` (one marked wire per output):
some NOT-free fan-in-two circuit with at most `t` gates has, for every `i`, a wire carrying
`h i` on every input. -/
def MBudget (n m : ℕ) (h : Fin m → Rule n) (t : ℕ) : Prop :=
  ∃ (C : Circuit) (o : Fin m → ℕ), FanInTwo C ∧ NotBracket.notCount C ≤ 0 ∧ C.size ≤ t ∧
    ∀ i x, NotBracket.wireValue C (List.ofFn x) (o i) = h i x

private theorem wm__gh_jkivilin_dd6b4c89_3 : True := trivial

theorem mbudget_of_net {m : ℕ} {h : Fin m → Rule n} (q : Net n) (hc : q.cost = 0)
    (hh : ∀ i, q.has (ofFnRaw n) (h i)) : MBudget n m h q.gates.length := by
  choose o _ ev using hh
  refine ⟨⟨q.gates, 0⟩, o, fun g hg => q.fan g hg, ?_, le_rfl, fun i x => ev i x⟩
  have : NotBracket.notCount ⟨q.gates, 0⟩ = q.cost := rfl
  omega

/-- Copy a multi-output NOT-free circuit into a net: at most `t` new gates. -/
theorem copyMNet {m t : ℕ} {h : Fin m → Rule n} (hb : MBudget n m h t) (p : Net n)
    (zero : p.has (ofFnRaw n) (fun _ => false)) (one : p.has (ofFnRaw n) (fun _ => true)) :
    ∃ q, Grow (ofFnRaw n) p q t 0 ∧ ∀ i, q.has (ofFnRaw n) (h i) := by
  obtain ⟨E, o, Efan, Enot, Esize, Eev⟩ := hb
  obtain ⟨r, gr, hr⟩ := sim1 (ofFnRaw_width n) E.gates (notFree_ops Efan Enot) n
    (fun x => List.ofFn x) p (fun x => by simp) zero one (by
      intro v
      by_cases hv : v < n
      · exact has_congr (has_input p ⟨v, hv⟩) (fun x => (getD_ofFn_lt _ _ _ hv).symm)
      · exact has_congr zero (fun x => (getD_ofFn_ge _ _ _ (by omega)).symm))
  exact ⟨r, allowance gr Esize, fun i => has_congr (hr (o i)) (fun x => Eev i x)⟩

/-- **The ceiling step with jointly computed pseudo-complements** (Dunne's ceiling lemma with
Jukna's Remark 1): if one NOT-free circuit of size `t` computes a family `h` of
pseudo-complements for `band f a (w + 1)`, then `band f a (w + 1)` has a NOT-free circuit of size
`2 s + t + 2 n (a + w + 1) + 4`. -/
theorem ceilingStep_joint {k s t a w : ℕ} {f : Rule n} (hC : Budget f k s) (h : Fin n → Rule n)
    (hh : MBudget n n h t)
    (lo : ∀ i x, band f a (w + 1) (Function.update x i false) ≤ h i x)
    (hi : ∀ i x, h i x ≤ band f a (w + 1) (Function.update x i true)) :
    Budget (band f a (w + 1)) 0 (2 * s + t + n * (2 * (a + w + 1)) + 4) := by
  have width := ofFnRaw_width n
  obtain ⟨p1, g1, hth⟩ := thBank (a + w + 1) (base n) base_zero base_one
  have zero1 := g1.1 _ base_zero
  have one1 := g1.1 _ base_one
  obtain ⟨p2, g2, hcop⟩ := copyMNet hh p1 zero1 one1
  obtain ⟨C, Cfan, -, Csize, Cev⟩ := hC
  obtain ⟨p3, g3, h3⟩ := drNet Cfan h p2 (g2.1 _ zero1) (g2.1 _ one1) hcop
  obtain ⟨p4, g4, h4⟩ := binary width p3 _ _ h3 (g3.1 _ (g2.1 _ (hth a (by omega)))) true
  obtain ⟨p5, g5, h5⟩ := binary width p4 _ _ h4
    (g4.1 _ (g3.1 _ (g2.1 _ (hth (a + w + 1) le_rfl)))) false
  let Φ : Pt n → Pt n → Bool := fun x y => ((drFun C x y && th a x) || th (a + w + 1) x)
  have hΦ : ∀ x, Monotone (Φ x) :=
    fun x y y' hy => bor_le (band_le (drFun_mono C x hy) le_rfl) le_rfl
  have hrep : ∀ x, Φ x (fun i => !x i) = band f a (w + 1) x := by
    intro x
    simp only [Φ]
    rw [drFun_neg Cfan x, Cev x, ← band_split f a (w + 1) x, Nat.add_assoc]
  have key := pseudo (band f a (w + 1)) Φ hΦ hrep h lo hi
  have final : p5.has (ofFnRaw n) (band f a (w + 1)) := by
    refine has_congr h5 (fun x => ?_)
    rw [← key x]
    simp [Φ]
  have gall := chain (chain (chain (chain g1 g2) g3) g4) g5
  have hb := budget_of_net p5 (by simp [gall.2.2, base_cost]) final
  refine budget_mono hb ?_
  have len := gall.2.1
  rw [base_length] at len
  have : C.size ≤ s := Csize
  omega

/-- The `n` deletions of `band f a w`: input `i` set to `false`. `AD⁺` of the band is the least
`t` with `MBudget n n (deletions f a w) t`. -/
def deletions (f : Rule n) (a w : ℕ) : Fin n → Rule n :=
  fun i x => band f a w (Function.update x i false)

/-- **Target 2, the inequality.** For monotone `f` with a circuit of size `s` (any NOT gates):
`C⁺(band f a (w + 1)) ≤ 2 s + AD⁺(band f a w) + 2 n (a + w + 1) + 4`, where `AD⁺` is the
multi-output NOT-free cost of the `n` deletions. At `w = 1` this is the two-layer case. -/
theorem band_le_deletions {k s t : ℕ} {f : Rule n} (hf : Monotone f) (a w : ℕ)
    (hC : Budget f k s) (hd : MBudget n n (deletions f a w) t) :
    Budget (band f a (w + 1)) 0 (2 * s + t + n * (2 * (a + w + 1)) + 4) :=
  ceilingStep_joint hC (deletions f a w) hd (fun _ _ => band_succ_le f a w _)
    (fun i x => band_step_hi hf a w x i)

theorem band_or_th (f : Rule n) (a w : ℕ) (x : Pt n) :
    band f a w x = (band f a (w + 1) x || th (a + w) x) := by
  unfold band th
  by_cases h1 : weight x < a
  · simp [h1, show ¬ a + w ≤ weight x by omega]
  · by_cases h2 : a + w ≤ weight x
    · simp [h1, h2]
    · simp [h1, h2, show ¬ a + (w + 1) ≤ weight x by omega]

/-- **Target 2, a converse with loss `n`.** For any `f`: if `band f a (w + 1)` has a NOT-free
circuit of size `m`, the `n` deletions of `band f a w` are computed together by a NOT-free circuit
of size `2 + n (m + 2 n (a + w) + 3)` (one copy of each circuit per deletion, using
`band f a w = band f a (w + 1) ∨ Th_(a+w)`). -/
theorem deletions_le_band {m : ℕ} (f : Rule n) (a w : ℕ) (hb : Budget (band f a (w + 1)) 0 m) :
    MBudget n n (deletions f a w) (2 + n * (m + (2 + n * (2 * (a + w))) + 1)) := by
  have width := ofFnRaw_width n
  obtain ⟨p1, g1, hdel⟩ := batch (raw := ofFnRaw n) (base n) (List.finRange n) (deletions f a w)
    (m + (2 + n * (2 * (a + w))) + 1) 0 (by
      intro i _ q keep
      have zero := keep _ base_zero
      have one := keep _ base_one
      have hσ : ∀ j, q.has (ofFnRaw n) (fun x => Function.update x i false j) := by
        intro j
        by_cases hj : j = i
        · subst hj; exact has_congr zero (fun x => by simp)
        · exact has_congr (has_input q j) (fun x => by rw [Function.update_of_ne hj])
      obtain ⟨q1, gq1, h1⟩ := copyNet hb (fun x => Function.update x i false) q zero one hσ
      obtain ⟨q2, gq2, h2⟩ := copyNet (th_budget (a + w)) (fun x => Function.update x i false) q1
        (gq1.1 _ zero) (gq1.1 _ one) (fun j => gq1.1 _ (hσ j))
      obtain ⟨q3, gq3, h3⟩ := binary width q2 _ _ (gq2.1 _ h1) h2 false
      refine ⟨q3, chain (chain gq1 gq2) gq3, has_congr h3 (fun x => ?_)⟩
      simp [deletions, band_or_th f a w])
  have hm := mbudget_of_net p1 (by rw [g1.2.2, base_cost]; simp)
    (fun i => hdel i (List.mem_finRange _))
  obtain ⟨C, o, a1, a2, a3, a4⟩ := hm
  refine ⟨C, o, a1, a2, ?_, a4⟩
  have len := g1.2.1
  rw [base_length, List.length_finRange] at len
  omega

/-! ## A cheaper bank for (L2): the `n` threshold deletions from prefix and suffix counts -/

/-- `countBank` for every suffix `us.drop m` at once, at the same cost. -/
theorem countBankAll (width : ∀ x, (raw x).length = n) (K : ℕ) :
    ∀ (us : List (X → Bool)) (p : Net n), p.has raw (fun _ => false) →
      p.has raw (fun _ => true) → (∀ u ∈ us, p.has raw u) →
      ∃ q, Grow raw p q (us.length * (2 * K)) 0 ∧
        ∀ m k, k ≤ K → q.has raw (fun x => decide (k ≤ cnt (us.drop m) x)) := by
  intro us
  induction us with
  | nil =>
    intro p zero one _
    refine ⟨p, by simpa using start raw p, fun m k _ => ?_⟩
    cases k with
    | zero => exact has_congr one (fun x => by simp [cnt])
    | succ k => exact has_congr zero (fun x => by simp [cnt])
  | cons u us ih =>
    intro p zero one hus
    obtain ⟨q, gq, hq⟩ := ih p zero one (fun v hv => hus v (by simp [hv]))
    have hq0 : ∀ k, k ≤ K → q.has raw (fun x => decide (k ≤ cnt us x)) :=
      fun k hk => has_congr (hq 0 k hk) (fun x => by simp)
    have hu : q.has raw u := gq.1 _ (hus u (by simp))
    obtain ⟨r, gr, hr⟩ := batch (raw := raw) q (List.range K)
      (fun j x => decide (j + 1 ≤ cnt (u :: us) x)) 2 0 (by
        intro j hj q' keep
        have jK : j < K := List.mem_range.mp hj
        obtain ⟨v1, g1, h1⟩ := binary width q' _ _ (keep _ hu) (keep _ (hq0 j (by omega))) true
        obtain ⟨v2, g2, h2⟩ := binary width v1 _ _ (g1.1 _ (keep _ (hq0 (j + 1) (by omega)))) h1
          false
        refine ⟨v2, chain g1 g2, has_congr h2 (fun x => ?_)⟩
        rw [← cnt_cons_step u us j x]
        simp)
    refine ⟨r, ?_, fun m k hk => ?_⟩
    · have h := chain gq gr
      rw [List.length_range, Nat.mul_zero, Nat.add_zero] at h
      exact allowance h (le_of_eq (by simp only [List.length_cons]; ring))
    · cases m with
      | zero =>
        cases k with
        | zero => exact gr.1 _ (gq.1 _ (has_congr one (fun x => by simp)))
        | succ k => exact has_congr (hr k (List.mem_range.mpr (by omega))) (fun x => by simp)
      | succ m => exact gr.1 _ (has_congr (hq m k hk) (fun x => by simp))

/-- The input functions `x ↦ x j`, in order. -/
def inputs (n : ℕ) : List (Pt n → Bool) := List.ofFn (fun j : Fin n => fun y : Pt n => y j)

def vals (x : Pt n) : List ℕ := List.ofFn (fun j => (x j).toNat)

theorem inputs_map (x : Pt n) : (inputs n).map (fun u => (u x).toNat) = vals x := by
  simp only [inputs, vals, List.map_ofFn]
  rfl

theorem cnt_suffix (x : Pt n) (m : ℕ) : cnt ((inputs n).drop m) x = ((vals x).drop m).sum := by
  unfold cnt
  rw [List.map_drop, inputs_map]

theorem cnt_prefix (x : Pt n) (i : ℕ) (hi : i ≤ n) :
    cnt ((inputs n).reverse.drop (n - i)) x = ((vals x).take i).sum := by
  unfold cnt
  rw [List.map_drop, List.map_reverse, inputs_map, List.drop_reverse, List.sum_reverse]
  have : (vals x).length - (n - i) = i := by simp [vals]; omega
  rw [this]

theorem weight_del (x : Pt n) (i : Fin n) :
    weight (Function.update x i false) = ((vals x).take i).sum + ((vals x).drop (i + 1)).sum := by
  have h1 := weight_update x i false
  have h2 : weight x = (vals x).sum := by simp [weight, vals, List.sum_ofFn]
  have h3 := List.sum_take_add_sum_drop (vals x) i
  have hl : (i : ℕ) < (vals x).length := by simp [vals]
  have h4 : (vals x).drop i = (vals x)[(i : ℕ)] :: (vals x).drop (i + 1) :=
    List.drop_eq_getElem_cons hl
  have h5 : (vals x)[(i : ℕ)] = (x i).toNat := by simp [vals]
  rw [h4, List.sum_cons, h5] at h3
  simp at h1
  omega

theorem decide_le_add (a p q : ℕ) :
    decide (a ≤ p + q) = (List.range (a + 1)).any (fun k => decide (k ≤ p) && decide (a - k ≤ q)) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨min p a, by omega, by omega, by omega⟩
  · rintro ⟨k, _, h1, h2⟩
    omega

/-- The `n` threshold deletions `Th_a (x with x i := 0)` together: `6 n a + 2 n + 2` gates
(suffix counts, prefix counts, and `2 (a + 1)` gates per deletion). -/
theorem thDel_bank (a : ℕ) :
    MBudget n n (fun i x => th a (Function.update x i false))
      (2 + n * (2 * a) + n * (2 * a) + n * (2 * (a + 1))) := by
  have width := ofFnRaw_width n
  have hin : ∀ (p : Net n), ∀ u ∈ inputs n, p.has (ofFnRaw n) u := by
    intro p u hu
    rw [inputs, List.mem_ofFn] at hu
    obtain ⟨j, rfl⟩ := hu
    exact has_input p j
  obtain ⟨p1, g1, hs⟩ := countBankAll width a (inputs n) (base n) base_zero base_one (hin _)
  obtain ⟨p2, g2, hp⟩ := countBankAll width a (inputs n).reverse p1 (g1.1 _ base_zero)
    (g1.1 _ base_one) (fun u hu => hin p1 u (List.mem_reverse.mp hu))
  have zero2 := g2.1 _ (g1.1 _ base_zero)
  obtain ⟨p3, g3, hd⟩ := batch (raw := ofFnRaw n) p2 (List.finRange n)
    (fun i x => th a (Function.update x i false)) (2 * (a + 1)) 0 (by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp358/lean/SliceBank.lean · wm__gh_jkivilin_dd6b4c89_4
      intro i _ q keep
      obtain ⟨q1, gq1, hands⟩ := batch (raw := ofFnRaw n) q (List.range (a + 1))
        (fun k x => decide (k ≤ cnt ((inputs n).reverse.drop (n - i)) x) &&
          decide (a - k ≤ cnt ((inputs n).drop (i + 1)) x)) 1 0 (by
          intro k hk q' keep'
          have hk' : k ≤ a := by have := List.mem_range.mp hk; omega
          obtain ⟨r, gr, hr⟩ := binary width q' _ _ (keep' _ (keep _ (hp (n - i) k hk')))
            (keep' _ (keep _ (g2.1 _ (hs (i + 1) (a - k) (by omega))))) true
          exact ⟨r, gr, has_congr hr (fun x => by simp)⟩)
      obtain ⟨q2, gq2, hany⟩ := anyList width q1 (gq1.1 _ (keep _ zero2)) (List.range (a + 1)) _
        hands
      refine ⟨q2, ?_, has_congr hany (fun x => ?_)⟩
      · have h := chain gq1 gq2
        simp only [List.length_range, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at h
        exact allowance h (by omega)
      · rw [cnt_prefix x i (le_of_lt i.isLt), cnt_suffix]
        show _ = decide (a ≤ weight (Function.update x i false))
        rw [weight_del, decide_le_add])
  have hm := mbudget_of_net p3 (by simp [g3.2.2, g2.2.2, g1.2.2, base_cost])
    (fun i => hd i (List.mem_finRange _))
  obtain ⟨C, o, b1, b2, b3, b4⟩ := hm
  refine ⟨C, o, b1, b2, ?_, b4⟩
  have l1 := g1.2.1
  have l2 := g2.2.1
  have l3 := g3.2.1
  simp only [inputs, List.length_reverse, List.length_ofFn, List.length_finRange, base_length]
    at l1 l2 l3
  omega

/-- **(L2) with the cheaper bank**: `C⁺(band f a 1) ≤ 2 s + 8 n a + 4 n + 6`. -/
theorem berkowitz_slice' {k s : ℕ} (f : Rule n) (a : ℕ) (hC : Budget f k s) :
    Budget (band f a 1) 0 (2 * s + (8 * n * a + 4 * n + 6)) := by
  have h := ceilingStep_joint (a := a) (w := 0) hC _ (thDel_bank a) (slice_lo f a) (slice_hi f a)
  refine budget_mono (by simpa using h) ?_
  ring_nf
  omega

/-! ## The two-layer band from the two slices (the closed row asked for on 2e45c5225a30) -/

theorem budget_of_net_cost {F : Rule n} {c : ℕ} (q : Net n) (hc : q.cost = c)
    (hF : q.has (ofFnRaw n) F) : Budget F c q.gates.length := by
  obtain ⟨i, _, ev⟩ := hF
  refine ⟨⟨q.gates, i⟩, fun g hg => q.fan g hg, ?_, le_rfl, fun x => ev x⟩
  have : NotBracket.notCount ⟨q.gates, i⟩ = q.cost := rfl
  omega

private theorem wm__gh_jkivilin_dd6b4c89_4 : True := trivial

theorem band_band (f : Rule n) (a w w' : ℕ) (h : w ≤ w') : band (band f a w') a w = band f a w := by
  funext x
  unfold band
  by_cases h1 : weight x < a
  · simp [h1]
  · by_cases h2 : a + w ≤ weight x
    · simp [h1, h2]
    · simp [h1, h2, show ¬ a + w' ≤ weight x by omega]

theorem band_monotone {f : Rule n} (hf : Monotone f) (a w : ℕ) : Monotone (band f a w) := by
  intro x y hxy
  have wt : weight x ≤ weight y := by
    apply Finset.sum_le_sum
    intro i _
    have := hxy i
    cases hx : x i <;> cases hy : y i <;> simp_all
    exact Bool.noConfusion (Bool.le_iff_imp.mp this rfl)
  have v := hf hxy
  unfold band
  split_ifs <;> first | exact Bool.false_le _ | exact Bool.le_true _ | exact v | omega

/-- One NOT gate suffices for the two-layer band given its two slices:
`band f a 2 = (band f a 1 ∧ ¬Th_(a+1)) ∨ band f (a + 1) 1`. -/
theorem band2_oneNot {ta tb : ℕ} (f : Rule n) (a : ℕ) (ha : Budget (band f a 1) 0 ta)
    (hb : Budget (band f (a + 1) 1) 0 tb) :
    Budget (band f a 2) 1 (ta + tb + n * (2 * (a + 1)) + 5) := by
  have width := ofFnRaw_width n
  obtain ⟨p1, g1, hth⟩ := thBank (a + 1) (base n) base_zero base_one
  have zero1 := g1.1 _ base_zero
  have one1 := g1.1 _ base_one
  obtain ⟨p2, g2, h2⟩ := copyNet ha id p1 zero1 one1 (fun j => has_input p1 j)
  obtain ⟨p3, g3, h3⟩ := copyNet hb id p2 (g2.1 _ zero1) (g2.1 _ one1) (fun j => has_input p2 j)
  obtain ⟨p4, g4, h4⟩ := invert width p3 _ (g3.1 _ (g2.1 _ (hth (a + 1) le_rfl)))
  obtain ⟨p5, g5, h5⟩ := binary width p4 _ _ (g4.1 _ (g3.1 _ h2)) h4 true
  obtain ⟨p6, g6, h6⟩ := binary width p5 _ _ h5 (g5.1 _ (g4.1 _ h3)) false
  have final : p6.has (ofFnRaw n) (band f a 2) := by
    refine has_congr h6 (fun x => ?_)
    simp only [id, ite_true, Bool.false_eq_true, ite_false]
    unfold band th
    by_cases h1 : weight x < a
    · simp [h1, show weight x < a + 1 by omega, show ¬ a + 1 ≤ weight x by omega]
    · by_cases h2 : weight x = a
      · simp [h2]
      · by_cases h3 : weight x = a + 1
        · simp [h3]
        · simp [h1, show a + 1 ≤ weight x by omega, show ¬ weight x < a + 1 by omega,
            show a + 2 ≤ weight x by omega]
  have gall := chain (chain (chain (chain (chain g1 g2) g3) g4) g5) g6
  have hb' := budget_of_net_cost (c := 1) p6 (by simp [gall.2.2, base_cost]) final
  refine budget_mono hb' ?_
  have len := gall.2.1
  rw [base_length] at len
  omega

/-- **The two-layer band in terms of its two slices.** For monotone `f`: if the slices
`band f a 1` and `band f (a + 1) 1` have NOT-free circuits of sizes `ta` and `tb`, then `band f a 2`
has a NOT-free circuit of size `(n + 2) ta + 2 tb + 6 n a + 8 n + 14`. Proof: the one-NOT circuit of
`band2_oneNot`, then the ceiling step with the `n` deletions of `band f a 1` (one copy each). -/
theorem band2_of_slices {ta tb : ℕ} {f : Rule n} (hf : Monotone f) (a : ℕ)
    (ha : Budget (band f a 1) 0 ta) (hb : Budget (band f (a + 1) 1) 0 tb) :
    Budget (band f a 2) 0 ((n + 2) * ta + 2 * tb + 6 * n * a + 8 * n + 14) := by
  have hg := band2_oneNot f a ha hb
  have hG : Budget (band (band f a 2) a 1) 0 ta := by rw [band_band f a 1 2 (by omega)]; exact ha
  have h := ceilingStep (f := band f a 2) (a := a) (w := 1) hg (band (band f a 2) a 1) hG
    (fun _ _ => band_succ_le _ a 1 _) (fun i x => band_step_hi (band_monotone hf a 2) a 1 x i)
  rw [band_band f a 2 2 le_rfl] at h
  refine budget_mono h ?_
  ring_nf
  omega

/-! ## Discharging the slice and majority hypotheses of L3406 -/

/-- The slice bound at the top weight bounds every slice `j ≤ n`. -/
theorem slices_le {k s : ℕ} (f : Rule n) (hC : Budget f k s) :
    ∀ j, j ≤ n → Budget (band f j 1) 0 (2 * s + (8 * n * n + 4 * n + 6)) := by
  intro j hj
  refine budget_mono (berkowitz_slice' f j hC) ?_
  have : 8 * n * j ≤ 8 * n * n := Nat.mul_le_mul_left _ hj
  omega

/-- `NotProfileWeightBand.majorityDrop` (hub `L3406`) with its two cost hypotheses discharged:
the slices by `berkowitz_slice'` from any circuit for `f`, the majority by the threshold bank.
Only the general circuit for `f` and the monotone hardness of `f` remain as hypotheses. -/
theorem majorityDrop_of_circuit (n d q k s : ℕ) (f : Rule n) (width : 2 ^ d = n + 1)
    (hf : Monotone f) (hC : Budget f k s)
    (hard : ¬ Budget f 0 (cap n (2 + (n + (n + 1)) * (2 * (n + 1))) q
      (2 * s + (8 * n * n + 4 * n + 6)) d)) :
    Witness n (2 + (n + (n + 1)) * (2 * (n + 1))) q :=
  majorityDrop n d _ q _ f width hf (th_budget (n := n + (n + 1)) (n + 1)) (slices_le f hC) hard

end SP358

#print axioms SP358.pseudo
#print axioms SP358.dunne_replace
#print axioms SP358.majorityDrop_of_circuit
#print axioms SP358.ceilingStep_joint
#print axioms SP358.band_le_deletions
#print axioms SP358.deletions_le_band
#print axioms SP358.ceilingStep
#print axioms SP358.berkowitz_slice
#print axioms SP358.kardes_band
#print axioms SP358.bandSize_le
#print axioms SP358.berkowitz_slice'
#print axioms SP358.thDel_bank
#print axioms SP358.band2_oneNot
#print axioms SP358.band2_of_slices

-- End of pathfinding/sp358/lean/SliceBank.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_dd6b4c89
