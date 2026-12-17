import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.GetD
import Mathlib.Tactic
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.MetaComplexity

/-
  pathfinding/sp348/lean/NegCircuit.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_bc999247.
-/

/-!
# Markov's bound for the hub's circuits

`SP348n.circuit_drops_lt`: a circuit of the house type `PEqualNP.CircuitLowerBounds.Circuit` whose
gates are AND, OR and NOT (any fan-in), with `r` NOT gates, drops from `true` to `false` fewer than
`2 ^ r` times along any monotone sequence of inputs. The first part of the file is the abstract
bound (`NegComp`, `decreases_lt`); the second part shows that such a circuit is in `NegComp r`, by
cutting at the first NOT gate and replacing it by a constant gate.
-/

open PEqualNP.CircuitLowerBounds

namespace SP348n

section abstract

variable {α : Type*} [Preorder α]

def NegComp : ℕ → (α → Bool) → Prop
  | 0, f => Monotone f
  | r + 1, f => ∃ g : α → Bool, Monotone g ∧ ∃ F : Bool → α → Bool,
      (∀ b, NegComp r (F b)) ∧ ∀ x, f x = F (!g x) x

/-- The positions in `[a, b)` where `f` drops along the sequence `c`. -/
def drops (f : α → Bool) (c : ℕ → α) (a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter (fun i => f (c i) = true ∧ f (c (i + 1)) = false)

omit [Preorder α] in
theorem drops_subset_of_eq {f f' : α → Bool} {c : ℕ → α} {a b a' b' : ℕ}
    (hab : ∀ i, a ≤ i → i < b → a' ≤ i ∧ i < b')
    (h : ∀ i, a ≤ i → i ≤ b → f (c i) = f' (c i)) :
    drops f c a b ⊆ drops f' c a' b' := by
  intro i hi
  simp only [drops, Finset.mem_filter, Finset.mem_Ico] at hi ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hi
  refine ⟨hab i h1 h2, ?_, ?_⟩
  · rw [← h i h1 (by omega)]; exact h3
  · rw [← h (i + 1) (by omega) (by omega)]; exact h4

theorem decreases_lt : ∀ (r : ℕ) (f : α → Bool), NegComp r f →
    ∀ (c : ℕ → α), Monotone c → ∀ a b : ℕ, (drops f c a b).card < 2 ^ r := by
  intro r
  induction r with
  | zero =>
    intro f hf c hc a b
    have : drops f c a b = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      simp only [drops, Finset.mem_filter, Finset.mem_Ico] at hi
      have hm : f (c i) ≤ f (c (i + 1)) := hf (hc (Nat.le_succ i))
      rw [hi.2.1, hi.2.2] at hm
      exact absurd hm (by decide)
    simp [this]
  | succ r ih =>
    intro f hf c hc a b
    obtain ⟨g, hg, F, hF, hfF⟩ := hf
    have hgc : Monotone (fun i => g (c i)) := fun i j hij => hg (hc hij)
    have up : ∀ i j, i ≤ j → g (c i) = true → g (c j) = true := by
      intro i j hij h
      have := hgc hij
      simp only [h] at this
      exact Bool.eq_true_of_true_le this
    by_cases hex : ∃ i, g (c i) = true
    · classical
      let T := Nat.find hex
      have hT : g (c T) = true := Nat.find_spec hex
      have hlt : ∀ i, i < T → g (c i) = false := by
        intro i hi
        have := Nat.find_min hex hi
        simpa using this
      have hge : ∀ i, T ≤ i → g (c i) = true := fun i hi => up T i hi hT
      have h1 := ih (F true) (hF true) c hc a (T - 1)
      have h2 := ih (F false) (hF false) c hc T b
      have hsub : drops f c a b ⊆
          drops (F true) c a (T - 1) ∪ ({T - 1} ∪ drops (F false) c (max a T) b) := by
        intro i hi
        have hi' := hi
        simp only [drops, Finset.mem_filter, Finset.mem_Ico] at hi'
        obtain ⟨⟨hai, hib⟩, h3, h4⟩ := hi'
        simp only [Finset.mem_union, Finset.mem_singleton]
        rcases Nat.lt_trichotomy (i + 1) T with h | h | h
        · left
          simp only [drops, Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨hai, by omega⟩, ?_, ?_⟩
          · have := hfF (c i); rw [hlt i (by omega)] at this; simpa [this] using h3
          · have := hfF (c (i + 1)); rw [hlt (i + 1) h] at this; simpa [this] using h4
        · right; left; omega
        · right; right
          simp only [drops, Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, hib⟩, ?_, ?_⟩
          · have := hfF (c i); rw [hge i (by omega)] at this; simpa [this] using h3
          · have := hfF (c (i + 1)); rw [hge (i + 1) (by omega)] at this; simpa [this] using h4
      have h2' : (drops (F false) c (max a T) b).card < 2 ^ r :=
        ih (F false) (hF false) c hc (max a T) b
      have hcard := Finset.card_le_card hsub
      have hu1 := Finset.card_union_le (drops (F true) c a (T - 1))
        ({T - 1} ∪ drops (F false) c (max a T) b)
      have hu2 := Finset.card_union_le ({T - 1} : Finset ℕ) (drops (F false) c (max a T) b)
      have hs : ({T - 1} : Finset ℕ).card = 1 := Finset.card_singleton _
      have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega
    · have hall : ∀ i, g (c i) = false := by
        intro i
        by_contra h
        exact hex ⟨i, by simpa using h⟩
      have hsub : drops f c a b ⊆ drops (F true) c a b := by
        apply drops_subset_of_eq (fun i h1 h2 => ⟨h1, h2⟩)
        intro i _ _
        have := hfF (c i); rw [hall i] at this; simpa using this
      have h1 := ih (F true) (hF true) c hc a b
      have hcard := Finset.card_le_card hsub
      have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega


end abstract

/-! ## Circuits -/

def isNot : GateOp → Bool
  | GateOp.not => true
  | _ => false

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

theorem wires_eq_run (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem run_append (gs1 gs2 : List Gate) (w : List Bool) :
    run (gs1 ++ gs2) w = run gs2 (run gs1 w) := by
  simp [run, List.foldl_append]

theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (step w g) := rfl

/-- Pointwise order on wire lists of equal length. -/
def LE (w w' : List Bool) : Prop :=
  w.length = w'.length ∧ ∀ i, w.getD i false = true → w'.getD i false = true

theorem eval_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) {w w' : List Bool}
    (h : LE w w') :
    g.op.eval (g.inputs.map fun i => w.getD i false) = true →
    g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
  rcases hg with hg | hg
  · rw [hg]
    simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    intro hall i hi
    exact h.2 i (hall i hi)
  · rw [hg]
    simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    rintro ⟨i, hi, hv⟩
    exact ⟨i, hi, h.2 i hv⟩

theorem step_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) {w w' : List Bool}
    (h : LE w w') : LE (step w g) (step w' g) := by
  refine ⟨by simp [step, h.1], ?_⟩
  intro i hi
  simp only [step] at hi ⊢
  rcases Nat.lt_or_ge i w.length with hlt | hge
  · rw [List.getD_append _ _ _ _ hlt] at hi
    rw [List.getD_append _ _ _ _ (by rw [← h.1]; exact hlt)]
    exact h.2 i hi
  · rw [List.getD_append_right _ _ _ _ hge] at hi
    rw [List.getD_append_right _ _ _ _ (by rw [← h.1]; exact hge)]
    rw [← h.1]
    rcases Nat.eq_zero_or_pos (i - w.length) with h0 | hpos
    · rw [h0] at hi ⊢
      simp only [List.getD_cons_zero] at hi ⊢
      exact eval_mono g hg h hi
    · obtain ⟨k, hk⟩ : ∃ k, i - w.length = k + 1 := ⟨i - w.length - 1, by omega⟩
      rw [hk] at hi
      simp at hi

theorem run_mono : ∀ (gs : List Gate), (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ {w w' : List Bool}, LE w w' → LE (run gs w) (run gs w')
  | [], _, _, _, h => h
  | g :: gs, hgs, _, _, h => by
    rw [run_cons, run_cons]
    exact run_mono gs (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
      (step_mono g (hgs g (List.mem_cons_self)) h)

theorem le_ofFn {n : ℕ} {x y : Fin n → Bool} (h : x ≤ y) : LE (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, ?_⟩
  intro i hi
  by_cases hin : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hin)] at hi ⊢
    simp only [List.getElem_ofFn] at hi ⊢
    have := h ⟨i, hin⟩
    rw [hi] at this
    exact Bool.eq_true_of_true_le this
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hin)] at hi
    exact absurd hi (by decide)

/-- A constant gate: AND of nothing is `true`, OR of nothing is `false`. -/
def constGate (b : Bool) : Gate := ⟨if b then GateOp.and else GateOp.or, []⟩

theorem step_constGate (w : List Bool) (b : Bool) : step w (constGate b) = w ++ [b] := by
  cases b <;> simp [step, constGate, GateOp.eval]

theorem split_first_not : ∀ (gs : List Gate), 0 < gs.countP (fun g => isNot g.op) →
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g.op = true ∧ (∀ h ∈ gs1, isNot h.op = false)
  | [], h => by simp at h
  | g :: gs, h => by
    by_cases hg : isNot g.op = true
    · exact ⟨[], g, gs, rfl, hg, by simp⟩
    · have hg' : isNot g.op = false := by simpa using hg
      have : 0 < gs.countP (fun g => isNot g.op) := by
        rw [List.countP_cons_of_neg (by simpa using hg')] at h
        exact h
      obtain ⟨gs1, g0, gs2, e, h1, h2⟩ := split_first_not gs this
      refine ⟨g :: gs1, g0, gs2, by rw [e]; rfl, h1, ?_⟩
      intro h' hh
      rcases List.mem_cons.mp hh with rfl | hh
      · exact hg'
      · exact h2 h' hh

theorem negComp_run (n : ℕ) : ∀ (r : ℕ) (gs : List Gate),
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
    gs.countP (fun g => isNot g.op) = r → ∀ out : ℕ,
    NegComp r (fun x : Fin n → Bool => (run gs (List.ofFn x)).getD out false) := by
  intro r
  induction r with
  | zero =>
    intro gs hop hcount out x y hxy
    have hmono : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
      intro g hg
      rcases hop g hg with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have : 0 < gs.countP (fun g => isNot g.op) :=
          List.countP_pos_iff.mpr ⟨g, hg, by simp [h, isNot]⟩
        omega
    have := (run_mono gs hmono (le_ofFn hxy)).2 out
    exact Bool.le_iff_imp.mpr this
  | succ r ih =>
    intro gs hop hcount out
    obtain ⟨gs1, g, gs2, e, hg, hgs1⟩ := split_first_not gs (by omega)
    have hgnot : g.op = GateOp.not := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp348/lean/NegCircuit.lean · wm__gh_jkivilin_bc999247_1
      rcases hop g (by rw [e]; simp) with h | h | h
      · rw [h] at hg; simp [isNot] at hg
      · rw [h] at hg; simp [isNot] at hg
      · exact h
    have hmono1 : ∀ h ∈ gs1, h.op = GateOp.and ∨ h.op = GateOp.or := by
      intro h hh
      rcases hop h (by rw [e]; simp [hh]) with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · have := hgs1 h hh; rw [h'] at this; simp [isNot] at this
    -- the input of the first NOT gate
    let gin : (Fin n → Bool) → Bool := fun x =>
      (g.inputs.map fun i => (run gs1 (List.ofFn x)).getD i false).headD false
    let F : Bool → (Fin n → Bool) → Bool := fun b x =>
      (run (gs1 ++ constGate b :: gs2) (List.ofFn x)).getD out false
    refine ⟨gin, ?_, F, ?_, ?_⟩
    · intro x y hxy
      apply Bool.le_iff_imp.mpr
      have hle := run_mono gs1 hmono1 (le_ofFn hxy)
      simp only [gin]
      cases hi : g.inputs with
      | nil => simp
      | cons i rest =>
        simp only [List.map_cons, List.headD_cons]
        exact hle.2 i
    · intro b
      apply ih
      · intro h hh
        rcases List.mem_append.mp hh with h1 | h1
        · exact hop h (by rw [e]; simp [h1])
        · rcases List.mem_cons.mp h1 with rfl | h2
          · cases b <;> simp [constGate]
          · exact hop h (by rw [e]; simp [h2])
      · have h1 : gs1.countP (fun g => isNot g.op) = 0 :=
          List.countP_eq_zero.mpr (fun h hh => by simpa using hgs1 h hh)
        rw [e, List.countP_append, List.countP_cons_of_pos (by simpa using hg), h1] at hcount
        rw [List.countP_append, List.countP_cons_of_neg (by cases b <;> simp [constGate, isNot]), h1]
        omega
    · intro x
      simp only [F, gin]
      rw [e, run_append, run_append, run_cons, run_cons, step_constGate]
      congr 2
      simp [step, hgnot, GateOp.eval]

/-- Markov's bound for the house circuits: with `r` NOT gates, fewer than `2 ^ r` drops along any
monotone sequence of inputs. -/
theorem circuit_drops_lt (n : ℕ) (C : Circuit)
    (hop : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (c : ℕ → Fin n → Bool) (hc : Monotone c) (a b : ℕ) :
    (drops (fun x : Fin n → Bool => C.eval (List.ofFn x)) c a b).card <
      2 ^ C.gates.countP (fun g => isNot g.op) :=
  decreases_lt _ _ (negComp_run n _ C.gates hop rfl C.output) c hc a b

/-! ## The same bound in the vocabulary of the hub's NOT-gate line -/

attribute [local instance] PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq in
theorem countP_isNot_eq_notCount (C : Circuit) :
    C.gates.countP (fun g => isNot g.op) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount
  rw [List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro g _
  cases h : g.op <;> simp [isNot]

/-- Markov's bound with `NotBracket.notCount` and `MetaComplexity.FanInTwo`. -/
theorem fanInTwo_drops_lt (n : ℕ) (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C)
    (c : ℕ → Fin n → Bool) (hc : Monotone c) (a b : ℕ) :
    (drops (fun x : Fin n → Bool => C.eval (List.ofFn x)) c a b).card <
      2 ^ PEqualNP.NotBracket.notCount C := by
  rw [← countP_isNot_eq_notCount]
  refine circuit_drops_lt n C ?_ c hc a b
  intro g hg
  have := (fan g hg).1
  simpa [Set.mem_insert_iff] using this

end SP348n

#print axioms SP348n.circuit_drops_lt
#print axioms SP348n.fanInTwo_drops_lt

-- End of pathfinding/sp348/lean/NegCircuit.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_bc999247
