import Mathlib
import PEqualNP.Defs.UniformTemplate

/-
  template-rules/lean/needs_not_and_order.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_c7a04c3b.
-/

/-! The circuit definitions of Defs/CircuitLowerBounds.lean, restated. -/

namespace NBCircuits

/-- The operation of a gate. -/
inductive GateOp where
  /-- AND of all inputs (`true` on no inputs). -/
  | and
  /-- OR of all inputs (`false` on no inputs). -/
  | or
  /-- NOT of the first input. Further inputs are ignored; on no inputs it is `true`. -/
  | not
  /-- MOD `m`: `true` exactly when the number of true inputs is divisible by `m`. -/
  | mod (m : ℕ)
  /-- MAJORITY: `true` exactly when at least half of the inputs are true. -/
  | maj

/-- The value of a gate operation on the list of its input values. -/
def GateOp.eval : GateOp → List Bool → Bool
  | GateOp.and, l => l.all id
  | GateOp.or, l => l.any id
  | GateOp.not, l => !(l.headD false)
  | GateOp.mod m, l => decide (l.count true % m = 0)
  | GateOp.maj, l => decide (l.length ≤ 2 * l.count true)

/-- A gate: an operation and the wires it reads, in order, repetitions allowed. -/
structure Gate where
  /-- The operation. -/
  op : GateOp
  /-- The indices of the wires it reads. -/
  inputs : List ℕ

/-- A circuit: its gates in evaluation order and the index of its output wire. -/
structure Circuit where
  /-- The gates. Gate number `j` (from `0`) produces wire `(input length) + j`. -/
  gates : List Gate
  /-- The index of the output wire. -/
  output : ℕ

/-- The values of all wires of `C` on input `x`: the bits of `x`, then one value per gate. -/
def Circuit.wires (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

/-- The value of `C` on input `x`: the value of its output wire (`false` if there is none). -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wires x).getD C.output false

/-- The size of a circuit: its number of gates. Input wires are not counted. -/
def Circuit.size (C : Circuit) : ℕ :=
  C.gates.length

end NBCircuits

/-! The monotone floor, pasted from the merged file Outside/L_clb_470.lean (lines 7 to 2018; that file credits
L_clb_241, L_clb_238, L_clb_473, L_clb_474, L_clb_476), with the namespace renamed and the two predicates
`Monotone2`, `FanInTwo` of `Defs/MetaComplexity*.lean` restated here. -/

namespace MustNegate

open NBCircuits

def Monotone2 (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def FanInTwo (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end MustNegate

namespace MustNegate.Floor.Halve

open NBCircuits MustNegate

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem len_foldl : ∀ (gs : List Gate) (w : List Bool), (gs.foldl stp w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, len_foldl gs]; simp [stp]; omega

theorem getD_snoc_lt (w : List Bool) (v : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_foldl_lt : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stp w).getD i false = w.getD i false
  | [], w, i, _ => rfl
  | g :: gs, w, i, h => by
    rw [List.foldl_cons, getD_foldl_lt gs (stp w g) i (by simp [stp]; omega)]
    exact getD_snoc_lt _ _ _ h

def MonoGate (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

def LeW (w1 w2 : List Bool) : Prop := ∀ i, w1.getD i false = true → w2.getD i false = true

theorem eval_mono (g : Gate) (hg : MonoGate g) (w1 w2 : List Bool) (h : LeW w1 w2) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) = true →
    g.op.eval (g.inputs.map fun i => w2.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_eq_true, List.mem_map]
    rintro H b ⟨i, hi, rfl⟩
    have := H _ ⟨i, hi, rfl⟩
    simpa using h i (by simpa using this)
  · simp only [List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simpa using h i (by simpa using hb)⟩

theorem foldl_mono : ∀ (gs : List Gate), (∀ g ∈ gs, MonoGate g) → ∀ (w1 w2 : List Bool),
    w1.length = w2.length → LeW w1 w2 → LeW (gs.foldl stp w1) (gs.foldl stp w2)
  | [], _, w1, w2, _, h => h
  | g :: gs, hm, w1, w2, hl, h => by
    simp only [List.foldl_cons]
    apply foldl_mono gs (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [stp, hl])
    intro i hi
    simp only [stp] at hi ⊢
    rcases lt_trichotomy i w1.length with h1 | h1 | h1
    · rw [getD_snoc_lt _ _ _ h1] at hi; rw [getD_snoc_lt _ _ _ (hl ▸ h1)]; exact h i hi
    · subst h1; rw [getD_snoc_eq] at hi; rw [hl, getD_snoc_eq]
      exact eval_mono g (hm g (List.mem_cons_self ..)) w1 w2 h hi
    · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem leW_ofFn (n : ℕ) (x y : Fin n → Bool) (h : ∀ i : Fin n, x i = true → y i = true) :
    LeW (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hin : i < n
  · simp [List.getD_eq_getElem?_getD, hin] at hi ⊢
    exact h ⟨i, hin⟩ hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem foldl_replace (pre post : List Gate) (g g' : Gate) (w : List Bool)
    (h : g'.op.eval (g'.inputs.map fun i => (pre.foldl stp w).getD i false) =
      g.op.eval (g.inputs.map fun i => (pre.foldl stp w).getD i false)) :
    (pre ++ g' :: post).foldl stp w = (pre ++ g :: post).foldl stp w := by
  simp only [List.foldl_append, List.foldl_cons, stp, h]

theorem exists_first {α : Type*} (p : α → Prop) [DecidablePred p] : ∀ (l : List α), (∃ a ∈ l, p a) →
    ∃ pre a post, l = pre ++ a :: post ∧ p a ∧ ∀ b ∈ pre, ¬ p b
  | [], ⟨a, ha, _⟩ => by simp at ha
  | c :: l, ⟨a, ha, hpa⟩ => by
    by_cases hc : p c
    · exact ⟨[], c, l, rfl, hc, by simp⟩
    · have : ∃ a ∈ l, p a := by
        rcases List.mem_cons.1 ha with rfl | h
        · exact absurd hpa hc
        · exact ⟨a, h, hpa⟩
      obtain ⟨pre, b, post, rfl, hb, hpre⟩ := exists_first p l this
      refine ⟨c :: pre, b, post, rfl, hb, ?_⟩
      intro d hd
      rcases List.mem_cons.1 hd with rfl | h
      · exact hc
      · exact hpre d h

def notCount (C : Circuit) : ℕ := (C.gates.filter (fun g => g.op.eval [true] = false)).length

def LeF {n : ℕ} (x y : Fin n → Bool) : Prop := ∀ i : Fin n, x i = true → y i = true

theorem not_val (g : Gate) (hg : g.op = GateOp.not) (W : List Bool) :
    g.op.eval (g.inputs.map fun i => W.getD i false) = !(W.getD (g.inputs.headD W.length) false) := by
  rw [hg]; simp only [GateOp.eval]
  cases g.inputs with
  | nil => simp
  | cons i l => simp

theorem split (n : ℕ) (C : Circuit) (hC : FanInTwo C) (hc : 0 < notCount C) :
    ∃ (Bv : (Fin n → Bool) → Bool) (C0 D : Circuit),
      (∀ x y : Fin n → Bool, LeF x y → Bv x = true → Bv y = true) ∧
      FanInTwo C0 ∧ C0.size = C.size ∧ notCount C0 + 1 = notCount C ∧
      (∀ x, Bv x = true → C0.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      FanInTwo D ∧ D.size = C.size + 1 ∧ notCount D + 1 = notCount C ∧
      (∀ x, Bv x = false → D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      (∀ x, Bv x = true → D.eval (List.ofFn x) = true) := by
  classical
  have hex : ∃ g ∈ C.gates, g.op = GateOp.not := by
    unfold notCount at hc
    obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos hc
    rw [List.mem_filter] at hg
    refine ⟨g, hg.1, ?_⟩
    rcases hC g hg.1 with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h | h <;> simp [h, GateOp.eval] at hg ⊢
  obtain ⟨pre, g, post, hgs, hgn, hpre⟩ := exists_first (fun g : Gate => g.op = GateOp.not) _ hex
  have hpreM : ∀ b ∈ pre, MonoGate b := by
    intro b hb
    rcases hC b (by rw [hgs]; simp [hb]) with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have := hpre b hb
    unfold MonoGate; tauto
  let m := n + pre.length
  let k := g.inputs.headD m
  let W : (Fin n → Bool) → List Bool := fun x => pre.foldl stp (List.ofFn x)
  have hWl : ∀ x, (W x).length = m := by intro x; simp [W, m, len_foldl]
  let Bv : (Fin n → Bool) → Bool := fun x => (W x).getD k false
  let g0 : Gate := ⟨GateOp.or, []⟩
  let g1 : Gate := ⟨GateOp.and, []⟩
  let C0 : Circuit := ⟨pre ++ g0 :: post, C.output⟩
  let C1 : Circuit := ⟨pre ++ g1 :: post, C.output⟩
  let gor : Gate := ⟨GateOp.or, (if k < m then [k] else []) ++ [C.output]⟩
  let D : Circuit := ⟨C1.gates ++ [gor], n + C.size⟩
  have hnv : ∀ x, g.op.eval (g.inputs.map fun i => (W x).getD i false) = !(Bv x) := by
    intro x; rw [not_val g hgn, hWl]
  have hcount : notCount C = notCount C0 + 1 := by
    simp [notCount, C0, g0, hgs, List.filter_append, List.filter_cons, hgn, GateOp.eval]; omega
  have hcount1 : notCount D = notCount C0 := by
    simp [notCount, C0, g0, D, C1, g1, gor, List.filter_append, List.filter_cons, GateOp.eval]
  have hC0w : ∀ x, Bv x = true → C0.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g0, GateOp.eval]
  have hC1w : ∀ x, Bv x = false → C1.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g1, GateOp.eval]
  have hC1l : ∀ x : Fin n → Bool, (C1.wires (List.ofFn x)).length = n + C.size := by
    intro x; rw [wires_eq, len_foldl]; simp [C1, Circuit.size, hgs]
  have hDe : ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (Bv x || C1.eval (List.ofFn x)) := by
    intro x
    have hpref : k < m → (C1.wires (List.ofFn x)).getD k false = Bv x := by
      intro hk
      rw [wires_eq]
      simp only [C1, List.foldl_append]
      exact getD_foldl_lt _ _ _ (by rw [hWl]; exact hk)
    have hB : ¬ k < m → Bv x = false := fun hk => getD_ge _ _ (by rw [hWl]; omega)
    unfold Circuit.eval
    rw [wires_eq]
    simp only [D, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← wires_eq]
    have := getD_snoc_eq (C1.wires (List.ofFn x))
      (gor.op.eval (gor.inputs.map fun i => (C1.wires (List.ofFn x)).getD i false))
    rw [hC1l] at this
    simp only [stp]
    rw [this]
    simp only [gor, GateOp.eval]
    by_cases hk : k < m
    · simp only [hk, ite_true, List.singleton_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_1
      rw [hpref hk]
    · simp only [hk, ite_false, List.nil_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hB hk]; rfl
  refine ⟨Bv, C0, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hx
    exact foldl_mono pre hpreM _ _ (by simp) (leW_ofFn n x y hxy) k hx
  · intro b hb
    simp only [C0, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g0]
    · exact hC b (by rw [hgs]; simp [hb])
  · simp [C0, Circuit.size, hgs]
  · omega
  · intro x hx; unfold Circuit.eval; rw [hC0w x hx]
  · intro b hb
    simp only [D, C1, List.mem_append, List.mem_cons, List.mem_singleton] at hb
    rcases hb with (hb | rfl | hb) | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g1]
    · exact hC b (by rw [hgs]; simp [hb])
    · simp at hb; subst hb
      refine ⟨by simp [gor], ?_⟩
      simp only [gor, List.length_append]; split_ifs <;> simp
  · simp [D, C1, Circuit.size, hgs]; omega
  · omega
  · intro x hx; rw [hDe, hx]; unfold Circuit.eval; rw [hC1w x hx]; rfl
  · intro x hx; rw [hDe, hx]; rfl

private theorem wm__gh_jkivilin_c7a04c3b_1 : True := trivial

theorem mono2_of (C : Circuit) (hC : FanInTwo C) (h0 : notCount C = 0) : Monotone2 C := by
  intro g hg
  refine ⟨?_, (hC g hg).2⟩
  have hop := (hC g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    unfold notCount at h0
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
    exact h0 g hg (by simp [h, GateOp.eval])


end MustNegate.Floor.Halve

namespace MustNegate.Floor.Graph

open NBCircuits MustNegate

def row (n : ℕ) : ℕ := n * (n - 1) / 2

theorem row_mono : Monotone row := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem row_succ (n : ℕ) : row (n + 1) = row n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold row
    rw [show n.succ + 1 - 1 = n.succ by omega, Nat.succ_sub_one]
    change ((n + 1 + 1) * (n + 1)) / 2 = ((n + 1) * n) / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring]
    omega

def edge {n : ℕ} (a b : Fin n) (hab : a < b) : Fin (row n) :=
  ⟨row b.val + a.val, by
    have h₁ : b.val + 1 ≤ n := b.isLt
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hab _) h₂⟩

theorem edge_inj {n : ℕ} {a b c d : Fin n} {hab : a < b} {hcd : c < d}
    (h : edge a b hab = edge c d hcd) : a = c ∧ b = d := by
  have e : row b.val + a.val = row d.val + c.val := congrArg Fin.val h
  have sep : ∀ {i j k : Fin n}, i < j → j < k → row j.val + i.val < row k.val := by
    intro i j k hij hjk
    have h₁ : j.val + 1 ≤ k.val := hjk
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hij _) h₂
  have hbd : b = d := by
    rcases lt_trichotomy b d with hb | hb | hb
    · have := sep hab hb
      omega
    · exact hb
    · have := sep hcd hb
      omega
  subst d
  exact ⟨Fin.ext (by omega), rfl⟩

def Clique (n k : ℕ) (x : Fin (row n) → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ hab : a < b, x (edge a b hab) = true

theorem clique_iff {n k : ℕ} (x : Fin (row n) → Bool) :
    Clique n k x ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S,
      (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  constructor <;> rintro ⟨S, hS, h⟩ <;> refine ⟨S, hS, ?_⟩ <;> intro a ha b hb hab
  · change (List.ofFn x).getD (edge a b hab).val false = true
    simpa using h a ha b hb hab
  · have h' := h a ha b hb hab
    change (List.ofFn x).getD (edge a b hab).val false = true at h'
    simpa using h'

theorem clique_mono {n k : ℕ} {x y : Fin (row n) → Bool} (h : ∀ i, x i = true → y i = true) :
    Clique n k x → Clique n k y := by
  rintro ⟨S, hS, hed⟩
  exact ⟨S, hS, fun a ha b hb hab => h _ (hed a ha b hb hab)⟩

theorem clique_empty {n k : ℕ} (hk : 2 ≤ k) : ¬ Clique n k (fun _ => false) := by
  rintro ⟨S, hS, hed⟩
  have hcard : 1 < S.card := by omega
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hcard
  rcases lt_or_gt_of_ne hne with h | h
  · exact Bool.noConfusion (hed a ha b hb h)
  · exact Bool.noConfusion (hed b hb a ha h)

open MustNegate.Floor.Halve in
theorem restrictCircuit {n m : ℕ} (C : Circuit) (hC : Monotone2 C)
    (f : Fin n → Sum Bool (Fin m)) :
    ∃ Q : Circuit, Monotone2 Q ∧ Q.size ≤ C.size + 2 ∧
      ∀ y : Fin m → Bool,
        Q.eval (List.ofFn y) = C.eval (List.ofFn (fun i => (f i).elim id y)) := by
  let ren (i : ℕ) : ℕ :=
    if h : i < n then
      (f ⟨i, h⟩).elim (fun b => if b then m else m + 1) Fin.val
    else m + 2 + (i - n)
  let gate (g : Gate) : Gate := ⟨g.op, g.inputs.map ren⟩
  let gt : Gate := ⟨GateOp.and, []⟩
  let gf : Gate := ⟨GateOp.or, []⟩
  refine ⟨⟨gt :: gf :: C.gates.map gate, ren C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ gt :: gf :: C.gates.map gate at hg
    simp only [List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨a, ha, rfl⟩
    · simp [gt]
    · simp [gf]
    · simpa [gate] using hC a ha
  · change (gt :: gf :: C.gates.map gate).length ≤ C.gates.length + 2
    simp
  · intro y
    have replay : ∀ (gs : List Gate) (u w : List Bool),
        n ≤ w.length → u.length + n = w.length + (m + 2) →
        (∀ i, u.getD (ren i) false = w.getD i false) →
        ∀ i, ((gs.map gate).foldl stp u).getD (ren i) false =
          (gs.foldl stp w).getD i false := by
      intro gs
      induction gs with
      | nil => intro u w _ _ h i; exact h i
      | cons g gs ih =>
        intro u w hw hlen h i
        let b := g.op.eval (g.inputs.map fun j => w.getD j false)
        have hmap : (gate g).inputs.map (fun j => u.getD j false) =
            g.inputs.map (fun j => w.getD j false) := by
          change (g.inputs.map ren).map (fun j => u.getD j false) = _
          rw [List.map_map]
          exact congrArg (fun k : ℕ → Bool => g.inputs.map k) (funext h)
        have hstep : stp u (gate g) = u ++ [b] := by
          change u ++ [g.op.eval ((gate g).inputs.map fun j => u.getD j false)] = _
          rw [hmap]
        simp only [List.map_cons, List.foldl_cons, hstep]
        change ((gs.map gate).foldl stp (u ++ [b])).getD (ren i) false =
          (gs.foldl stp (w ++ [b])).getD i false
        apply ih (u ++ [b]) (w ++ [b])
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · intro j
          have hren : j < n → ren j < m + 2 := by
            intro hj
            simp only [ren, dif_pos hj]
            cases f ⟨j, hj⟩ with
            | inl a => cases a <;> simp <;> omega
            | inr a => exact Nat.lt_trans a.isLt (by omega)
          have hshift : n ≤ j → ren j + n = m + 2 + j := by
            intro hj
            simp only [ren, dif_neg (Nat.not_lt_of_ge hj)]
            omega
          by_cases hj : j < w.length
          · have hu : ren j < u.length := by
              by_cases hn : j < n
              · have := hren hn
                omega
              · have := hshift (by omega)
                omega
            rw [getD_snoc_lt _ _ _ hu, getD_snoc_lt _ _ _ hj, h]
          · have hs := hshift (by omega)
            by_cases he : j = w.length
            · have hu : ren j = u.length := by omega
              rw [hu, he, getD_snoc_eq, getD_snoc_eq]
            · have hu : (u ++ [b]).length ≤ ren j := by
                simp only [List.length_append, List.length_singleton]; omega
              have hw' : (w ++ [b]).length ≤ j := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [getD_ge _ _ hu, getD_ge _ _ hw']
    have base : ∀ i,
        (((List.ofFn y) ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y)).getD i false := by
      intro i
      let u := List.ofFn y
      let w := List.ofFn (fun j => (f j).elim id y)
      have hu : u.length = m := List.length_ofFn
      have hw : w.length = n := List.length_ofFn
      change ((u ++ [true]) ++ [false]).getD (ren i) false = w.getD i false
      by_cases hi : i < n
      · have hi' : i < w.length := by omega
        rw [List.getD_eq_getElem _ _ hi']
        change ((u ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y))[i]'hi'
        rw [List.getElem_ofFn]
        simp only [ren, dif_pos hi]
        cases hf : f ⟨i, hi⟩ with
        | inl a =>
          cases a with
          | false =>
            change ((u ++ [true]) ++ [false]).getD (m + 1) false = false
            have hl : (u ++ [true]).length = m + 1 := by simp [hu]
            rw [← hl, getD_snoc_eq]
          | true =>
            change ((u ++ [true]) ++ [false]).getD m false = true
            have hl : m < (u ++ [true]).length := by simp [hu]
            rw [getD_snoc_lt _ _ _ hl, ← hu, getD_snoc_eq]
        | inr a =>
          change ((u ++ [true]) ++ [false]).getD a.val false = y a
          have ha : a.val < u.length := by rw [hu]; exact a.isLt
          have ha' : a.val < (u ++ [true]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [getD_snoc_lt _ _ _ ha', getD_snoc_lt _ _ _ ha, List.getD_eq_getElem _ _ ha]
          change (List.ofFn y)[a.val]'ha = y a
          rw [List.getElem_ofFn]
      · simp only [ren, dif_neg hi]
        rw [getD_ge w i (by omega), getD_ge _ _ (by simp [hu] <;> omega)]
    change (((gt :: gf :: C.gates.map gate).foldl stp (List.ofFn y))).getD
      (ren C.output) false =
      (C.gates.foldl stp (List.ofFn (fun i => (f i).elim id y))).getD C.output false
    change ((C.gates.map gate).foldl stp ((List.ofFn y ++ [true]) ++ [false])).getD
      (ren C.output) false = _
    exact replay C.gates _ _ (by simp) (by simp <;> omega) base C.output

end MustNegate.Floor.Graph

namespace MustNegate.Floor.Count

private theorem castMod {a b n : ℕ} (h : a % n = b % n) :
    (a : ZMod n) = (b : ZMod n) := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).2
  exact h

private theorem finCastInj {n : ℕ} {a b : Fin n}
    (h : (a.val : ZMod n) = (b.val : ZMod n)) : a = b := by
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_2
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).1 h
  change a.val % n = b.val % n at hm
  apply Fin.ext
  simpa only [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hm

private theorem wm__gh_jkivilin_c7a04c3b_2 : True := trivial

private theorem smallCoprime {d n : ℕ} (hd : 0 < d)
    (hlt : d < n.minFac) : Nat.Coprime d n := by
  change d.gcd n = 1
  have hpos : 0 < d.gcd n := by
    first
    | exact Nat.gcd_pos_of_pos_left n hd
    | exact?
  have hle : d.gcd n ≤ d :=
    Nat.le_of_dvd hd (Nat.gcd_dvd_left d n)
  by_contra h
  have htwo : 2 ≤ d.gcd n := by omega
  have hmin : n.minFac ≤ d.gcd n :=
    Nat.minFac_le_of_dvd htwo (Nat.gcd_dvd_right d n)
  omega

abbrev value {n : ℕ} (l : Fin n × Fin n) (x : ℕ) : ℕ :=
  (l.1.val + l.2.val * x) % n

private theorem orderedLines {n x y : ℕ} (hn : 2 ≤ n)
    (hxy : x < y) (hy : y < n.minFac)
    {a b : Fin n × Fin n}
    (hxv : value a x = value b x) (hyv : value a y = value b y) :
    a = b := by
  letI : NeZero n := ⟨by omega⟩
  have hd : 0 < y - x := by omega
  have hlt : y - x < n.minFac := by omega
  have hcop := smallCoprime hd hlt
  have hunit : IsUnit ((y - x : ℕ) : ZMod n) := by
    first
    | exact ⟨ZMod.unitOfCoprime (y - x) hcop, by simp⟩
    | exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  obtain ⟨u, hu⟩ := hunit
  have h₁ := castMod (n := n) (a := a.1.val + a.2.val * x)
    (b := b.1.val + b.2.val * x) hxv
  have h₂ := castMod (n := n) (a := a.1.val + a.2.val * y)
    (b := b.1.val + b.2.val * y) hyv
  push_cast at h₁ h₂
  have hsum : x + (y - x) = y := by omega
  have hz := congrArg (fun t : ℕ => (t : ZMod n)) hsum
  change ((x + (y - x) : ℕ) : ZMod n) = (y : ZMod n) at hz
  rw [Nat.cast_add] at hz
  rw [← hz] at h₂
  have hmul : (a.2.val : ZMod n) * (u : ZMod n) =
      (b.2.val : ZMod n) * (u : ZMod n) := by
    rw [hu]
    linear_combination h₂ - h₁
  have hs : (a.2.val : ZMod n) = (b.2.val : ZMod n) := by
    have he := congrArg (fun z : ZMod n => z * (↑u⁻¹ : ZMod n)) hmul
    simpa [mul_assoc] using he
  have hi : (a.1.val : ZMod n) = (b.1.val : ZMod n) := by
    rw [hs] at h₁
    exact add_right_cancel h₁
  exact Prod.ext (finCastInj hi) (finCastInj hs)

theorem linesEq {q n : ℕ} (hn : 2 ≤ n) (hq : q ≤ n.minFac)
    {x y : Fin q} (hne : x ≠ y) {a b : Fin n × Fin n}
    (hx : value a x.val = value b x.val)
    (hy : value a y.val = value b y.val) : a = b := by
  have hv : x.val ≠ y.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact orderedLines hn hlt (lt_of_lt_of_le y.isLt hq) hx hy
  · exact orderedLines hn hgt (lt_of_lt_of_le x.isLt hq) hy hx

private theorem chooseStep (t : ℕ) :
    (t + 1).choose 2 = t.choose 2 + t := by
  simpa [Nat.add_comm] using (Nat.choose_succ_succ t 1)

private theorem oneFactor (c : ℕ) (hc : 1 ≤ c) (t : ℕ) :
    (c - t) * c ^ t ≤ c * (c - 1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t + 1 ≤ c
    · have hd : c - (t + 1) + 1 = c - t := by omega
      have he : c - 1 + 1 = c := by omega
      have hle : c - (t + 1) ≤ c - 1 := by omega
      have hm : (c - (t + 1)) * c ≤ (c - t) * (c - 1) := by
        have h₁ := congrArg (fun z : ℕ => (c - (t + 1)) * z) he
        have h₂ := congrArg (fun z : ℕ => z * (c - 1)) hd
        nlinarith only [h₁, h₂, hle]
      calc
        (c - (t + 1)) * c ^ (t + 1) =
            ((c - (t + 1)) * c) * c ^ t := by rw [pow_succ]; ring
        _ ≤ ((c - t) * (c - 1)) * c ^ t := Nat.mul_le_mul_right _ hm
        _ = ((c - t) * c ^ t) * (c - 1) := by ring
        _ ≤ c * (c - 1) ^ (t + 1) := by
          simpa only [pow_succ, Nat.mul_assoc] using
            (Nat.mul_le_mul_right (c - 1) ih)
    · have hz : c - (t + 1) = 0 := by omega
      simp only [Nat.succ_eq_add_one, hz, zero_mul, Nat.zero_le]

private theorem distinctBound (c : ℕ) (hc : 1 ≤ c) (t : ℕ) :
    c.descFactorial t * c ^ (t.choose 2) ≤
      (c - 1) ^ (t.choose 2) * c ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      c.descFactorial (t + 1) * c ^ ((t + 1).choose 2) =
          (c.descFactorial t * c ^ (t.choose 2)) * ((c - t) * c ^ t) := by
            rw [Nat.descFactorial_succ, chooseStep, pow_add]
            ring
      _ ≤ ((c - 1) ^ (t.choose 2) * c ^ t) * (c * (c - 1) ^ t) :=
        Nat.mul_le_mul ih (oneFactor c hc t)
      _ = (c - 1) ^ ((t + 1).choose 2) * c ^ (t + 1) := by
        rw [chooseStep, pow_add, pow_succ]
        ring

private theorem lineBound (c m s : ℕ) (hc : 1 ≤ c) (hs : s ≤ m) :
    (c.descFactorial s * c ^ (m - s)) * c ^ (s.choose 2) ≤
      (c - 1) ^ (s.choose 2) * c ^ m := by
  have he : s + (m - s) = m := by omega
  calc
    (c.descFactorial s * c ^ (m - s)) * c ^ (s.choose 2) =
        (c.descFactorial s * c ^ (s.choose 2)) * c ^ (m - s) := by ring
    _ ≤ ((c - 1) ^ (s.choose 2) * c ^ s) * c ^ (m - s) :=
      Nat.mul_le_mul_right _ (distinctBound c hc s)
    _ = (c - 1) ^ (s.choose 2) * c ^ m := by
      rw [Nat.mul_assoc, ← pow_add, he]

private theorem powerProduct {I : Type*} (T : Finset I) (a : ℕ)
    (e : I → ℕ) : (∏ i ∈ T, a ^ e i) = a ^ (∑ i ∈ T, e i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih => simp [hi, ih, pow_add]

-- Inserting x adds one pair for every old vertex on a line through x.
private theorem pairMass {L X : Type*} [Fintype L] [DecidableEq X]
    (A : L → Finset X) (S : Finset X)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃! l : L, x ∈ A l ∧ y ∈ A l) :
    (∑ l : L, ((S.filter (fun x => x ∈ A l)).card).choose 2) =
      S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hold := ih (fun y hy z hz hne =>
      hp y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz) hne)
    have hone (y : X) (hy : y ∈ S) :
        (∑ l : L, if x ∈ A l ∧ y ∈ A l then 1 else 0) = (1 : ℕ) := by
      have hne : x ≠ y := by
        intro he
        exact hx (he.symm ▸ hy)
      obtain ⟨l, hl, hu⟩ := hp x (Finset.mem_insert_self x S)
        y (Finset.mem_insert_of_mem hy) hne
      rw [Finset.sum_eq_single l]
      · simp [hl]
      · intro j hj hjl
        exact if_neg (fun h => hjl (hu j h))
      · intro hl'
        exact (hl' (Finset.mem_univ l)).elim
    have hcross :
        (∑ l : L, ∑ y ∈ S, if x ∈ A l ∧ y ∈ A l then 1 else 0) =
          S.card := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ _y ∈ S, (1 : ℕ) := Finset.sum_congr rfl hone
        _ = S.card := by simp
    have hstep (l : L) :
        (((insert x S).filter (fun y => y ∈ A l)).card).choose 2 =
          ((S.filter (fun y => y ∈ A l)).card).choose 2 +
          ∑ y ∈ S, (if x ∈ A l ∧ y ∈ A l then 1 else 0 : ℕ) := by
      by_cases hl : x ∈ A l
      · have hnot : x ∉ S.filter (fun y => y ∈ A l) := by simp [hx]
        have hcard : (S.filter (fun y => y ∈ A l)).card =
            ∑ y ∈ S, (if y ∈ A l then 1 else 0 : ℕ) := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        simp [Finset.filter_insert, hl, hnot, chooseStep, ← hcard]
      · simp [Finset.filter_insert, hl]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, hold, hcross]
    simp [hx, chooseStep]

-- For each line, record an embedding on its selected columns and an
-- unrestricted function on the remaining columns.
set_option maxHeartbeats 1600000 in
private theorem fixedCount {L X : Type*} [Fintype L] [Fintype X]
    [DecidableEq X] (c : ℕ) (hc : 1 ≤ c)
    (S : Finset X) (A : L → Finset X)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ a b : L,
      x ∈ A a → y ∈ A a → x ∈ A b → y ∈ A b → a = b)
    (G : Finset (L → X → Fin c))
    (hg : ∀ g ∈ G, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ l : L, x ∈ A l ∧ y ∈ A l ∧ g l x ≠ g l y) :
    G.card * c ^ (S.card.choose 2) ≤
      (c - 1) ^ (S.card.choose 2) * (c ^ Fintype.card X) ^ Fintype.card L := by
  classical
  by_cases hG : G.Nonempty
  · obtain ⟨g₀, hg₀⟩ := hG
    let B (l : L) := S.filter (fun x => x ∈ A l)
    let C (l : L) := (Finset.univ : Finset X) \ B l
    let e (l : L) := (B l).card.choose 2
    let m (l : L) := c.descFactorial (B l).card * c ^ (Fintype.card X - (B l).card)
    have he : (∑ l : L, e l) = S.card.choose 2 := by
      apply pairMass A S
      intro x hx y hy hne
      obtain ⟨l, hlx, hly, hcol⟩ := hg g₀ hg₀ x hx y hy hne
      exact ⟨l, ⟨hlx, hly⟩, fun j hj =>
        hu x hx y hy hne j l hj.1 hj.2 hlx hly⟩
    have hinj {g : L → X → Fin c} (hmem : g ∈ G) (l : L) :
        Set.InjOn (g l) (↑(B l) : Set X) := by
      intro x hx y hy hsame
      obtain ⟨hxs, hxa⟩ := Finset.mem_filter.mp (show x ∈ B l from hx)
      obtain ⟨hys, hya⟩ := Finset.mem_filter.mp (show y ∈ B l from hy)
      by_contra hne
      obtain ⟨j, hjx, hjy, hjc⟩ := hg g hmem x hxs y hys hne
      have hj : j = l := hu x hxs y hys hne j l hjx hjy hxa hya
      subst j
      exact hjc hsame
    let Code := (l : L) → ((↥(B l) ↪ Fin c) × (↥(C l) → Fin c))
    let pack : ↥G → Code := fun g l =>
      (⟨fun x => g.val l x.val, fun x y h =>
        Subtype.ext (hinj g.property l x.property y.property h)⟩,
       fun x => g.val l x.val)
    have hpack : Function.Injective pack := by
      intro g f h
      apply Subtype.ext
      funext l x
      by_cases hx : x ∈ B l
      · exact congrArg (fun z : Code => (z l).1 ⟨x, hx⟩) h
      · have hc' : x ∈ C l := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        exact congrArg (fun z : Code => (z l).2 ⟨x, hc'⟩) h
    have hcount : G.card ≤ ∏ l : L, m l := by
      calc
        G.card = Fintype.card ↥G := (Fintype.card_coe G).symm
        _ ≤ Fintype.card Code := Fintype.card_le_of_injective pack hpack
        _ = ∏ l : L, m l := by
          dsimp only [Code]
          rw [Fintype.card_pi]
          apply Finset.prod_congr rfl
          intro l hl
          have hc' : (C l).card = Fintype.card X - (B l).card := by
            dsimp only [C]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          have hem : Fintype.card (↥(B l) ↪ Fin c) =
              (Fintype.card (Fin c)).descFactorial (Fintype.card ↥(B l)) := by
            first
            | apply Fintype.card_embedding_eq
            | exact?
          simp only [Fintype.card_prod, hem, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, hc', m]
    calc
      G.card * c ^ (S.card.choose 2) ≤ (∏ l : L, m l) * c ^ (S.card.choose 2) :=
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_3
        Nat.mul_le_mul_right _ hcount
      _ = ∏ l : L, (m l * c ^ e l) := by
        conv_rhs => rw [Finset.prod_mul_distrib]
        rw [powerProduct Finset.univ c e, he]
      _ ≤ ∏ l : L, ((c - 1) ^ e l * c ^ Fintype.card X) := by
        apply Finset.prod_le_prod'
        intro l hl
        exact lineBound c (Fintype.card X) (B l).card hc (Finset.card_le_univ _)
      _ = (c - 1) ^ (S.card.choose 2) * (c ^ Fintype.card X) ^ Fintype.card L := by
        rw [Finset.prod_mul_distrib, powerProduct Finset.univ (c - 1) e, he]
        simp
  · have hz : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
    simp [hz]

set_option maxHeartbeats 2400000 in
theorem countAll (q n k c : ℕ) (hn : 2 ≤ n) (hq : q ≤ n.minFac)
    (hc : 1 ≤ c) (bad : Finset (Fin n × Fin n → Fin q → Fin c))
    (hb : ∀ g ∈ bad, ∃ K : Finset (Fin q × Fin n), K.card = k ∧
      ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ∃ l : Fin n × Fin n,
        u.2.val = value l u.1.val ∧ v.2.val = value l v.1.val ∧
        g l u.1 ≠ g l v.1) :
    bad.card * c ^ (k.choose 2) ≤
      q.choose k * n ^ k * (c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n) := by
  classical
  let D := (Finset.univ : Finset (Fin q)).powersetCard k
  let W := Σ s : ↥D, (↥s.val → Fin n)
  let row (w : W) (x : Fin q) : Fin n :=
    if hx : x ∈ w.1.val then w.2 ⟨x, hx⟩ else ⟨0, by omega⟩
  let A (w : W) (l : Fin n × Fin n) : Finset (Fin q) :=
    Finset.univ.filter (fun x => (row w x).val = value l x.val)
  let G (w : W) : Finset (Fin n × Fin n → Fin q → Fin c) :=
    Finset.univ.filter (fun g => ∀ x ∈ w.1.val, ∀ y ∈ w.1.val, x ≠ y →
      ∃ l : Fin n × Fin n, x ∈ A w l ∧ y ∈ A w l ∧ g l x ≠ g l y)
  have hsize (s : ↥D) : s.val.card = k :=
    (Finset.mem_powersetCard.mp s.property).2
  have hwcard : Fintype.card W = q.choose k * n ^ k := by
    dsimp only [W]
    rw [Fintype.card_sigma]
    calc
      _ = ∑ _s : ↥D, n ^ k := by
        apply Finset.sum_congr rfl
        intro s hs
        simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hsize]
      _ = q.choose k * n ^ k := by simp [D, Finset.card_powersetCard]
  have hfixed (w : W) :
      (G w).card * c ^ (k.choose 2) ≤
        (c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n) := by
    have hu : ∀ x ∈ w.1.val, ∀ y ∈ w.1.val, x ≠ y → ∀ a b : Fin n × Fin n,
        x ∈ A w a → y ∈ A w a → x ∈ A w b → y ∈ A w b → a = b := by
      intro x hx y hy hne a b hxa hya hxb hyb
      have ha₁ := (Finset.mem_filter.mp hxa).2
      have ha₂ := (Finset.mem_filter.mp hya).2
      have hb₁ := (Finset.mem_filter.mp hxb).2
      have hb₂ := (Finset.mem_filter.mp hyb).2
      exact linesEq hn hq hne (ha₁.symm.trans hb₁) (ha₂.symm.trans hb₂)
    have hh := fixedCount c hc w.1.val (A w) hu (G w)
      (fun g hg => (Finset.mem_filter.mp hg).2)
    simpa only [hsize, Fintype.card_prod, Fintype.card_fin] using hh
  have hcover : bad ⊆ Finset.univ.biUnion G := by
    intro g hgb
    obtain ⟨K, hk, hK⟩ := hb g hgb
    let S : Finset (Fin q) := K.image Prod.fst
    have hi : Set.InjOn Prod.fst (↑K : Set (Fin q × Fin n)) := by
      intro u hu v hv he
      by_contra hne
      obtain ⟨l, hlu, hlv, hcol⟩ := hK u hu v hv hne
      exact hcol (congrArg (g l) he)
    have hsc : S.card = k := (Finset.card_image_of_injOn hi).trans hk
    have hs : S ∈ D := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hsc⟩
    have hrow (i : ↥S) : ∃ v : Fin n, (i.val, v) ∈ K := by
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp i.property
      obtain ⟨x, v⟩ := p
      change x = i.val at he
      exact ⟨v, he ▸ hp⟩
    let r (i : ↥S) := Classical.choose (hrow i)
    have hr (i : ↥S) : (i.val, r i) ∈ K := Classical.choose_spec (hrow i)
    let w : W := ⟨⟨S, hs⟩, r⟩
    have hval (x : Fin q) (hx : x ∈ S) : row w x = r ⟨x, hx⟩ := by
      simp [row, w, hx]
    apply Finset.mem_biUnion.mpr
    refine ⟨w, Finset.mem_univ w, Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩⟩
    intro x hx y hy hne
    have hpne : (x, r ⟨x, hx⟩) ≠ (y, r ⟨y, hy⟩) :=
      fun he => hne (congrArg Prod.fst he)
    obtain ⟨l, hlx, hly, hlc⟩ := hK _ (hr ⟨x, hx⟩) _ (hr ⟨y, hy⟩) hpne
    refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, hlc⟩
    · change (row w x).val = value l x.val
      rw [hval x hx]
      exact hlx
    · change (row w y).val = value l y.val
      rw [hval y hy]
      exact hly
  have htotal : bad.card ≤ ∑ w : W, (G w).card := by
    apply (Finset.card_le_card hcover).trans
    apply Finset.card_biUnion_le
  calc
    bad.card * c ^ (k.choose 2) ≤ (∑ w : W, (G w).card) * c ^ (k.choose 2) :=
      Nat.mul_le_mul_right _ htotal
    _ = ∑ w : W, (G w).card * c ^ (k.choose 2) := by rw [Finset.sum_mul]
    _ ≤ ∑ _w : W, ((c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n)) :=
      Finset.sum_le_sum (fun w hw => hfixed w)
    _ = q.choose k * n ^ k * (c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n) := by
      simp [hwcard, Nat.mul_assoc]

end MustNegate.Floor.Count

namespace MustNegate.Floor

private theorem wm__gh_jkivilin_c7a04c3b_3 : True := trivial

theorem Count :
∀ q q' k c : ℕ, 2 ≤ q' → q ≤ Nat.minFac q' → 1 ≤ c →
  (Finset.univ.filter (fun ω : Fin q' × Fin q' → Fin q → Fin c =>
    ∃ K : Finset (Fin q × Fin q'), K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
      ∃ ab : Fin q' × Fin q',
        (u.2 : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (u.1 : ℕ)) % q' ∧
        (v.2 : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (v.1 : ℕ)) % q' ∧
        ω ab u.1 ≠ ω ab v.1)).card * c ^ (k * (k - 1) / 2) ≤
    q.choose k * q' ^ k * (c - 1) ^ (k * (k - 1) / 2) * (c ^ q) ^ (q' * q') := by
  classical
  intro q q' k c hn hq hc
  rw [← Nat.choose_two_right]
  apply MustNegate.Floor.Count.countAll q q' k c hn hq hc
  intro g hg
  exact (Finset.mem_filter.mp hg).2

end MustNegate.Floor

namespace MustNegate.Floor.CountSmall_aux

private theorem binomFirst (b n : ℕ) :
    b ^ (n+1) + (n+1) * b ^ n ≤ (b+1) ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (b+1)]
    calc
      b ^ (n+1+1) + (n+1+1) * b ^ (n+1)
 ≤ (b ^ (n+1) + (n+1) * b ^ n) * (b+1) := by
            rw [pow_succ b (n+1), pow_succ b n]
            calc
              _ ≤ b ^ n * b * b + (n+1+1) * (b ^ n * b) + (n+1) * b ^ n := by omega
              _ = _ := by ring
      _ ≤ (b+1) ^ (n+1) * (b+1) := Nat.mul_le_mul_right _ ih

theorem strictStep (b : ℕ) (hb : 0 < b) : 2 * b ^ (b+1) < (b+1) ^ (b+1) := by
  have hh := binomFirst b b
  have hp : 0 < b ^ b := pow_pos hb _
  rw [pow_succ b b] at hh ⊢
  nlinarith

end MustNegate.Floor.CountSmall_aux

namespace MustNegate.Floor

theorem CountSmall :
    ∀ q q' k c : ℕ, 1 ≤ c →
  2 * c * (k * (Nat.log 2 (q * q') + 1) + 3) ≤ k * (k - 1) →
  8 * (q.choose k * q' ^ k * (c - 1) ^ (k * (k - 1) / 2)) < c ^ (k * (k - 1) / 2) := by
  intro q q' k c hc hs
  let a := k * (Nat.log 2 (q*q') + 1) + 3
  let e := k * (k - 1) / 2
  have he : c * a ≤ e := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    simpa [a, mul_assoc, mul_left_comm, mul_comm] using hs
  have ha : 0 < a := by dsimp [a]; omega
  have hep : 0 < e := lt_of_lt_of_le (Nat.mul_pos hc ha) he
  have hcount : 8 * (q.choose k * q' ^ k) ≤ 2 ^ a := by
    calc
      8 * (q.choose k * q' ^ k) ≤ 8 * (q ^ k * q' ^ k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
      _ = 8 * (q * q') ^ k := by rw [mul_pow]
      _ ≤ 8 * (2 ^ (Nat.log 2 (q * q') + 1)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _)
      _ = 2 ^ a := by rw [← pow_mul, mul_comm (Nat.log 2 (q*q') + 1), pow_add, mul_comm]; rfl
  change 8 * (q.choose k * q' ^ k * (c - 1) ^ e) < c ^ e
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
  change 8 * (q.choose k * q' ^ k * b ^ e) < (b+1) ^ e
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Nat.zero_pow hep]
  change (b + 1) * a ≤ e at he
  let r := e - (b+1) * a
  have hsplit : e = (b+1) * a + r := by dsimp [r]; omega
  have hpow (x : ℕ) : x ^ e = (x ^ (b+1)) ^ a * x ^ r := by
    calc
      x ^ e = x ^ ((b+1)*a+r) := congrArg (x ^ ·) hsplit
      _ = _ := by rw [pow_add x ((b+1)*a) r, pow_mul x (b+1) a]
  have hstep := MustNegate.Floor.CountSmall_aux.strictStep b hb
  calc
    8 * (q.choose k * q' ^ k * b ^ e) ≤ 2 ^ a * b ^ e := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hcount
    _ = (2 * b ^ (b+1)) ^ a * b ^ r := by
      rw [hpow b, mul_pow, mul_assoc]
    _ < ((b+1) ^ (b+1)) ^ a * b ^ r :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hstep ha.ne') (pow_pos hb _)
    _ ≤ ((b+1) ^ (b+1)) ^ a * (b+1) ^ r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    _ = (b+1) ^ e := (hpow (b+1)).symm

end MustNegate.Floor

namespace MustNegate.Floor.MonotoneBound

open NBCircuits
open Finset
open scoped BigOperators

abbrev Term (q : ℕ) := Finset (Fin q)
abbrev Family (q : ℕ) := Finset (Term q)
abbrev Colour (q c : ℕ) := Fin q → Fin c

def Narrow {q : ℕ} (F : Family q) (l : ℕ) : Prop :=
  ∀ X ∈ F, X.card ≤ l

def Clean {q c : ℕ} (χ : Colour q c) (X : Term q) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, χ i = χ j → i = j

def Plus {q : ℕ} (F : Family q) (K : Term q) : Prop :=
  ∃ X ∈ F, X ⊆ K

def Minus {q c : ℕ} (F : Family q) (χ : Colour q c) : Prop :=
  ∃ X ∈ F, Clean χ X

def extensions {q : ℕ} (F : Family q) (A : Term q) : Family q :=
  F.filter fun X => A ⊆ X

theorem mem_exts {q : ℕ} {F : Family q} {A X : Term q} :
    X ∈ extensions F A ↔ X ∈ F ∧ A ⊆ X := by
  simp only [extensions, Finset.mem_filter]

def pool (q k : ℕ) : Family q :=
  (Finset.univ : Term q).powersetCard k

theorem mem_pool {q k : ℕ} {K : Term q} :
    K ∈ pool q k ↔ K.card = k := by
  simp [pool, Finset.mem_powersetCard]

theorem clean_sub {q c : ℕ} {χ : Colour q c} {A B : Term q}
    (hAB : A ⊆ B) (hB : Clean χ B) : Clean χ A := by
  intro i hi j hj he
  exact hB i (hAB hi) j (hAB hj) he

theorem clean_pair {q c : ℕ} (χ : Colour q c) {a b : Fin q}
    (hab : a ≠ b) : Clean χ {a,b} ↔ χ a ≠ χ b := by
  classical
  simp only [Clean, Finset.mem_insert, Finset.mem_singleton]
  grind

private theorem pair_subset {q : ℕ} {i j : Fin q} {X : Term q}
    (hi : i ∈ X) (hj : j ∈ X) : ({i,j} : Term q) ⊆ X := by
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_4
  intro z hz
  rcases Finset.mem_insert.mp hz with he | hs
  · exact he ▸ hi
  · exact (Finset.mem_singleton.mp hs) ▸ hj

private theorem wm__gh_jkivilin_c7a04c3b_4 : True := trivial

private theorem countCover {α β : Type*} [DecidableEq α]
    (A : Finset α) (I : Finset β) (f : β → Finset α) (w u : ℕ)
    (hc : ∀ x ∈ A, ∃ i ∈ I, x ∈ f i)
    (hb : ∀ i ∈ I, w * (f i).card ≤ u) :
    w * A.card ≤ I.card * u := by
  classical
  have hs : A ⊆ I.biUnion f := by
    intro x hx
    exact Finset.mem_biUnion.mpr (hc x hx)
  have hu : (I.biUnion f).card ≤ ∑ i ∈ I, (f i).card := by
    first | exact Finset.card_biUnion_le | exact?
  calc
    w * A.card ≤ w * (I.biUnion f).card :=
      Nat.mul_le_mul_left w (Finset.card_le_card hs)
    _ ≤ w * ∑ i ∈ I, (f i).card := Nat.mul_le_mul_left w hu
    _ = ∑ i ∈ I, w * (f i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _i ∈ I, u := Finset.sum_le_sum hb
    _ = _ := by simp

private theorem unionBound {α : Type*} [DecidableEq α]
    (a : ℕ) (X Y : Finset α) :
    a * (X ∪ Y).card ≤ a * X.card + a * Y.card := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left a (Finset.card_union_le X Y)

private theorem injCount {α β : Type*}
    (A : Finset α) (B : Finset β) (f : α → β)
    (hm : ∀ x ∈ A, f x ∈ B)
    (hi : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) :
    A.card ≤ B.card := by
  classical
  let g : ↥A → ↥B := fun x => ⟨f x.val, hm x.val x.property⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    exact hi x.val x.property y.val y.property (congrArg Subtype.val hxy)
  simpa using Fintype.card_le_of_injective g hg

private theorem freshSwapCount {q k : ℕ} (A : Term q) (u : Fin q)
    (huA : u ∉ A) :
    q * (extensions (pool q k) (insert u A)).card ≤
      k * (extensions (pool q k) A).card := by
  classical
  let E := extensions (pool q k) (insert u A)
  let H := extensions (pool q k) A
  let sw (v : Fin q) (K : Term q) := K.map (Equiv.swap u v).toEmbedding
  have smem (v z : Fin q) (K : Term q) :
      z ∈ sw v K ↔ Equiv.swap u v z ∈ K := by
    constructor
    · intro hz
      obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hz
      change Equiv.swap u v y = z at he
      subst z
      simpa using hy
    · intro hz
      exact Finset.mem_map.mpr ⟨Equiv.swap u v z, hz, by simp⟩
  let f : Term q × Fin q → Sigma (fun _ : Term q => Fin q) :=
    fun x => ⟨sw x.2 x.1, x.2⟩
  have h := injCount (E ×ˢ (Finset.univ : Term q))
      (H.sigma fun K => K) f (by
        rintro ⟨K,v⟩ hx
        have hK := mem_exts.mp (Finset.mem_product.mp hx).1
        have hu : u ∈ K := hK.2 (Finset.mem_insert_self u A)
        have hs : A ⊆ sw v K := by
          intro z hz
          apply (smem v z K).mpr
          have hzu : z ≠ u := by
            intro he
            exact huA (he ▸ hz)
          by_cases hzv : z = v
          · subst z
            simpa using hu
          · simpa [Equiv.swap_apply_def, hzu, hzv] using
              hK.2 (Finset.mem_insert_of_mem hz)
        apply Finset.mem_sigma.mpr
        refine ⟨mem_exts.mpr ⟨mem_pool.mpr ?_, hs⟩, (smem v v K).mpr ?_⟩
        · change (sw v K).card = k
          simpa [sw] using mem_pool.mp hK.1
        · simpa using hu) (by
        rintro ⟨K,v⟩ hx ⟨J,w⟩ hy he
        have hv : v = w := congrArg
          (fun s : Sigma (fun _ : Term q => Fin q) => s.2) he
        subst w
        have hK : sw v K = sw v J := congrArg Sigma.fst he
        have hKJ : K = J := by
          ext z
          have hh := Iff.of_eq (congrArg (fun T => Equiv.swap u v z ∈ T) hK)
          simpa [smem] using hh
        subst J
        rfl)
  have hSigma : (H.sigma fun K => K).card = H.card * k := by
    rw [Finset.card_sigma]
    calc
      ∑ K ∈ H, K.card = ∑ _K ∈ H, k := by
        apply Finset.sum_congr rfl
        intro K hK
        exact mem_pool.mp (mem_exts.mp hK).1
      _ = _ := by simp
  rw [hSigma] at h
  simpa [E, H, Nat.mul_comm] using h

private theorem plusCount {q k : ℕ} (hk : 0 < k) (U : Term q) :
    (q / k) ^ U.card * (extensions (pool q k) U).card ≤ (pool q k).card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [extensions]
  | @insert u U hu ih =>
    let z := (extensions (pool q k) (insert u U)).card
    let y := (extensions (pool q k) U).card
    have hs : q * z ≤ k * y := freshSwapCount U u hu
    have hd : (q / k) * k ≤ q := Nat.div_mul_le_self q k
    have hmul : k * ((q / k) * z) ≤ k * y := by
      calc
        k * ((q / k) * z) = ((q / k) * k) * z := by ring
        _ ≤ q * z := Nat.mul_le_mul_right z hd
        _ ≤ k * y := hs
    have hone : (q / k) * z ≤ y := by
      by_contra! hgt
      exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hgt hk)
    rw [Finset.card_insert_of_notMem hu, pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hone).trans ih

private def put {q c : ℕ} (χ : Colour q c) (i : Fin q) (v : Fin c) :
    Colour q c := fun j => if j = i then v else χ j

private theorem collisionCount {q c : ℕ} (B : Finset (Colour q c))
    (i j : Fin q) (hij : i ≠ j)
    (hs : ∀ χ ∈ B, ∀ v, put χ i v ∈ B) :
    c * (B.filter fun χ => χ i = χ j).card ≤ B.card := by
  classical
  let A := B.filter fun χ => χ i = χ j
  have hh := injCount (A ×ˢ (Finset.univ : Finset (Fin c))) B
    (fun x => put x.1 i x.2) (by
      rintro ⟨χ,v⟩ hx
      exact hs χ (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1 v) (by
      rintro ⟨χ,v⟩ hx ⟨ψ,w⟩ hy he
      have hx' := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2
      have hoff (z : Fin q) (hz : z ≠ i) : χ z = ψ z := by
        simpa [put, hz] using congrFun he z
      have hχ : χ = ψ := by
        funext z
        by_cases hz : z = i
        · subst z
          exact hx'.trans ((hoff j hij.symm).trans hy'.symm)
        · exact hoff z hz
      have hv : v = w := by simpa [put] using congrFun he i
      exact Prod.ext hχ hv)
  simpa [A, Nat.mul_comm] using hh

section

open scoped Classical

private theorem halve {q c l : ℕ} (hc : 0 < c) (hcl : l * (l-1) ≤ c)
    (B : Finset (Colour q c)) (A X : Term q) (hx : X.card ≤ l)
    (ha : ∀ χ ∈ B, Clean χ A)
    (hs : ∀ χ ∈ B, ∀ i ∈ X, i ∉ A → ∀ v, put χ i v ∈ B) :
    2 * (B.filter fun χ => ¬ Clean χ X).card ≤ B.card := by
  classical
  let I := X.powersetCard 2
  let bad (R : Term q) := B.filter fun χ => ¬ Clean χ R
  have hcover : ∀ χ ∈ bad X, ∃ R ∈ I, χ ∈ bad R := by
    intro χ hχ
    obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hχ
    by_contra hnone
    apply hn
    intro i hi j hj he
    by_contra hne
    apply hnone
    refine ⟨{i,j}, Finset.mem_powersetCard.mpr ⟨pair_subset hi hj, by simp [hne]⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hb, fun hh => (clean_pair χ hne).mp hh he⟩
  have hpair : ∀ R ∈ I, c * (bad R).card ≤ B.card := by
    intro R hR
    obtain ⟨hr, hn⟩ := Finset.mem_powersetCard.mp hR
    obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hn
    subst R
    have hi : i ∈ X := hr (by simp)
    have hj : j ∈ X := hr (by simp)
    by_cases hia : i ∈ A
    · by_cases hja : j ∈ A
      · have hempty : bad {i,j} = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro χ hχ
          obtain ⟨hb,hh⟩ := Finset.mem_filter.mp hχ
          apply hh
          exact clean_sub (pair_subset hia hja) (ha χ hb)
        simp [hempty]
      · have hh := collisionCount B j i hij.symm
            (fun χ hχ v => hs χ hχ j hj hja v)
        simpa [bad, clean_pair _ hij, eq_comm] using hh
    · have hh := collisionCount B i j hij
          (fun χ hχ v => hs χ hχ i hi hia v)
      simpa [bad, clean_pair _ hij] using hh
  have hcount := countCover (bad X) I bad c B.card hcover hpair
  have hI : 2 * I.card ≤ c := by
    have h1 := Nat.mul_le_mul hx (Nat.sub_le_sub_right hx 1)
    have h2 : I.card = X.card * (X.card - 1) / 2 := by
      simp [I, Nat.choose_two_right]
    omega
  have hmul : c * (2 * (bad X).card) ≤ c * B.card := by
    calc
      c * (2 * (bad X).card) = 2 * (c * (bad X).card) := by ring
      _ ≤ 2 * (I.card * B.card) := Nat.mul_le_mul_left 2 hcount
      _ = (2 * I.card) * B.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hI
  by_contra! hgt
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hgt hc)

end

def Separated {q : ℕ} (A : Term q) (B : Family q) : Prop :=
  ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → ∀ i ∈ X, i ∈ Y → i ∈ A

private noncomputable def stain {q : ℕ} (c : ℕ) (A : Term q) (B : Family q) :
    Finset (Colour q c) := by
  classical
  exact Finset.univ.filter fun χ => Clean χ A ∧ ∀ X ∈ B, ¬ Clean χ X

private theorem mem_stain {q c : ℕ} {A : Term q} {B : Family q}
    {χ : Colour q c} :
    χ ∈ stain c A B ↔ Clean χ A ∧ ∀ X ∈ B, ¬ Clean χ X := by
  classical
  simp [stain]

private theorem stainCount {q c l : ℕ} (hc : 0 < c) (hcl : l * (l-1) ≤ c)
    (A : Term q) (B : Family q) (hw : Narrow B l) (hs : Separated A B) :
    2 ^ B.card * (stain c A B).card ≤ c ^ q := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have hh := Finset.card_le_univ (stain c A (∅ : Family q))
    simpa using hh
  | @insert X B hx ih =>
    have hsub : B ⊆ insert X B := Finset.subset_insert X B
    have hb := ih (fun Y hy => hw Y (hsub hy))
        (fun Y hy Z hz => hs Y (hsub hy) Z (hsub hz))
    let E := stain c A B
    have he : 2 * (E.filter fun χ => ¬ Clean χ X).card ≤ E.card := by
      apply halve hc hcl E A X (hw X (by simp))
      · intro χ hχ
        exact (mem_stain.mp hχ).1
      · intro χ hχ i hi hia v
        obtain ⟨ha,hf⟩ := mem_stain.mp hχ
        have same (Y : Term q) (hiy : i ∉ Y) (Z : Clean (put χ i v) Y) :
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_5
            Clean χ Y := by
          intro a hya b hyb hab
          have hai : a ≠ i := fun h => hiy (h ▸ hya)
          have hbi : b ≠ i := fun h => hiy (h ▸ hyb)
          exact Z a hya b hyb (by simpa [put, hai, hbi] using hab)
        apply mem_stain.mpr
        constructor
        · intro a hya b hyb hab
          have hai : a ≠ i := fun h => hia (h ▸ hya)
          have hbi : b ≠ i := fun h => hia (h ▸ hyb)
          exact ha a hya b hyb (by simpa [put, hai, hbi] using hab)
        · intro Y hY hclean
          have hxy : X ≠ Y := fun h => hx (h.symm ▸ hY)
          have hiy : i ∉ Y := fun h =>
            hia (hs X (by simp) Y (hsub hY) hxy i hi h)
          exact hf Y hY (same Y hiy hclean)
    have hE : stain c A (insert X B) = E.filter fun χ => ¬ Clean χ X := by
      ext χ
      simp only [E, Finset.mem_filter, mem_stain, Finset.forall_mem_insert]
      tauto
    rw [Finset.card_insert_of_notMem hx, pow_succ, Nat.mul_assoc, hE]
    exact (Nat.mul_le_mul_left _ he).trans hb

private theorem wm__gh_jkivilin_c7a04c3b_5 : True := trivial

private theorem packCore {q l p r : ℕ} (hl : 0 < l) (hp : 0 < p)
    (F : Family q) (A : Term q) (hw : Narrow F l)
    (hd : (l*p)^(r+1) < (extensions F A).card)
    (hs : ∀ i ∉ A, (extensions F (insert i A)).card ≤ (l*p)^r) :
    ∃ B ⊆ extensions F A, B.card = p ∧ Separated A B := by
  classical
  suffices go : ∀ n ≤ p, ∃ B ⊆ extensions F A, B.card = n ∧ Separated A B by
    exact go p le_rfl
  intro n
  induction n with
  | zero =>
    intro hn
    exact ⟨∅, Finset.empty_subset _, rfl, by simp [Separated]⟩
  | succ n ih =>
    intro hn
    obtain ⟨B,hB,hcard,hsep⟩ := ih (by omega)
    let H := B.biUnion fun X => X \ A
    have hH : H.card ≤ n*l := by
      have hh := countCover H B (fun X => X \ A) 1 l
        (fun i hi => Finset.mem_biUnion.mp hi) (by
          intro X hX
          simpa using (Finset.card_le_card (Finset.sdiff_subset :
            X \ A ⊆ X)).trans (hw X (mem_exts.mp (hB hX)).1))
      simpa [hcard] using hh
    let G := H.biUnion fun i => extensions F (insert i A)
    have hG : G.card ≤ H.card * (l*p)^r := by
      have hh := countCover G H (fun i => extensions F (insert i A)) 1
        ((l*p)^r) (fun X hX => Finset.mem_biUnion.mp hX) (by
          intro i hi
          obtain ⟨Y,hY,hiY⟩ := Finset.mem_biUnion.mp hi
          simpa using hs i (Finset.mem_sdiff.mp hiY).2)
      simpa using hh
    have hn' : n*l+1 ≤ l*p := by
      have hh := Nat.mul_le_mul_right l hn
      rw [Nat.succ_mul, Nat.mul_comm p l] at hh
      omega
    have hmpos : 0 < (l*p)^r := pow_pos (Nat.mul_pos hl hp) r
    have hsmall : (insert A G).card ≤ (l*p)^(r+1) := by
      calc
        (insert A G).card ≤ G.card+1 := Finset.card_insert_le _ _
        _ ≤ (n*l)*(l*p)^r+1 := by
          have hh := Nat.mul_le_mul_right ((l*p)^r) hH
          omega
        _ ≤ (n*l+1)*(l*p)^r := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ (l*p)*(l*p)^r := Nat.mul_le_mul_right _ hn'
        _ = _ := by rw [pow_succ, Nat.mul_comm]
    have hnew : ∃ X ∈ extensions F A, X ∉ insert A G := by
      by_contra! hnone
      have hh := Finset.card_le_card (show extensions F A ⊆ insert A G from hnone)
      omega
    obtain ⟨X,hX,hfresh⟩ := hnew
    have hxa : X ≠ A := fun he => hfresh (he ▸ Finset.mem_insert_self A G)
    have hnotG : X ∉ G := fun h => hfresh (Finset.mem_insert_of_mem h)
    have havoid {i : Fin q} (hi : i ∈ X) (hH' : i ∈ H) : False := by
      apply hnotG
      apply Finset.mem_biUnion.mpr
      refine ⟨i,hH',mem_exts.mpr ⟨(mem_exts.mp hX).1, ?_⟩⟩
      exact Finset.insert_subset hi (mem_exts.mp hX).2
    have hxb : X ∉ B := by
      intro hmem
      apply hxa
      apply Finset.Subset.antisymm _ (mem_exts.mp hX).2
      intro i hi
      by_contra hia
      exact havoid hi (Finset.mem_biUnion.mpr ⟨X,hmem,Finset.mem_sdiff.mpr ⟨hi,hia⟩⟩)
    refine ⟨insert X B, Finset.insert_subset hX hB, by simp [hxb,hcard], ?_⟩
    intro Y hY Z hZ hyz i hiY hiZ
    rcases Finset.mem_insert.mp hY with heY | hy
    · subst Y
      rcases Finset.mem_insert.mp hZ with heZ | hz
      · exact False.elim (hyz heZ.symm)
      · by_contra hia
        exact havoid hiY (Finset.mem_biUnion.mpr ⟨Z,hz,Finset.mem_sdiff.mpr ⟨hiZ,hia⟩⟩)
    · rcases Finset.mem_insert.mp hZ with heZ | hz
      · subst Z
        by_contra hia
        exact havoid hiZ (Finset.mem_biUnion.mpr ⟨Y,hy,Finset.mem_sdiff.mpr ⟨hiY,hia⟩⟩)
      · exact hsep Y hy Z hz hyz i hiY hiZ

private theorem findFlower {q l p : ℕ} (hl : 0 < l) (hp : 0 < p)
    (F : Family q) (hw : Narrow F l) (hd : (l*p)^l < F.card) :
    ∃ A : Term q, ∃ B ⊆ extensions F A, B.card = p ∧ Separated A B := by
  classical
  have go : ∀ r (A : Term q), A.card+r = l →
      (l*p)^r < (extensions F A).card →
      ∃ C : Term q, ∃ B ⊆ extensions F C, B.card = p ∧ Separated C B := by
    intro r
    induction r with
    | zero =>
      intro A ha he
      have hsub : extensions F A ⊆ {A} := by
        intro X hX
        obtain ⟨hx,hax⟩ := mem_exts.mp hX
        have hle : X.card ≤ A.card := by simpa using (hw X hx).trans (by omega : l ≤ A.card)
        have heq : A = X := Finset.eq_of_subset_of_card_le hax hle
        simp [heq]
      have hh := Finset.card_le_card hsub
      simp at he hh
      omega
    | succ r ih =>
      intro A ha he
      by_cases hex : ∃ i ∉ A, (l*p)^r < (extensions F (insert i A)).card
      · obtain ⟨i,hi,hlarge⟩ := hex
        apply ih (insert i A) _ hlarge
        rw [Finset.card_insert_of_notMem hi]
        omega
      · have hs : ∀ i ∉ A, (extensions F (insert i A)).card ≤ (l*p)^r := by
          intro i hi
          exact le_of_not_gt (fun hh => hex ⟨i,hi,hh⟩)
        exact ⟨A, packCore hl hp F A hw he hs⟩
  apply go l ∅ (by simp)
  simpa [extensions] using hd

private def Reduced {q c : ℕ} (F G : Family q) (N : Finset (Colour q c))
    (l p : ℕ) : Prop :=
  Narrow G l ∧ G.card ≤ (l*p)^l ∧
  2^p * N.card ≤ F.card * c^q ∧
  (∀ K, Plus F K → Plus G K) ∧
  (∀ χ, χ ∉ N → Minus G χ → Minus F χ)

private theorem compress {q c l p : ℕ} (hl : 0 < l) (hp : 2 ≤ p)
    (hc : 0 < c) (hcl : l*(l-1) ≤ c) (F : Family q) (hw : Narrow F l) :
    ∃ G N, Reduced F G (N : Finset (Colour q c)) l p := by
  classical
  suffices go : ∀ n (H : Family q), H.card = n → Narrow H l →
      ∃ G N, Reduced H G (N : Finset (Colour q c)) l p by
    exact go F.card F rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hn hwidth
    by_cases hcard : H.card ≤ (l*p)^l
    · exact ⟨H,∅,hwidth,hcard,by simp,fun _ h => h,fun _ _ h => h⟩
    · obtain ⟨A,B,hB,hpB,hsep⟩ :=
        findFlower hl (by omega : 0 < p) H hwidth (lt_of_not_ge hcard)
      have hsub : B ⊆ H := by
        intro X hx
        exact (mem_exts.mp (hB hx)).1
      have hA (X) (hx : X ∈ B) : A ⊆ X := (mem_exts.mp (hB hx)).2
      have hbpos : 0 < B.card := by omega
      obtain ⟨X,hX⟩ := Finset.card_pos.mp hbpos
      let J := insert A (H \ B)
      have hjw : Narrow J l := by
        intro Y hy
        rcases Finset.mem_insert.mp hy with he | hrest
        · subst Y
          exact (Finset.card_le_card (hA X hX)).trans (hwidth X (hsub hX))
        · exact hwidth Y (Finset.mem_sdiff.mp hrest).1
      have hjlt : J.card < n := by
        have h1 := Finset.card_insert_le A (H \ B)
        have h2 := Finset.card_sdiff_of_subset hsub
        have h3 := Finset.card_le_card hsub
        change (insert A (H \ B)).card < n
        omega
      obtain ⟨G,N,hgw,hgm,hcost,hplus,hminus⟩ := ih J.card hjlt J rfl hjw
      let E := stain c A B
      have hE : 2^p * E.card ≤ c^q := by
        simpa only [hpB] using
          stainCount hc hcl A B (fun Y hy => hwidth Y (hsub hy)) hsep
      refine ⟨G,N ∪ E,hgw,hgm,?_,?_,?_⟩
      · calc
          2^p * (N ∪ E).card ≤ 2^p*N.card + 2^p*E.card := unionBound _ _ _
          _ ≤ J.card*c^q + c^q := Nat.add_le_add hcost hE
          _ = (J.card+1)*c^q := by ring
          _ ≤ H.card*c^q := Nat.mul_le_mul_right _ (by omega)
      · intro K hk
        obtain ⟨Y,hy,hyK⟩ := hk
        apply hplus
        by_cases hYB : Y ∈ B
        · exact ⟨A,Finset.mem_insert_self _ _,(hA Y hYB).trans hyK⟩
        · exact ⟨Y,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hy,hYB⟩),hyK⟩
      · intro χ hχ hg
        have hnχ : χ ∉ N := fun h => hχ (Finset.mem_union_left _ h)
        obtain ⟨Y,hy,hclean⟩ := hminus χ hnχ hg
        rcases Finset.mem_insert.mp hy with he | hrest
        · subst Y
          by_contra hfail
          apply hχ
          apply Finset.mem_union_right
          apply mem_stain.mpr
          exact ⟨hclean, fun Z hz hf => hfail ⟨Z,hsub hz,hf⟩⟩
        · exact ⟨Y,(Finset.mem_sdiff.mp hrest).1,hclean⟩

structure Params where
  q : ℕ
  k : ℕ
  l : ℕ
  c : ℕ
  p : ℕ

namespace Params

def M (d : Params) := (d.l*d.p)^d.l
def W (d : Params) := (d.q/d.k)^d.l

structure Regular (d : Params) : Prop where
  hk : 0 < d.k
  hkq : d.k ≤ d.q
  hl : 2 ≤ d.l
  hp : 2 ≤ d.p
  hc : 0 < d.c
  hcl : d.l*(d.l-1) ≤ d.c

private theorem Mtwo (d : Params) (h : Regular d) : 2 ≤ d.M := by
  have hl := h.hl
  have hp := h.hp
  have hb : 2 ≤ d.l*d.p := by nlinarith
  have hh : (d.l*d.p)^1 ≤ (d.l*d.p)^d.l :=
    Nat.pow_le_pow_right (by omega) (by omega)
  change 2 ≤ (d.l*d.p)^d.l
  exact hb.trans (by simpa only [pow_one] using hh)

structure Loss (d : Params) where
  pos : Family d.q
  neg : Finset (Colour d.q d.c)

def zeroLoss (d : Params) : Loss d := ⟨∅,∅⟩

noncomputable def merge {d : Params} (e u : Loss d) : Loss d := by
  classical
  exact ⟨e.pos ∪ u.pos, e.neg ∪ u.neg⟩

def Cost {d : Params} (e : Loss d) (t : ℕ) : Prop :=
  d.W*e.pos.card ≤ t*(pool d.q d.k).card ∧ 2^d.p*e.neg.card ≤ t*d.c^d.q

private theorem addCost {d : Params} {e u : Loss d} {s t : ℕ}
    (he : Cost e s) (hu : Cost u t) : Cost (merge e u) (s+t) := by
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_6
  classical
  constructor
  · exact (unionBound d.W e.pos u.pos).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add he.1 hu.1)
  · exact (unionBound (2^d.p) e.neg u.neg).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add he.2 hu.2)

private theorem wm__gh_jkivilin_c7a04c3b_6 : True := trivial

structure Signal (d : Params) where
  fam : Family d.q
  pos : Term d.q → Bool
  neg : Colour d.q d.c → Bool

def Good {d : Params} (e : Loss d) (a : Signal d) : Prop :=
  Narrow a.fam d.l ∧ a.fam.card ≤ d.M ∧
  (∀ K ∈ pool d.q d.k, K ∉ e.pos → a.pos K = true → Plus a.fam K) ∧
  (∀ χ, χ ∉ e.neg → Minus a.fam χ → a.neg χ = true)

private theorem weaken {d : Params} {e : Loss d} (u : Loss d)
    {a : Signal d} (h : Good e a) : Good (merge e u) a := by
  classical
  exact ⟨h.1,h.2.1,
    fun K hK hn => h.2.2.1 K hK (fun he => hn (Finset.mem_union_left _ he)),
    fun χ hn => h.2.2.2 χ (fun he => hn (Finset.mem_union_left _ he))⟩

private def bop (a x y : Bool) : Bool :=
  if a then x && y else x || y

private def joinP (a : Bool) (P Q : Prop) : Prop :=
  if a then P ∧ Q else P ∨ Q

private theorem bop_true (a x y : Bool) :
    bop a x y = true ↔ joinP a (x = true) (y = true) := by
  cases a <;> cases x <;> cases y <;> simp [bop, joinP]

private theorem join_mono (a : Bool) {P Q R S : Prop}
    (hp : P → R) (hq : Q → S) : joinP a P Q → joinP a R S := by
  cases a <;> simp only [joinP, Bool.false_eq_true, if_false, if_true]
  · exact Or.imp hp hq
  · exact And.imp hp hq

private theorem rawGate (d : Params) (h : Regular d) (a : Bool)
    (F G : Family d.q) (hf : Narrow F d.l) (hg : Narrow G d.l)
    (hfM : F.card ≤ d.M) (hgM : G.card ≤ d.M) :
    ∃ R : Family d.q, ∃ E : Family d.q,
      Narrow R d.l ∧ R.card ≤ d.M^2 ∧
      d.W*E.card ≤ d.M^2*(pool d.q d.k).card ∧
      (∀ K ∈ pool d.q d.k, K ∉ E →
        joinP a (Plus F K) (Plus G K) → Plus R K) ∧
      (∀ χ : Colour d.q d.c, Minus R χ →
        joinP a (Minus F χ) (Minus G χ)) := by
  classical
  cases a with
  | false =>
    refine ⟨F ∪ G,∅,?_,?_,by simp,?_,?_⟩
    · intro X hX
      exact (Finset.mem_union.mp hX).elim (hf X) (hg X)
    · have htwo := Mtwo d h
      have hsum := Finset.card_union_le F G
      have hh := Nat.mul_le_mul_right d.M htwo
      nlinarith
    · intro K hK hE hpass
      rcases (show Plus F K ∨ Plus G K from hpass) with ⟨X,hX,hs⟩ | ⟨X,hX,hs⟩
      · exact ⟨X,Finset.mem_union_left _ hX,hs⟩
      · exact ⟨X,Finset.mem_union_right _ hX,hs⟩
    · intro χ hpass
      obtain ⟨X,hX,hc⟩ := hpass
      rcases Finset.mem_union.mp hX with hF | hG
      · exact Or.inl ⟨X,hF,hc⟩
      · exact Or.inr ⟨X,hG,hc⟩
  | true =>
    let T := (F ×ˢ G).image fun z => z.1 ∪ z.2
    let R := T.filter fun X => X.card ≤ d.l
    let H := T.filter fun X => d.l < X.card
    let E := H.biUnion fun X => extensions (pool d.q d.k) X
    have hT : T.card ≤ d.M^2 := by
      calc
        T.card ≤ (F ×ˢ G).card := Finset.card_image_le
        _ ≤ d.M^2 := by
          rw [Finset.card_product, pow_two]
          exact Nat.mul_le_mul hfM hgM
    have hH : H.card ≤ d.M^2 := (Finset.card_filter_le _ _).trans hT
    have hb : 0 < d.q / d.k := Nat.div_pos h.hkq h.hk
    refine ⟨R,E,(fun X hX => (Finset.mem_filter.mp hX).2),
      (Finset.card_filter_le _ _).trans hT,?_,?_,?_⟩
    · have hh := countCover E H (fun X => extensions (pool d.q d.k) X)
          d.W (pool d.q d.k).card (fun K hK => Finset.mem_biUnion.mp hK) (by
            intro X hX
            have hlarge := (Finset.mem_filter.mp hX).2
            have hpow : d.W ≤ (d.q/d.k)^X.card :=
              Nat.pow_le_pow_right hb (by omega)
            exact (Nat.mul_le_mul_right _ hpow).trans (plusCount h.hk X))
      exact hh.trans (Nat.mul_le_mul_right _ hH)
    · intro K hk hE hpass
      obtain ⟨⟨X,hX,hx⟩,⟨Y,hY,hy⟩⟩ :=
        (show Plus F K ∧ Plus G K from hpass)
      have ht : X ∪ Y ∈ T := Finset.mem_image.mpr
        ⟨(X,Y),Finset.mem_product.mpr ⟨hX,hY⟩,rfl⟩
      have hs : X ∪ Y ⊆ K := Finset.union_subset hx hy
      have hsize : (X ∪ Y).card ≤ d.l := by
        by_contra! hgt
        exact hE (Finset.mem_biUnion.mpr ⟨X ∪ Y,
          Finset.mem_filter.mpr ⟨ht,hgt⟩, mem_exts.mpr ⟨hk,hs⟩⟩)
      exact ⟨X ∪ Y,Finset.mem_filter.mpr ⟨ht,hsize⟩,hs⟩
    · intro χ hpass
      obtain ⟨U,hU,hc⟩ := hpass
      obtain ⟨⟨X,Y⟩,hxy,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hU).1
      change X ∪ Y = U at he
      subst U
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      exact And.intro ⟨X,hx,clean_sub Finset.subset_union_left hc⟩
        ⟨Y,hy,clean_sub Finset.subset_union_right hc⟩

private def combined {d : Params} (a : Bool) (F : Family d.q)
    (x y : Signal d) : Signal d :=
  ⟨F,fun K => bop a (x.pos K) (y.pos K),
     fun χ => bop a (x.neg χ) (y.neg χ)⟩

private theorem combine {d : Params} (h : Regular d) (a : Bool)
    (e : Loss d) (x y : Signal d) (hx : Good e x) (hy : Good e y) :
    ∃ F u, Cost u (d.M^2) ∧ Good (merge e u) (combined a F x y) := by
  classical
  obtain ⟨R,E,hr,hrM,hE,hrp,hrn⟩ :=
    rawGate d h a x.fam y.fam hx.1 hy.1 hx.2.1 hy.2.1
  obtain ⟨F,N,hf,hM,hN,hp,hn⟩ :=
    compress (by have hh := h.hl; omega) h.hp h.hc h.hcl R hr
  let u : Loss d := ⟨E,N⟩
  refine ⟨F,u,⟨hE,hN.trans (Nat.mul_le_mul_right _ hrM)⟩,hf,hM,?_,?_⟩
  · intro K hK hnot hv
    have hne : K ∉ e.pos := fun hh => hnot (Finset.mem_union_left _ hh)
    have hnu : K ∉ E := fun hh => hnot (Finset.mem_union_right _ hh)
    apply hp
    apply hrp K hK hnu
    exact join_mono a (hx.2.2.1 K hK hne) (hy.2.2.1 K hK hne)
      ((bop_true _ _ _).mp hv)
  · intro χ hnot hpass
    have hne : χ ∉ e.neg := fun hh => hnot (Finset.mem_union_left _ hh)
    have hnu : χ ∉ N := fun hh => hnot (Finset.mem_union_right _ hh)
    apply (bop_true _ _ _).mpr
    exact join_mono a (hx.2.2.2 χ hne) (hy.2.2.2 χ hne)
      (hrn χ (hn χ hnu hpass))

private def constSig (d : Params) (a : Bool) : Signal d :=
  ⟨if a then {∅} else ∅,fun _ => a,fun _ => a⟩

private theorem constGood {d : Params} (h : Regular d) (e : Loss d) (a : Bool) :
    Good e (constSig d a) := by
  have htwo := Mtwo d h
  cases a <;>
    simp [Good, constSig, Narrow, Plus, Minus, Clean] <;> omega

private theorem readGood {α : Type*} {P : α → Prop} (xs : List α) (z : α)
    (hz : P z) (hx : ∀ x ∈ xs, P x) (i : ℕ) : P (xs.getD i z) := by
  induction xs generalizing i with
  | nil => simpa [List.getD] using hz
  | cons x xs ih =>
    cases i with
    | zero => simpa [List.getD] using hx x (by simp)
    | succ i =>
      simpa [List.getD] using ih (fun y hy => hx y (by simp [hy])) i

private theorem mapRead {α β : Type*} (f : α → β) (xs : List α) (i : ℕ) (z : α) :
    f (xs.getD i z) = (xs.map f).getD i (f z) := by
  induction xs generalizing i with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private def opOf : Bool → GateOp
  | true => GateOp.and
  | false => GateOp.or

private theorem padEval (a : Bool) (xs : List Bool) (hlen : xs.length ≤ 2) :
    bop a (xs.getD 0 a) (xs.getD 1 a) = (opOf a).eval xs := by
  cases xs with
  | nil => cases a <;> rfl
  | cons x xs =>
    cases xs with
    | nil => cases a <;> cases x <;> rfl
    | cons y xs =>
      cases xs with
      | nil => cases a <;> cases x <;> cases y <;> rfl
      | cons z zs => simp at hlen

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem simulation {d : Params} (h : Regular d) (o : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, (∃ a, g.op = opOf a) ∧ g.inputs.length ≤ 2)
    (w : List (Signal d)) (e : Loss d) (t : ℕ)
    (hw : ∀ x ∈ w, Good e x) (he : Cost e t) :
    ∃ z : Signal d, ∃ u : Loss d,
      Good u z ∧ Cost u (t + gs.length*d.M^2) ∧
      (∀ K, z.pos K = (gs.foldl step (w.map fun x => x.pos K)).getD o false) ∧
      (∀ χ, z.neg χ = (gs.foldl step (w.map fun x => x.neg χ)).getD o false) := by
  classical
  induction gs generalizing w e t with
  | nil =>
    let z := w.getD o (constSig d false)
    refine ⟨z,e,readGood w _ (constGood h e false) hw o,by simpa using he,?_,?_⟩
    · intro K
      exact mapRead (fun x : Signal d => x.pos K) w o _
    · intro χ
      exact mapRead (fun x : Signal d => x.neg χ) w o _
  | cons g gs ih =>
    obtain ⟨⟨a,ha⟩,hlen⟩ := hgs g (by simp)
    let args := g.inputs.map fun i => w.getD i (constSig d false)
    have hargs : ∀ x ∈ args, Good e x := by
      intro x hx
      obtain ⟨i,hi,heq⟩ := List.mem_map.mp hx
      subst x
      exact readGood w _ (constGood h e false) hw i
    let x := args.getD 0 (constSig d a)
    let y := args.getD 1 (constSig d a)
    obtain ⟨F,u,hu,hz⟩ := combine h a e x y
      (readGood args _ (constGood h e a) hargs 0)
      (readGood args _ (constGood h e a) hargs 1)
    let z := combined a F x y
    have hw' : ∀ s ∈ w ++ [z], Good (merge e u) s := by
      intro s hs
      rcases List.mem_append.mp hs with ho | hn
      · exact weaken u (hw s ho)
      · have hh : s = z := by simpa using hn
        exact hh ▸ hz
    have project (f : Signal d → Bool)
        (hf : ∀ b, f (constSig d b) = b)
        (hzf : f z = bop a (f x) (f y)) :
        (w ++ [z]).map f = step (w.map f) g := by
      have hmap : args.map f = g.inputs.map fun i => (w.map f).getD i false := by
        simp only [args, List.map_map]
        apply congrArg (fun v : ℕ → Bool => g.inputs.map v)
        funext i
        simpa [Function.comp_def, hf] using mapRead f w i (constSig d false)
      have hv : f z = g.op.eval (g.inputs.map fun i => (w.map f).getD i false) := by
        have hlen' : (args.map f).length ≤ 2 := by simpa [args] using hlen
        rw [hzf]
        dsimp only [x,y]
        rw [mapRead f args 0 (constSig d a), mapRead f args 1 (constSig d a),
          hf a, padEval a (args.map f) hlen', ← ha, hmap]
      simp [step,hv]
    obtain ⟨s,v,hs,hcost,hp,hn⟩ := ih
      (fun g' hg' => hgs g' (by simp [hg'])) (w ++ [z]) (merge e u)
      (t+d.M^2) hw' (addCost he hu)
    refine ⟨s,v,hs,?_,?_,?_⟩
    · have hh : t + (g::gs).length*d.M^2 = (t+d.M^2)+gs.length*d.M^2 := by
        simp only [List.length_cons, Nat.add_mul, one_mul]
        omega
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_7
      rwa [hh]
    · intro K
      simpa only [project (fun b => b.pos K) (fun _ => rfl) rfl,
        List.foldl_cons] using hp K
    · intro χ
      simpa only [project (fun b => b.neg χ) (fun _ => rfl) rfl,
        List.foldl_cons] using hn χ

end Params

private theorem wm__gh_jkivilin_c7a04c3b_7 : True := trivial

def tri (n : ℕ) := n*(n-1)/2

private theorem tri_succ (n : ℕ) : tri (n+1) = tri n+n := by
  cases n with
  | zero => decide
  | succ n =>
    change ((n+1+1)*(n+1))/2 = ((n+1)*n)/2+(n+1)
    have he : (n+1+1)*(n+1) = (n+1)*n+2*(n+1) := by ring
    rw [he]
    omega

private theorem tri_mono {a b : ℕ} (hab : a ≤ b) : tri a ≤ tri b := by
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private theorem row_lt {i j b : ℕ} (hij : i < j) (hjb : j < b) :
    tri j + i < tri b := by
  have hh := tri_mono (show j+1 ≤ b from hjb)
  rw [tri_succ] at hh
  omega

private def code {q : ℕ} (z : Fin q × Fin q) : ℕ := tri z.2.val + z.1.val

private theorem code_inj {q : ℕ} {z w : Fin q × Fin q}
    (hz : z.1 < z.2) (hw : w.1 < w.2) (he : code z = code w) : z = w := by
  have hz' : z.1.val < z.2.val := hz
  have hw' : w.1.val < w.2.val := hw
  dsimp only [code] at he
  have hj : z.2.val = w.2.val := by
    rcases lt_trichotomy z.2.val w.2.val with hlt | heq | hgt
    · have hh := row_lt hz' hlt
      omega
    · exact heq
    · have hh := row_lt hw' hgt
      omega
  rw [hj] at he
  exact Prod.ext (Fin.ext (Nat.add_left_cancel he)) (Fin.ext hj)

noncomputable def inputFam (q i : ℕ) : Family q := by
  classical
  exact if h : ∃ z : Fin q × Fin q, z.1 < z.2 ∧ code z = i
    then {{h.choose.1,h.choose.2}} else ∅

private theorem pairFam {q : ℕ} (i j : Fin q) (hij : i < j) :
    inputFam q (tri j.val+i.val) = {{i,j}} := by
  classical
  unfold inputFam
  split
  next h =>
    have he : h.choose = (i,j) :=
      code_inj h.choose_spec.1 hij h.choose_spec.2
    rw [he]
  next h => exact False.elim (h ⟨(i,j),hij,rfl⟩)

noncomputable def positiveBits {q : ℕ} (K : Term q) : Fin (tri q) → Bool := by
  classical
  exact fun i => decide (Plus (inputFam q i.val) K)

noncomputable def negativeBits {q c : ℕ} (χ : Colour q c) : Fin (tri q) → Bool := by
  classical
  exact fun i => decide (Minus (inputFam q i.val) χ)

private theorem readFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (List.ofFn f).getD i.val false = f i := by
  simp [List.getD, i.isLt]

theorem positiveEdge {q : ℕ} (K : Term q) (i j : Fin q)
    (hi : i ∈ K) (hj : j ∈ K) (hij : i.val < j.val) :
    (List.ofFn (positiveBits K)).getD (tri j.val+i.val) false = true := by
  classical
  let t : Fin (tri q) := ⟨tri j.val+i.val,row_lt hij j.isLt⟩
  rw [show tri j.val+i.val = t.val from rfl, readFn]
  simp [positiveBits,t,pairFam i j hij,Plus,pair_subset hi hj]

theorem negativeEdge {q c : ℕ} (χ : Colour q c) (i j : Fin q)
    (hij : i.val < j.val) :
    (List.ofFn (negativeBits χ)).getD (tri j.val+i.val) false = decide (χ i ≠ χ j) := by
  classical
  let t : Fin (tri q) := ⟨tri j.val+i.val,row_lt hij j.isLt⟩
  rw [show tri j.val+i.val = t.val from rfl, readFn]
  have hne : i ≠ j := ne_of_lt (show i < j from hij)
  simp [negativeBits,t,pairFam i j hij,Minus,clean_pair χ hne]

private noncomputable def leaf (d : Params) (i : Fin (tri d.q)) : Params.Signal d :=
  ⟨inputFam d.q i.val,fun K => positiveBits K i,fun χ => negativeBits χ i⟩

private theorem leafGood (d : Params) (h : Params.Regular d) (i : Fin (tri d.q)) :
    Params.Good (Params.zeroLoss d) (leaf d i) := by
  classical
  have htwo := Params.Mtwo d h
  refine ⟨?_,?_,?_,?_⟩
  · change Narrow (inputFam d.q i.val) d.l
    unfold inputFam
    split
    next he =>
      intro X hX
      have hh := Finset.mem_singleton.mp hX
      subst X
      have hc := Finset.card_insert_le he.choose.1 ({he.choose.2} : Term d.q)
      have hl := h.hl
      simp only [Finset.card_singleton] at hc
      omega
    next he => simp [Narrow]
  · change (inputFam d.q i.val).card ≤ d.M
    unfold inputFam
    split <;> simp <;> omega
  · intro K hK hnot hpass
    simpa [leaf,positiveBits] using hpass
  · intro χ hnot hpass
    simpa [leaf,negativeBits] using hpass

private theorem circuitRep (d : Params) (h : Params.Regular d) (D : Circuit)
    (hm : MustNegate.Monotone2 D) :
    ∃ z : Params.Signal d, ∃ e : Params.Loss d,
      Params.Good e z ∧ Params.Cost e (D.size*d.M^2) ∧
      (∀ K, z.pos K = D.eval (List.ofFn (positiveBits K))) ∧
      (∀ χ, z.neg χ = D.eval (List.ofFn (negativeBits χ))) := by
  classical
  let w := List.ofFn (leaf d)
  have hw : ∀ x ∈ w, Params.Good (Params.zeroLoss d) x := by
    intro x hx
    obtain ⟨i,he⟩ := List.mem_ofFn.mp hx
    subst x
    exact leafGood d h i
  have hgs : ∀ g ∈ D.gates, (∃ a, g.op = Params.opOf a) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨hop,hlen⟩ := hm g hg
    have hor : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hop
    exact ⟨hor.elim (fun he => ⟨true,he⟩) (fun he => ⟨false,he⟩),hlen⟩
  obtain ⟨z,e,hz,he,hp,hn⟩ := Params.simulation h D.output D.gates hgs w
    (Params.zeroLoss d) 0 hw (by simp [Params.Cost,Params.zeroLoss])
  have hstep : Params.step = fun (ws : List Bool) (g : Gate) =>
      ws ++ [g.op.eval (g.inputs.map fun i => ws[i]?.getD false)] := by
    funext ws g
    simp [Params.step, List.getD]
  refine ⟨z,e,hz,by simpa [Circuit.size] using he,?_,?_⟩
  · intro K
    simpa [w,leaf,List.map_ofFn,Circuit.eval,Circuit.wires,hstep,
      Function.comp_def] using hp K
  · intro χ
    simpa [w,leaf,List.map_ofFn,Circuit.eval,Circuit.wires,hstep,
      Function.comp_def] using hn χ

private theorem incompatible (d : Params) (h : Params.Regular d) (D : Circuit)
    (hm : MustNegate.Monotone2 D) (S : Finset (Colour d.q d.c))
    (hS : 8*S.card ≤ 3*d.c^d.q)
    (hp : ∀ K ∈ pool d.q d.k, D.eval (List.ofFn (positiveBits K)) = true)
    (hn : ∀ χ ∉ S, D.eval (List.ofFn (negativeBits χ)) = false)
    (ht : D.size*d.M^2 < d.W) (ht' : 8*(D.size*d.M^2) < 2^d.p) : False := by
  classical
  obtain ⟨z,e,hz,he,hpos,hneg⟩ := circuitRep d h D hm
  let P := pool d.q d.k
  let T := d.c^d.q
  have hPc : 0 < P.card := by
    simpa [P,pool] using (Nat.choose_pos h.hkq)
  have hTc : 0 < T := pow_pos h.hc _
  have hE : e.pos.card < P.card := by
    by_contra! hbad
    have hh := Nat.mul_le_mul_left d.W hbad
    have hh' := Nat.mul_lt_mul_of_pos_right ht hPc
    have hcost := he.1
    change d.W*e.pos.card ≤ D.size*d.M^2*P.card at hcost
    omega
  have hex : ∃ K ∈ P, K ∉ e.pos := by
    by_contra! hsub
    exact (not_le_of_gt hE) (Finset.card_le_card (show P ⊆ e.pos from hsub))
  obtain ⟨K,hK,hok⟩ := hex
  obtain ⟨X,hX,hXK⟩ := hz.2.2.1 K hK hok ((hpos K).trans (hp K hK))
  let U : Finset (Colour d.q d.c) := Finset.univ
  let B := U.filter fun χ => ¬ Clean χ X
  have hU : U.card = T := by simp [U,T]
  have hB : 2*B.card ≤ T := by
    rw [← hU]
    apply halve h.hc h.hcl U ∅ X (hz.1 X hX)
    · intro χ hχ
      simp [Clean]
    · intro χ hχ i hi hiA v
      exact Finset.mem_univ _
  have hN : 8*e.neg.card < T := by
    have hh := Nat.mul_le_mul_left 8 he.2
    have hh' := Nat.mul_lt_mul_of_pos_right ht' hTc
    have hp2 : 0 < 2^d.p := by positivity
    by_contra! hbad
    have hh'' := Nat.mul_le_mul_left (2^d.p) hbad
    change 8*(2^d.p*e.neg.card) ≤ 8*(D.size*d.M^2*T) at hh
    nlinarith only [hh,hh',hh'']
  have hsub : U ⊆ B ∪ (S ∪ e.neg) := by
    intro χ hχ
    by_cases hclean : Clean χ X
    · by_cases hs : χ ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hs)
      · by_cases hne : χ ∈ e.neg
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hne)
        · have hv := hz.2.2.2 χ hne ⟨X,hX,hclean⟩
          have hf := (hneg χ).trans (hn χ hs)
          rw [hf] at hv
          contradiction
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hχ,hclean⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le B (S ∪ e.neg)
  have h3 := Finset.card_union_le S e.neg
  change 8*S.card ≤ 3*T at hS
  omega

theorem floorBound (q k l c : ℕ) (D : Circuit)
    (hl : 2 ≤ l) (hcl : l*(l-1) ≤ c)
    (hm : MustNegate.Monotone2 D) (S : Finset (Colour q c))
    (hS : 8*S.card ≤ 3*c^q)
    (hp : ∀ K ∈ pool q k, D.eval (List.ofFn (positiveBits K)) = true)
    (hn : ∀ χ ∉ S, D.eval (List.ofFn (negativeBits χ)) = false) :
    (q / (4*k*l^4*(Nat.log 2 q+1)^2))^l ≤ D.size := by
  classical
  have hlpos : 0 < l := by omega
  by_cases hk0 : k = 0
  · subst k
    simp [Nat.zero_pow hlpos]
  have hk : 0 < k := by omega
  let L := Nat.log 2 q+1
  let p := 2*l*L
  let m := l*p
  let a := q/(4*k*l^4*L^2)
  let d : Params := ⟨q,k,l,c,p⟩
  have hL : 0 < L := Nat.succ_pos _
  have hp2 : 2 ≤ p := by
    dsimp [p]
    have hh := Nat.mul_le_mul_left (2*l) (show 1 ≤ L by omega)
    omega
  have hm2 : 2 ≤ m := by dsimp [m]; nlinarith
  have hden : 4*k*l^4*L^2 = k*m^2 := by dsimp [m,p]; ring
  by_contra hfloor
  have hsmall : D.size < a^l := lt_of_not_ge hfloor
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, Nat.zero_pow hlpos] at hsmall
    exact (Nat.not_lt_zero _) hsmall
  have hprod : a*(k*m^2) ≤ q := by
    have hh := Nat.div_mul_le_self q (4*k*l^4*L^2)
    change a*(4*k*l^4*L^2) ≤ q at hh
    rwa [hden] at hh
  have hbase : a*m^2 ≤ q/k := by
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_8
    apply (Nat.le_div_iff_mul_le hk).mpr
    calc
      a*m^2*k = a*(k*m^2) := by ring
      _ ≤ q := hprod
  have hmpos : 0 < m^2 := pow_pos (by omega) _
  have hkq : k ≤ q := by
    have h1 := Nat.mul_le_mul_left k (show 1 ≤ m^2 by omega)
    have h2 := Nat.mul_le_mul_right (k*m^2) (show 1 ≤ a by omega)
    omega
  have hcost : D.size*d.M^2 < d.W := by
    have hM : 0 < d.M^2 := by
      change 0 < (m^l)^2
      positivity
    calc
      D.size*d.M^2 < a^l*d.M^2 := Nat.mul_lt_mul_of_pos_right hsmall hM
      _ = (a*m^2)^l := by
        change a^l*(m^l)^2 = (a*m^2)^l
        rw [mul_pow a (m^2) l, ← pow_mul m l 2, ← pow_mul m 2 l,
          Nat.mul_comm l 2]
      _ ≤ _ := Nat.pow_le_pow_left hbase l
  have hq : q < 2^L := by
    dsimp [L]
    first | exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) q | exact?
  have hq2 : 2 ≤ q := by
    have hh := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    have h1 := Nat.mul_le_mul_right (m^2) (show 1 ≤ k by omega)
    have h2 := Nat.mul_le_mul_right (k*m^2) (show 1 ≤ a by omega)
    rw [← pow_two] at hh
    omega
  have hL2 : 2 ≤ L := by
    by_contra! hbad
    have he : L = 1 := by omega
    rw [he,pow_one] at hq
    omega
  have hlL : 3 ≤ L*l := by nlinarith
  have h8 : 8 ≤ 2^(L*l) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hlL
  have hW : d.W ≤ 2^(L*l) := by
    change (q/k)^l ≤ _
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.div_le_self q k).trans hq.le) l
  have hnegcost : 8*(D.size*d.M^2) < 2^p := by
    calc
      8*(D.size*d.M^2) < 8*d.W := Nat.mul_lt_mul_of_pos_left hcost (by decide)
      _ ≤ 2^(L*l)*2^(L*l) := Nat.mul_le_mul h8 hW
      _ = 2^p := by rw [← pow_add]; congr 1 <;> dsimp [p] <;> ring
  have hc : 0 < c := by
    have hh : 0 < l*(l-1) := Nat.mul_pos hlpos (by omega)
    omega
  have hr : Params.Regular d := ⟨hk,hkq,hl,hp2,hc,hcl⟩
  exact incompatible d hr D hm S hS hp hn hcost hnegcost

end MustNegate.Floor.MonotoneBound

namespace MustNegate.Floor

private theorem wm__gh_jkivilin_c7a04c3b_8 : True := trivial

theorem MonotoneBound :
∀ (q k l c : ℕ) (D : NBCircuits.Circuit),
  2 ≤ l → l * (l - 1) ≤ c →
  MustNegate.Monotone2 D →
  (∀ x : Fin (q * (q - 1) / 2) → Bool,
    (∃ K : Finset (Fin q), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
    D.eval (List.ofFn x) = true) →
  (∃ S : Finset (Fin q → Fin c), 8 * S.card ≤ 3 * c ^ q ∧
    ∀ χ : Fin q → Fin c, χ ∉ S → ∀ x : Fin (q * (q - 1) / 2) → Bool,
      (∀ i j : Fin q, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = decide (χ i ≠ χ j)) →
      D.eval (List.ofFn x) = false) →
  (q / (4 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l ≤ D.size := by
  intro q k l c D hl hcl hm hp hn
  obtain ⟨S,hS,hr⟩ := hn
  apply MustNegate.Floor.MonotoneBound.floorBound q k l c D hl hcl hm S hS
  · intro K hK
    apply hp
    refine ⟨K,MustNegate.Floor.MonotoneBound.mem_pool.mp hK,?_⟩
    intro i hi j hj hij
    exact MustNegate.Floor.MonotoneBound.positiveEdge K i j hi hj hij
  · intro χ hχ
    apply hr χ hχ
    intro i j hij
    exact MustNegate.Floor.MonotoneBound.negativeEdge χ i j hij

end MustNegate.Floor

/-!
# A template for three-colouring must negate (work in progress)

Part A1: the run of a NOT-free template, bit by bit. `maskOf_testBit` is pasted from the merged file
`Outside/L_lib_25496.lean` (there credited to hbdaniels, PR 214556).
-/

namespace MustNegate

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

/-- A rule list without NOT. -/
def NotFree : List Rule → Prop
  | [] => True
  | .not _ :: _ => False
  | _ :: rest => NotFree rest

/-- A relation as a function of the tuple. -/
abbrev Rel := ℕ → Bool

def getB (l : List Rel) (i : ℕ) : Rel := l.getD (i - 1) (fun _ => false)

/-- One rule, bit by bit; `A` is the adjacency of the graph. -/
def evalB (n r : ℕ) (A : ℕ → ℕ → Bool) (prv cur : List Rel) : Rule → Rel
  | .E a b => fun t => decide (t < n ^ r) && A (dig n t a) (dig n t b)
  | .eq a b => fun t => decide (t < n ^ r) && (dig n t a == dig n t b)
  | .lt a b => fun t => decide (t < n ^ r) && decide (dig n t a < dig n t b)
  | .and i k => fun t => getB cur i t && getB cur k t
  | .or i k => fun t => getB cur i t || getB cur k t
  | .not _ => fun _ => false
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

lemma evalRule_bits (n r m : ℕ) (prv cur : List ℕ) (rl : Rule) (h : ∀ i, rl ≠ .not i) :
    (evalRule n r m prv cur rl).testBit =
      evalB n r (adj m) (prv.map Nat.testBit) (cur.map Nat.testBit) rl := by
  funext t
  cases rl with
  | E a b => simp [evalRule, evalB, maskOf_testBit]
  | eq a b => simp [evalRule, evalB, maskOf_testBit]
  | lt a b => simp [evalRule, evalB, maskOf_testBit]
  | and i k => simp [evalRule, evalB, Nat.testBit_and, getRel_bits]
  | or i k => simp [evalRule, evalB, Nat.testBit_or, getRel_bits]
  | not i => exact absurd rfl (h i)
  | ex a i => simp [evalRule, evalB, maskOf_testBit, getRel_bits]
  | prev i => simp [evalRule, evalB, getRel_bits]

lemma NotFree_iff (rules : List Rule) : NotFree rules ↔ ∀ rl ∈ rules, ∀ i, rl ≠ .not i := by
  induction rules with
  | nil => simp [NotFree]
  | cons rl rest ih =>
    cases rl <;> simp [NotFree, ih]

lemma round_bits (n r m : ℕ) (rules : List Rule) (h : NotFree rules) (prv : List ℕ) :
    (PEqualNP.UniformTemplate.round n r m rules prv).map Nat.testBit = roundB n r (adj m) rules (prv.map Nat.testBit) := by
  have hall := (NotFree_iff rules).1 h
  unfold PEqualNP.UniformTemplate.round roundB
  suffices H : ∀ (rs : List Rule), (∀ rl ∈ rs, ∀ i, rl ≠ .not i) → ∀ cur : List ℕ,
      (rs.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).map Nat.testBit =
      rs.foldl (fun cur rl => cur ++ [evalB n r (adj m) (prv.map Nat.testBit) cur rl]) (cur.map Nat.testBit) by
    simpa using H rules hall []
  intro rs
  induction rs with
  | nil => intro _ cur; rfl
  | cons rl rest ih =>
    intro hrs cur
    simp only [List.foldl_cons]
    rw [ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))]
    congr 1
    rw [List.map_append, List.map_singleton, evalRule_bits n r m prv cur rl (hrs rl List.mem_cons_self)]

lemma iter_bits (n r m : ℕ) (rules : List Rule) (h : NotFree rules) (k : ℕ) (s : List ℕ) :
    (iter n r m rules k s).map Nat.testBit = iterB n r (adj m) rules k (s.map Nat.testBit) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [iter, iterB]
    rw [ih, round_bits n r m rules h]

/-- Only tuples below `N` are in the relation. -/
def Bd (N : ℕ) (f : Rel) : Prop := ∀ t, f t = true → t < N

lemma Bd_getB {N : ℕ} {l : List Rel} (h : ∀ f ∈ l, Bd N f) (i : ℕ) : Bd N (getB l i) := by
  unfold getB
  by_cases hi : i - 1 < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    intro t ht
    simp at ht

lemma Bd_evalB (n r : ℕ) (A : ℕ → ℕ → Bool) (prv cur : List Rel)
    (hp : ∀ f ∈ prv, Bd (n ^ r) f) (hc : ∀ f ∈ cur, Bd (n ^ r) f) (rl : Rule) :
    Bd (n ^ r) (evalB n r A prv cur rl) := by
  intro t ht
  cases rl with
  | E a b => simp [evalB] at ht; exact ht.1
  | eq a b => simp [evalB] at ht; exact ht.1
  | lt a b => simp [evalB] at ht; exact ht.1
  | and i k =>
    simp only [evalB, Bool.and_eq_true] at ht
    exact Bd_getB hc i t ht.1
  | or i k =>
    simp only [evalB, Bool.or_eq_true] at ht
    rcases ht with h | h
    · exact Bd_getB hc i t h
    · exact Bd_getB hc k t h
  | not i => simp [evalB] at ht
  | ex a i => simp [evalB] at ht; exact ht.1
  | prev i => exact Bd_getB hp i t ht

lemma Bd_roundB (n r : ℕ) (A : ℕ → ℕ → Bool) (rules : List Rule) (prv : List Rel)
    (hp : ∀ f ∈ prv, Bd (n ^ r) f) : ∀ f ∈ roundB n r A rules prv, Bd (n ^ r) f := by
  unfold roundB
  suffices H : ∀ (rs : List Rule) (cur : List Rel), (∀ f ∈ cur, Bd (n ^ r) f) →
      ∀ f ∈ rs.foldl (fun cur rl => cur ++ [evalB n r A prv cur rl]) cur, Bd (n ^ r) f by
    exact H rules [] (by simp)
  intro rs
  induction rs with
  | nil => intro cur hc; simpa using hc
  | cons rl rest ih =>
    intro cur hc
    simp only [List.foldl_cons]
    apply ih
    intro f hf
    rcases List.mem_append.1 hf with h | h
    · exact hc f h
    · rw [List.mem_singleton.1 h]
      exact Bd_evalB n r A prv cur hp hc rl

lemma Bd_iterB (n r : ℕ) (A : ℕ → ℕ → Bool) (rules : List Rule) (k : ℕ) (s : List Rel)
    (hs : ∀ f ∈ s, Bd (n ^ r) f) : ∀ f ∈ iterB n r A rules k s, Bd (n ^ r) f := by
  induction k generalizing s with
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_9
  | zero => exact hs
  | succ k ih => exact ih _ (Bd_roundB n r A rules s hs)

private theorem wm__gh_jkivilin_c7a04c3b_9 : True := trivial

lemma eq_full (x N : ℕ) (hb : ∀ t, x.testBit t = true → t < N) :
    (x == 2 ^ N - 1) = (List.range N).all (fun t => x.testBit t) := by
  by_cases hall : ∀ t < N, x.testBit t = true
  · have hx : x = 2 ^ N - 1 := by
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_two_pow_sub_one]
      by_cases ht : t < N
      · simp [ht, hall t ht]
      · have : x.testBit t = false := by
          by_contra h
          exact ht (hb t (by simpa using h))
        simp [ht, this]
    have h2 : (List.range N).all (fun t => x.testBit t) = true := by
      rw [List.all_eq_true]
      intro t ht
      exact hall t (List.mem_range.1 ht)
    rw [h2, hx]
    simp
  · have h2 : (List.range N).all (fun t => x.testBit t) = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [List.all_eq_true] at h
      exact hall fun t ht => h t (List.mem_range.2 ht)
    have hx : x ≠ 2 ^ N - 1 := by
      intro e
      apply hall
      intro t ht
      rw [e, Nat.testBit_two_pow_sub_one]
      simp [ht]
    rw [h2]
    simpa using hx

/-- **The run of a NOT-free template, bit by bit.** -/
theorem answer_bits (n r m : ℕ) (rules : List Rule) (h : NotFree rules) :
    answer n r m rules =
      (List.range (n ^ r)).all
        (getB (iterB n r (adj m) rules (rules.length * n ^ r) (rules.map fun _ => fun _ => false))
          rules.length) := by
  unfold answer
  simp only
  have hmap : (rules.map fun _ => (0 : ℕ)).map Nat.testBit = rules.map fun _ => (fun _ => false : Rel) := by
    rw [List.map_map]
    congr 1
    funext _ t
    simp
  have hbits := iter_bits n r m rules h (rules.length * n ^ r) (rules.map fun _ => 0)
  rw [hmap] at hbits
  have hBd : ∀ f ∈ iterB n r (adj m) rules (rules.length * n ^ r) (rules.map fun _ => fun _ => false),
      Bd (n ^ r) f := by
    apply Bd_iterB
    intro f hf
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf
    intro t ht
    simp at ht
  rw [eq_full _ _ (by
    intro t ht
    rw [getRel_bits, hbits] at ht
    exact Bd_getB hBd _ t ht)]
  rw [getRel_bits, hbits]

/-! ### Monotone in the edges -/

def Le (f g : Rel) : Prop := ∀ t, f t = true → g t = true

lemma Le_getB {l l' : List Rel} (h : List.Forall₂ Le l l') (i : ℕ) : Le (getB l i) (getB l' i) := by
  unfold getB
  induction h generalizing i with
  | nil => intro t ht; simp at ht
  | cons hab _ ih =>
    rcases Nat.eq_zero_or_pos (i - 1) with h0 | h0
    · rw [h0]; simpa using hab
    · obtain ⟨j, hj⟩ : ∃ j, i - 1 = j + 1 := ⟨i - 2, by omega⟩
      rw [hj]
      simp only [List.getD_cons_succ]
      have := ih (j + 1)
      simpa using this

lemma Le_evalB (n r : ℕ) {A A' : ℕ → ℕ → Bool} (hA : ∀ u v, A u v = true → A' u v = true)
    {prv prv' cur cur' : List Rel} (hp : List.Forall₂ Le prv prv') (hc : List.Forall₂ Le cur cur')
    (rl : Rule) : Le (evalB n r A prv cur rl) (evalB n r A' prv' cur' rl) := by
  intro t ht
  cases rl with
  | E a b =>
    simp only [evalB, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
    exact ⟨ht.1, hA _ _ ht.2⟩
  | eq a b => exact ht
  | lt a b => exact ht
  | and i k =>
    simp only [evalB, Bool.and_eq_true] at ht ⊢
    exact ⟨Le_getB hc i t ht.1, Le_getB hc k t ht.2⟩
  | or i k =>
    simp only [evalB, Bool.or_eq_true] at ht ⊢
    exact ht.imp (Le_getB hc i t) (Le_getB hc k t)
  | not i => simp [evalB] at ht
  | ex a i =>
    simp only [evalB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ht ⊢
    obtain ⟨h1, v, hv, h2⟩ := ht
    exact ⟨h1, v, hv, Le_getB hc i _ h2⟩
  | prev i => exact Le_getB hp i t ht

lemma Le_roundB (n r : ℕ) {A A' : ℕ → ℕ → Bool} (hA : ∀ u v, A u v = true → A' u v = true)
    (rules : List Rule) {prv prv' : List Rel} (hp : List.Forall₂ Le prv prv') :
    List.Forall₂ Le (roundB n r A rules prv) (roundB n r A' rules prv') := by
  unfold roundB
  suffices H : ∀ (rs : List Rule) (cur cur' : List Rel), List.Forall₂ Le cur cur' →
      List.Forall₂ Le (rs.foldl (fun cur rl => cur ++ [evalB n r A prv cur rl]) cur)
        (rs.foldl (fun cur rl => cur ++ [evalB n r A' prv' cur rl]) cur') by
    exact H rules [] [] List.Forall₂.nil
  intro rs
  induction rs with
  | nil => intro cur cur' h; exact h
  | cons rl rest ih =>
    intro cur cur' h
    simp only [List.foldl_cons]
    apply ih
    exact List.rel_append h (List.Forall₂.cons (Le_evalB n r hA hp h rl) List.Forall₂.nil)

lemma Le_iterB (n r : ℕ) {A A' : ℕ → ℕ → Bool} (hA : ∀ u v, A u v = true → A' u v = true)
    (rules : List Rule) (k : ℕ) {s s' : List Rel} (hs : List.Forall₂ Le s s') :
    List.Forall₂ Le (iterB n r A rules k s) (iterB n r A' rules k s') := by
  induction k generalizing s s' with
  | zero => exact hs
  | succ k ih => exact ih (Le_roundB n r hA rules hs)

/-- More edges can only turn the answer of a NOT-free template from no to yes. -/
theorem answer_mono (n r m m' : ℕ) (rules : List Rule) (h : NotFree rules)
    (hm : ∀ u v, adj m u v = true → adj m' u v = true) (ha : answer n r m rules = true) :
    answer n r m' rules = true := by
  rw [answer_bits n r m rules h] at ha
  rw [answer_bits n r m' rules h]
  rw [List.all_eq_true] at ha ⊢
  intro t ht
  have hrefl : List.Forall₂ Le (rules.map fun _ => (fun _ => false : Rel)) (rules.map fun _ => fun _ => false) :=
    List.forall₂_same.2 (fun _ _ _ h => h)
  exact Le_getB (Le_iterB n r hm rules _ hrefl) _ t (ha t ht)

/-- A NOT-free template does not decide three-colourability. -/
theorem not_threeCol (r : ℕ) (rules : List Rule) (h : NotFree rules) :
    ¬ ∀ n ≥ 1, ∀ m, answer n r m rules = threeCol n m := by
  intro hall
  have h0 : answer 4 r 0 rules = true := by rw [hall 4 (by norm_num) 0]; decide
  have h1 := answer_mono 4 r 0 63 rules h (by intro u v huv; simp [adj] at huv) h0
  rw [hall 4 (by norm_num) 63] at h1
  revert h1
  decide

/-! ### Part A2: the run by AND and OR gates

`Kit` is `CircuitKit` (our own circuit tool), pasted without its last three lemmas. -/

namespace Kit
open NBCircuits

abbrev Fn (n : ℕ) := (Fin n → Bool) → Bool

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem run_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    run (gs ++ [g]) w = run gs w ++ [g.op.eval (g.inputs.map fun i => (run gs w).getD i false)] := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

def Avail (B : Set GateOp) (n s : ℕ) (S : Set (Fn n)) : Prop :=
  ∃ gs : List Gate, gs.length ≤ s ∧ (∀ g ∈ gs, g.op ∈ B ∧ g.inputs.length ≤ 2) ∧
    (∀ (j : ℕ) (h : j < gs.length), ∀ i ∈ gs[j].inputs, i < n + j) ∧
    ∀ f ∈ S, ∃ i < n + gs.length, ∀ x : Fin n → Bool, (run gs (List.ofFn x)).getD i false = f x

variable {B : Set GateOp} {n s : ℕ} {S : Set (Fn n)}

theorem Avail.weaken {s' : ℕ} {S' : Set (Fn n)} (h : Avail B n s S) (hs : s ≤ s') (hS : S' ⊆ S) : Avail B n s' S' := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  exact ⟨gs, h1.trans hs, h2, h3, fun f hf => h4 f (hS hf)⟩

theorem Avail.inputs (B : Set GateOp) (n : ℕ) : Avail B n 0 {f | ∃ i : Fin n, f = fun x => x i} := by
  refine ⟨[], le_rfl, by simp, by simp, ?_⟩
  rintro f ⟨i, rfl⟩
  exact ⟨i, by simp, fun x => by simp [run, List.getD_eq_getElem?_getD]⟩

/-- One more gate, reading wires that carry the functions listed in `l`. -/
theorem Avail.gate (h : Avail B n s S) (op : GateOp) (hop : op ∈ B) (l : List (Fn n)) (hl : l.length ≤ 2)
    (hlS : ∀ f ∈ l, f ∈ S) : Avail B n (s + 1) (insert (fun x => op.eval (l.map fun f => f x)) S) := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  choose! wire w1 w2 using h4
  let g : Gate := ⟨op, l.map wire⟩
  have old (i : ℕ) (hi : i < n + gs.length) (x : Fin n → Bool) :
      (run (gs ++ [g]) (List.ofFn x)).getD i false = (run gs (List.ofFn x)).getD i false := by
    rw [run_snoc, List.getD_append _ _ _ _ (by rw [run_length]; simpa using hi)]
  refine ⟨gs ++ [g], by simp; omega, ?_, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h | h
    · exact h2 g' h
    · rw [List.mem_singleton.mp h]
      exact ⟨hop, by simpa [g] using hl⟩
  · intro j hj i hi
    rcases Nat.lt_or_ge j gs.length with hjl | hjl
    · rw [List.getElem_append_left hjl] at hi
      exact h3 j hjl i hi
    · have e : j = gs.length := by simp at hj; omega
      subst e
      simp only [List.getElem_concat_length, g, List.mem_map] at hi
      obtain ⟨f, hf, rfl⟩ := hi
      exact w1 f (hlS f hf)
  · rintro f (rfl | hf)
    · refine ⟨n + gs.length, by simp, fun x => ?_⟩
      rw [run_snoc, List.getD_append_right _ _ _ _ (by rw [run_length]; simp)]
      simp only [run_length, List.length_ofFn, Nat.sub_self, List.getD_cons_zero, g, List.map_map]
      congr 1
      exact List.map_congr_left fun f hf => w2 f (hlS f hf) x
    · exact ⟨wire f, by have := w1 f hf; simp; omega, fun x => by rw [old _ (w1 f hf), w2 f hf]⟩

theorem Avail.and (h : Avail B n s S) (hB : GateOp.and ∈ B) {f g : Fn n} (hf : f ∈ S) (hg : g ∈ S) :
    Avail B n (s + 1) (insert (fun x => f x && g x) S) := by
  simpa [GateOp.eval] using h.gate GateOp.and hB [f, g] (by simp) (by simp [hf, hg])

theorem Avail.or (h : Avail B n s S) (hB : GateOp.or ∈ B) {f g : Fn n} (hf : f ∈ S) (hg : g ∈ S) :
    Avail B n (s + 1) (insert (fun x => f x || g x) S) := by
  simpa [GateOp.eval] using h.gate GateOp.or hB [f, g] (by simp) (by simp [hf, hg])

theorem Avail.not (h : Avail B n s S) (hB : GateOp.not ∈ B) {f : Fn n} (hf : f ∈ S) :
    Avail B n (s + 1) (insert (fun x => !f x) S) := by
  simpa [GateOp.eval] using h.gate GateOp.not hB [f] (by simp) (by simp [hf])

theorem Avail.true (h : Avail B n s S) (hB : GateOp.and ∈ B) : Avail B n (s + 1) (insert (fun _ => Bool.true) S) := by
  simpa [GateOp.eval] using h.gate GateOp.and hB [] (by simp) (by simp)

theorem Avail.false (h : Avail B n s S) (hB : GateOp.or ∈ B) : Avail B n (s + 1) (insert (fun _ => Bool.false) S) := by
  simpa [GateOp.eval] using h.gate GateOp.or hB [] (by simp) (by simp)

/-- Repeat a step of fixed cost. -/
theorem Avail.iterate (A : ℕ → Set (Fn n)) (c m : ℕ) (h : Avail B n s (A 0))
    (step : ∀ k < m, ∀ s, Avail B n s (A k) → Avail B n (s + c) (A (k + 1))) : Avail B n (s + m * c) (A m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have := step m (by omega) _ (ih fun k hk => step k (by omega))
    rwa [show s + (m + 1) * c = s + m * c + c by ring]

/-- AND of f and a list: one gate per list entry. -/
theorem Avail.andList (h : Avail B n s S) (hB : GateOp.and ∈ B) (l : List (Fn n)) (f : Fn n) (hf : f ∈ S)
    (hl : ∀ g ∈ l, g ∈ S) : Avail B n (s + l.length) (insert (fun x => f x && l.all fun g => g x) S) := by
  induction l generalizing f s S with
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_10
  | nil => simpa using h.weaken le_rfl (Set.insert_subset hf subset_rfl)
  | cons g l ih =>
    have h1 := h.and hB hf (hl g (by simp))
    have h2 := ih h1 _ (Set.mem_insert _ _) fun g' hg' => Set.mem_insert_of_mem _ (hl g' (by simp [hg']))
    refine h2.weaken (by simp; omega) ?_
    refine Set.insert_subset_iff.mpr ⟨?_, fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)⟩
    convert Set.mem_insert _ _ using 1
    funext x
    simp [Bool.and_assoc]

/-- OR of f and a list: one gate per list entry. -/
theorem Avail.orList (h : Avail B n s S) (hB : GateOp.or ∈ B) (l : List (Fn n)) (f : Fn n) (hf : f ∈ S)
    (hl : ∀ g ∈ l, g ∈ S) : Avail B n (s + l.length) (insert (fun x => f x || l.any fun g => g x) S) := by
  induction l generalizing f s S with
  | nil => simpa using h.weaken le_rfl (Set.insert_subset hf subset_rfl)
  | cons g l ih =>
    have h1 := h.or hB hf (hl g (by simp))
    have h2 := ih h1 _ (Set.mem_insert _ _) fun g' hg' => Set.mem_insert_of_mem _ (hl g' (by simp [hg']))
    refine h2.weaken (by simp; omega) ?_
    refine Set.insert_subset_iff.mpr ⟨?_, fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)⟩
    convert Set.mem_insert _ _ using 1
    funext x
    simp [Bool.or_assoc]

/-- How many of the listed functions are true. -/
def count (l : List (Fn n)) (x : Fin n → Bool) : ℕ := l.countP fun f => f x

/-- At least j of the functions in l, for every j up to e: 2e gates per function, plus two constants. -/
theorem Avail.thr (h : Avail B n s S) (ha : GateOp.and ∈ B) (ho : GateOp.or ∈ B) (l : List (Fn n)) (hl : ∀ f ∈ l, f ∈ S)
    (e : ℕ) : Avail B n (s + 2 + l.length * (2 * e)) (S ∪ {f | ∃ j ≤ e, f = fun x => decide (j ≤ count l x)}) := by
  induction l with
  | nil =>
    refine ((h.true ha).false ho).weaken (by simp) ?_
    rintro f (hf | ⟨j, _, rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf)
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · right; left; funext x; simp
      · left; funext x; simp [count]; omega
  | cons f l ih =>
    have h0 := ih fun g hg => hl g (by simp [hg])
    set T := S ∪ {f | ∃ j ≤ e, f = fun x => decide (j ≤ count l x)} with hT
    let A : ℕ → Set (Fn n) := fun k => T ∪ {g | ∃ j, 1 ≤ j ∧ j ≤ k ∧ g = fun x => decide (j ≤ count (f :: l) x)}
    have hf : f ∈ S := hl f (by simp)
    have hA0 : Avail B n (s + 2 + l.length * (2 * e)) (A 0) := by
      refine h0.weaken le_rfl ?_
      rintro g (hg | ⟨j, h1, h2, _⟩)
      · exact hg
      · omega
    have hstep := Avail.iterate A 2 e hA0 (fun k hk s' hk' => by
      have m1 : f ∈ A k := Or.inl (Or.inl hf)
      have m2 : (fun x => decide (k ≤ count l x)) ∈ A k := Or.inl (Or.inr ⟨k, by omega, rfl⟩)
      have m3 : (fun x => decide (k + 1 ≤ count l x)) ∈ A k := Or.inl (Or.inr ⟨k + 1, by omega, rfl⟩)
      have g1 := hk'.and ha m1 m2
      have g2 := g1.or ho (Set.mem_insert_of_mem _ m3) (Set.mem_insert _ _)
      refine g2.weaken (by omega) ?_
      rintro g (hg | ⟨j, h1, h2, rfl⟩)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hg))
      · rcases Nat.lt_or_ge k j with hj | hj
        · have e1 : j = k + 1 := by omega
          subst e1
          left
          funext x
          have key (c : ℕ) (b : Bool) : decide (k + 1 ≤ c + if b = Bool.true then 1 else 0) =
              (decide (k + 1 ≤ c) || (b && decide (k ≤ c))) := by
            cases b
            · simp
            · by_cases h : k ≤ c <;> simp [h]
              omega
          have e1 : count (f :: l) x = count l x + if f x = Bool.true then 1 else 0 := by simp [count, List.countP_cons]
          exact (decide_eq_decide.mpr (by rw [e1])).trans (key (count l x) (f x))
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr ⟨j, h1, hj, rfl⟩)))
    refine hstep.weaken (by simp only [List.length_cons]; ring_nf; omega) ?_
    rintro g (hg | ⟨j, hj, rfl⟩)
    · exact Or.inl (Or.inl hg)
    · rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact Or.inl (Or.inr ⟨0, by omega, by funext x; simp⟩)
      · exact Or.inr ⟨j, hpos, hj, rfl⟩

/-- The n inputs, as functions. -/
def ins (n : ℕ) : List (Fn n) := (List.finRange n).map fun i => fun x => x i

private theorem wm__gh_jkivilin_c7a04c3b_10 : True := trivial

theorem count_ins (x : Fin n → Bool) : count (ins n) x = (Finset.univ.filter fun i => x i = true).card := by
  rw [count, ins, List.countP_map]
  simp only [Finset.card, Finset.filter, Finset.univ, Fintype.elems, Multiset.filter_coe, Multiset.coe_card]
  rw [List.countP_eq_length_filter]
  simp [Function.comp_def]

theorem Avail.circuit (h : Avail B n s S) {f : Fn n} (hf : f ∈ S) :
    ∃ C : Circuit, C.size ≤ s ∧ (∀ g ∈ C.gates, g.op ∈ B ∧ g.inputs.length ≤ 2) ∧ C.output < n + C.size ∧
      (∀ (j : ℕ) (h : j < C.gates.length), ∀ i ∈ C.gates[j].inputs, i < n + j) ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  obtain ⟨i, hi, hx⟩ := h4 f hf
  exact ⟨⟨gs, i⟩, h1, h2, hi, h3, hx⟩

end Kit

section circuits

open Kit NBCircuits

variable {n0 : ℕ}

def MB : Set GateOp := {GateOp.and, GateOp.or}

lemma and_mem : GateOp.and ∈ MB := by simp [MB]
lemma or_mem : GateOp.or ∈ MB := by simp [MB]

/-- Add a list of functions, each costing at most `c` gates over any larger available set. -/
theorem avail_list (c : ℕ) (L : List (Fn n0)) {s : ℕ} {S : Set (Fn n0)} (h : Avail MB n0 s S)
    (hL : ∀ f ∈ L, ∀ (s' : ℕ) (S' : Set (Fn n0)), S ⊆ S' → Avail MB n0 s' S' →
      Avail MB n0 (s' + c) (insert f S')) :
    Avail MB n0 (s + L.length * c) (S ∪ {f | f ∈ L}) := by
  induction L generalizing s S with
  | nil => exact h.weaken (by simp) (by simp)
  | cons f L ih =>
    have h1 := hL f (by simp) s S subset_rfl h
    have h2 := ih h1 (fun g hg s' S' hS' => hL g (by simp [hg]) s' S' ((Set.subset_insert _ _).trans hS'))
    refine h2.weaken (by rw [List.length_cons, Nat.succ_mul]; omega) ?_
    rintro g (hg | hg)
    · exact Or.inl (Set.mem_insert_of_mem _ hg)
    · simp only [Set.mem_setOf_eq, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact Or.inl (Set.mem_insert _ _)
      · exact Or.inr hg

variable (N r : ℕ)

/-- A list of relations that depends on the input, all of whose bits are available. -/
structure Inv (S : Set (Fn n0)) (p : ℕ) (G : (Fin n0 → Bool) → List Rel) : Prop where
  len : ∀ x, (G x).length = p
  bd : ∀ x, ∀ f ∈ G x, Bd (N ^ r) f
  has : ∀ i, ∀ t < N ^ r, (fun x => getB (G x) i t) ∈ S

variable {N r}

lemma Inv.all {S : Set (Fn n0)} {p : ℕ} {G : (Fin n0 → Bool) → List Rel} (h : Inv N r S p G)
    (hff : (fun _ => false) ∈ S) (i t : ℕ) : (fun x => getB (G x) i t) ∈ S := by
  by_cases ht : t < N ^ r
  · exact h.has i t ht
  · have : (fun x => getB (G x) i t) = fun _ => false := by
      funext x
      by_contra hne
      exact ht (Bd_getB (h.bd x) i t (by simpa using hne))
    rw [this]; exact hff

lemma Inv.mono {S S' : Set (Fn n0)} {p : ℕ} {G : (Fin n0 → Bool) → List Rel} (h : Inv N r S p G)
    (hS : S ⊆ S') : Inv N r S' p G :=
  ⟨h.len, h.bd, fun i t ht => hS (h.has i t ht)⟩

/-- One rule: its `N ^ r` bits cost at most `N + 1` gates each. -/
theorem rule_step (AF : ℕ → ℕ → Fn n0) {S : Set (Fn n0)} {s p q : ℕ} {P Cu : (Fin n0 → Bool) → List Rel}
    (h : Avail MB n0 s S) (hff : (fun _ => false) ∈ S) (htt : (fun _ => true) ∈ S)
    (hA : ∀ u v, AF u v ∈ S) (hP : Inv N r S q P) (hC : Inv N r S p Cu) (rl : Rule) :
    ∃ S', S ⊆ S' ∧ Avail MB n0 (s + N ^ r * (N + 1)) S' ∧
      Inv N r S' (p + 1) (fun x => Cu x ++ [evalB N r (fun u v => AF u v x) (P x) (Cu x) rl]) := by
  let e : ℕ → Fn n0 := fun t x => evalB N r (fun u v => AF u v x) (P x) (Cu x) rl t
  let L : List (Fn n0) := (List.range (N ^ r)).map e
  have hstep : ∀ f ∈ L, ∀ (s' : ℕ) (S' : Set (Fn n0)), S ⊆ S' → Avail MB n0 s' S' →
      Avail MB n0 (s' + (N + 1)) (insert f S') := by
    intro f hf s' S' hS' h'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hf
    have ht := List.mem_range.1 ht
    have old : ∀ g : Fn n0, g ∈ S → Avail MB n0 (s' + (N + 1)) (insert g S') := fun g hg =>
      h'.weaken (by omega) (Set.insert_subset (hS' hg) subset_rfl)
    cases rl with
    | E a b =>
      have : e t = AF (dig N t a) (dig N t b) := by funext x; simp [e, evalB, ht]
      rw [this]; exact old _ (hA _ _)
    | eq a b =>
      by_cases hd : dig N t a = dig N t b
      · have : e t = fun _ => true := by funext x; simp [e, evalB, ht, hd]
        rw [this]; exact old _ htt
      · have : e t = fun _ => false := by funext x; simp [e, evalB, hd]
        rw [this]; exact old _ hff
    | lt a b =>
      by_cases hd : dig N t a < dig N t b
      · have : e t = fun _ => true := by funext x; simp [e, evalB, ht, hd]
        rw [this]; exact old _ htt
      · have : e t = fun _ => false := by funext x; simp [e, evalB, hd]
        rw [this]; exact old _ hff
    | and i k =>
      have h1 := h'.and and_mem (hS' (hC.all hff i t)) (hS' (hC.all hff k t))
      exact h1.weaken (by omega) subset_rfl
    | or i k =>
      have h1 := h'.or or_mem (hS' (hC.all hff i t)) (hS' (hC.all hff k t))
      exact h1.weaken (by omega) subset_rfl
    | not i =>
      have : e t = fun _ => false := by funext x; simp [e, evalB]
      rw [this]; exact old _ hff
    | ex a i =>
      let l : List (Fn n0) := (List.range N).map fun v => fun x => getB (Cu x) i (setDig N t a v)
      have h1 := h'.orList or_mem l (fun _ => false) (hS' hff) (by
        intro g hg
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hg
        exact hS' (hC.all hff i _))
      have : e t = fun x => (fun _ => false : Fn n0) x || l.any fun g => g x := by
        funext x
        simp [e, evalB, ht, l, List.any_map]
        rfl
      rw [this]
      exact h1.weaken (by simp [l]) subset_rfl
    | prev i =>
      exact old _ (hP.all hff i t)
  have hav := avail_list (N + 1) L h hstep
  refine ⟨S ∪ {f | f ∈ L}, Set.subset_union_left, hav.weaken (by simp [L]) subset_rfl, ?_, ?_, ?_⟩
  · intro x; simp [hC.len x]
  · intro x f hf
    rcases List.mem_append.1 hf with h1 | h1
    · exact hC.bd x f h1
    · rw [List.mem_singleton.1 h1]
      exact Bd_evalB N r _ _ _ (hP.bd x) (hC.bd x) rl
  · intro i t ht
    rcases Nat.lt_trichotomy (i - 1) p with hi | hi | hi
    · have : (fun x => getB (Cu x ++ [evalB N r (fun u v => AF u v x) (P x) (Cu x) rl]) i t) =
          fun x => getB (Cu x) i t := by
        funext x
        unfold getB
        rw [List.getD_append _ _ _ _ (by rw [hC.len x]; exact hi)]
      rw [this]
      exact Or.inl (hC.has i t ht)
    · have : (fun x => getB (Cu x ++ [evalB N r (fun u v => AF u v x) (P x) (Cu x) rl]) i t) = e t := by
        funext x
        unfold getB
        rw [List.getD_append_right _ _ _ _ (by rw [hC.len x]; omega), hC.len x, hi]
        simp [e]
      rw [this]
      exact Or.inr (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)
    · have : (fun x => getB (Cu x ++ [evalB N r (fun u v => AF u v x) (P x) (Cu x) rl]) i t) =
          fun _ => false := by
        funext x
        unfold getB
        rw [List.getD_eq_default _ _ (by simp [hC.len x]; omega)]
      rw [this]
      exact Or.inl hff

/-- Some rules of a round, one after the other. -/
theorem rules_steps (AF : ℕ → ℕ → Fn n0) {q : ℕ} {P : (Fin n0 → Bool) → List Rel} (rs : List Rule) :
    ∀ {S : Set (Fn n0)} {s p : ℕ} {Cu : (Fin n0 → Bool) → List Rel},
      Avail MB n0 s S → (fun _ => false) ∈ S → (fun _ => true) ∈ S → (∀ u v, AF u v ∈ S) →
      Inv N r S q P → Inv N r S p Cu →
      ∃ S', S ⊆ S' ∧ Avail MB n0 (s + rs.length * (N ^ r * (N + 1))) S' ∧
        Inv N r S' (p + rs.length) (fun x =>
          rs.foldl (fun cur rl => cur ++ [evalB N r (fun u v => AF u v x) (P x) cur rl]) (Cu x)) := by
  induction rs with
  | nil =>
    intro S s p Cu h _ _ _ _ hC
    exact ⟨S, subset_rfl, by simpa using h, by simpa using hC⟩
  | cons rl rest ih =>
    intro S s p Cu h hff htt hA hP hC
    obtain ⟨S1, hS1, h1, hC1⟩ := rule_step AF h hff htt hA hP hC rl
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_11
    obtain ⟨S2, hS2, h2, hC2⟩ := ih h1 (hS1 hff) (hS1 htt) (fun u v => hS1 (hA u v)) (hP.mono hS1) hC1
    refine ⟨S2, hS1.trans hS2, h2.weaken (by rw [List.length_cons, Nat.succ_mul]; omega) subset_rfl, ?_⟩
    have : p + 1 + rest.length = p + (rl :: rest).length := by simp; omega
    rw [← this]
    simpa using hC2

/-- A whole round. -/
theorem round_avail (AF : ℕ → ℕ → Fn n0) (rules : List Rule) {S : Set (Fn n0)} {s q : ℕ}
    {P : (Fin n0 → Bool) → List Rel} (h : Avail MB n0 s S) (hff : (fun _ => false) ∈ S)
    (htt : (fun _ => true) ∈ S) (hA : ∀ u v, AF u v ∈ S) (hP : Inv N r S q P) :
    ∃ S', S ⊆ S' ∧ Avail MB n0 (s + rules.length * (N ^ r * (N + 1))) S' ∧
      Inv N r S' rules.length (fun x => roundB N r (fun u v => AF u v x) rules (P x)) := by
  have h0 : Inv N r S 0 (fun _ : Fin n0 → Bool => ([] : List Rel)) :=
    ⟨fun _ => rfl, fun _ f hf => by simp at hf, fun i t _ => by
      have : (fun _ : Fin n0 → Bool => getB ([] : List Rel) i t) = fun _ => false := by
        funext x; simp [getB]
      rw [this]; exact hff⟩
  obtain ⟨S', hS', h', hI⟩ := rules_steps AF rules h hff htt hA hP h0
  refine ⟨S', hS', h', ?_⟩
  simpa [roundB] using hI

/-- `k` rounds. -/
theorem iter_avail (AF : ℕ → ℕ → Fn n0) (rules : List Rule) (k : ℕ) :
    ∀ {S : Set (Fn n0)} {s : ℕ} {P : (Fin n0 → Bool) → List Rel},
      Avail MB n0 s S → (fun _ => false) ∈ S → (fun _ => true) ∈ S → (∀ u v, AF u v ∈ S) →
      Inv N r S rules.length P →
      ∃ S', S ⊆ S' ∧ Avail MB n0 (s + k * (rules.length * (N ^ r * (N + 1)))) S' ∧
        Inv N r S' rules.length (fun x => iterB N r (fun u v => AF u v x) rules k (P x)) := by
  induction k with
  | zero =>
    intro S s P h _ _ _ hP
    exact ⟨S, subset_rfl, by simpa using h, hP⟩
  | succ k ih =>
    intro S s P h hff htt hA hP
    obtain ⟨S1, hS1, h1, hP1⟩ := round_avail AF rules h hff htt hA hP
    obtain ⟨S2, hS2, h2, hP2⟩ := ih h1 (hS1 hff) (hS1 htt) (fun u v => hS1 (hA u v)) hP1
    refine ⟨S2, hS1.trans hS2, h2.weaken (by rw [Nat.succ_mul]; omega) subset_rfl, ?_⟩
    simpa [iterB] using hP2

/-- The number of gates for a template with `len` rules on `N` vertices at width `r`. -/
def gateBound (len N r : ℕ) : ℕ := 2 + (len * N ^ r) * (len * (N ^ r * (N + 1))) + N ^ r

/-- **Part A.** The answer of a NOT-free rule list, as a function of the inputs through the adjacency
functions `AF`, is computed by AND and OR gates of fan-in two, at most `gateBound` of them beyond those
that make the `AF u v` available. -/
theorem template_avail (AF : ℕ → ℕ → Fn n0) (rules : List Rule) {S : Set (Fn n0)} {s : ℕ}
    (h : Avail MB n0 s S) (hA : ∀ u v, AF u v ∈ S) :
    ∃ S', Avail MB n0 (s + gateBound rules.length N r) S' ∧
      (fun x => (List.range (N ^ r)).all
        (getB (iterB N r (fun u v => AF u v x) rules (rules.length * N ^ r)
          (rules.map fun _ => fun _ => false)) rules.length)) ∈ S' := by
  have h1 := (h.false or_mem).true and_mem
  set S1 : Set (Fn n0) := insert (fun _ => true) (insert (fun _ => false) S) with hS1
  have hff : (fun _ => false) ∈ S1 := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have htt : (fun _ => true) ∈ S1 := Set.mem_insert _ _
  have hA1 : ∀ u v, AF u v ∈ S1 := fun u v => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hA u v))
  have hP : Inv N r S1 rules.length (fun _ : Fin n0 → Bool => rules.map fun _ => (fun _ => false : Rel)) :=
    ⟨fun _ => by simp, fun _ f hf => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf
      intro t ht; simp at ht, fun i t _ => by
      have : (fun _ : Fin n0 → Bool => getB (rules.map fun _ => (fun _ => false : Rel)) i t) = fun _ => false := by
        funext x
        unfold getB
        by_cases hi : i - 1 < (rules.map fun _ => (fun _ => false : Rel)).length
        · rw [List.getD_eq_getElem _ _ hi]; simp
        · rw [List.getD_eq_default _ _ (by omega)]
      rw [this]; exact hff⟩
  obtain ⟨S2, hS2, h2, hI⟩ := iter_avail AF rules (rules.length * N ^ r) h1 hff htt hA1 hP
  let l : List (Fn n0) := (List.range (N ^ r)).map fun t => fun x =>
    getB (iterB N r (fun u v => AF u v x) rules (rules.length * N ^ r) (rules.map fun _ => fun _ => false))
      rules.length t
  have h3 := h2.andList and_mem l (fun _ => true) (hS2 htt) (by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
    exact hI.has _ t (List.mem_range.1 ht))
  refine ⟨_, h3.weaken (by simp [l, gateBound]; omega) subset_rfl, ?_⟩
  convert Set.mem_insert _ _ using 1
  funext x
  simp [l, List.all_map]
  rfl

end circuits

end MustNegate

/-!
Part B (work file, to be appended to MustNegate.lean): the reduction graph.
From a graph `E` on `Fin q` and `c ≥ 1` colours, a graph on `HV q c` that is three-colourable exactly when
`E` is `c`-colourable.  Colours of the palette: `0` true, `1` false, `2` base.
-/

namespace MustNegate

/-- The vertices of the reduction graph. -/
inductive HV (q c : ℕ) where
  | pal (i : Fin 3)
  | lit (u : Fin q) (a : Fin c)
  | neg (u : Fin q) (a : Fin c)
  | orc (u : Fin q) (j : Fin c) (w : Fin 3)
  | nb (u v : Fin q) (a : Fin c) (w : Fin 3)
  deriving DecidableEq, Fintype

variable {q c : ℕ}

/-- The input of the `j`-th OR gadget of `u` that is not a literal: the palette's false for `j = 0`, the output
of the gadget before otherwise. -/
def chainIn (u : Fin q) (j : Fin c) : HV q c :=
  if h : j.val = 0 then .pal 1 else .orc u ⟨j.val - 1, by omega⟩ 2

/-- The arcs of the reduction graph, in one direction. `E u v` is used for `u < v` only. -/
def HR (E : Fin q → Fin q → Prop) : HV q c → HV q c → Prop
  | .pal i, .pal j => i ≠ j
  | .pal i, .lit _ _ => i = 2
  | .pal i, .neg _ _ => i = 2
  | .lit u a, .neg v b => u = v ∧ a = b
  | x, .orc u j 0 => x = chainIn u j
  | .lit u a, .orc v j 1 => u = v ∧ a = j
  | .orc u j 0, .orc v k 1 => u = v ∧ j = k
  | .orc u j 0, .orc v k 2 => u = v ∧ j = k
  | .orc u j 1, .orc v k 2 => u = v ∧ j = k
  | .pal i, .orc _ j 2 => i = 2 ∨ (i = 1 ∧ j.val + 1 = c)
  | .neg u a, .nb u' _ a' 0 => u = u' ∧ a = a'
  | .neg v a, .nb _ v' a' 1 => v = v' ∧ a = a'
  | .nb u v a 0, .nb u' v' a' 1 => u = u' ∧ v = v' ∧ a = a'
  | .nb u v a 0, .nb u' v' a' 2 => u = u' ∧ v = v' ∧ a = a'
  | .nb u v a 1, .nb u' v' a' 2 => u = u' ∧ v = v' ∧ a = a'
  | .pal i, .nb u v _ 2 => i = 2 ∨ (i = 1 ∧ u < v ∧ E u v)
  | _, _ => False

/-- Adjacency in the reduction graph. -/
def HAdj (E : Fin q → Fin q → Prop) (x y : HV q c) : Prop := HR E x y ∨ HR E y x

/-- The OR gadget forces its output to be false when both inputs are false. -/
theorem or_forced : ∀ t f b a a' p p' o : Fin 3, t ≠ f → t ≠ b → f ≠ b → a = f → a' = f →
    a ≠ p → a' ≠ p' → p ≠ p' → p ≠ o → p' ≠ o → o ≠ b → o = f := by decide

/-- A vertex joined to the base is true or false. -/
theorem tf_of_ne : ∀ t f b x : Fin 3, t ≠ f → t ≠ b → f ≠ b → x ≠ b → x = t ∨ x = f := by decide

/-- A proper colouring of the reduction graph gives a proper `c`-colouring of `E`. -/
theorem red_sound (hc : 0 < c) (E : Fin q → Fin q → Prop) (col : HV q c → Fin 3)
    (hcol : ∀ x y, HAdj E x y → col x ≠ col y) :
    ∃ χ : Fin q → Fin c, ∀ u v, u < v → E u v → χ u ≠ χ v := by
  classical
  set t := col (.pal 0) with ht
  set f := col (.pal 1) with hf
  set b := col (.pal 2) with hb
  have htf : t ≠ f := hcol _ _ (Or.inl (by simp [HR]))
  have htb : t ≠ b := hcol _ _ (Or.inl (by simp [HR]))
  have hfb : f ≠ b := hcol _ _ (Or.inl (by simp [HR]))
  have hlit : ∀ u a, col (.lit u a) ≠ b := fun u a => (hcol (.pal 2) (.lit u a) (Or.inl (by simp [HR]))).symm
  have hneg : ∀ u a, col (.neg u a) ≠ b := fun u a => (hcol (.pal 2) (.neg u a) (Or.inl (by simp [HR]))).symm
  -- every vertex has a true literal
  have hex : ∀ u : Fin q, ∃ a : Fin c, col (.lit u a) = t := by
    intro u
    by_contra hno
    push Not at hno
    have hl : ∀ a, col (.lit u a) = f := fun a =>
      (tf_of_ne t f b _ htf htb hfb (hlit u a)).resolve_left (hno a)
    -- then every output of the chain is false
    have hout : ∀ j : ℕ, ∀ hj : j < c, col (.orc u ⟨j, hj⟩ 2) = f := by
      intro j
      induction j with
      | zero =>
        intro hj
        refine or_forced t f b (col (chainIn u ⟨0, hj⟩)) (col (.lit u ⟨0, hj⟩)) (col (.orc u ⟨0, hj⟩ 0))
          (col (.orc u ⟨0, hj⟩ 1)) _ htf htb hfb (by simp [chainIn, hf]) (hl _) ?_ ?_ ?_ ?_ ?_ ?_
        · exact hcol _ _ (Or.inl (by simp [HR]))
        · exact hcol _ _ (Or.inl (by simp [HR]))
        · exact hcol _ _ (Or.inl (by simp [HR]))
        · exact hcol _ _ (Or.inl (by simp [HR]))
        · exact hcol _ _ (Or.inl (by simp [HR]))
        · exact (hcol (.pal 2) _ (Or.inl (by simp [HR]))).symm
      | succ j ih =>
        intro hj
        have hin : col (chainIn u ⟨j + 1, hj⟩) = f := by
          have : chainIn u ⟨j + 1, hj⟩ = .orc u ⟨j, by omega⟩ 2 := by simp [chainIn]
          rw [this]; exact ih (by omega)
        refine or_forced t f b (col (chainIn u ⟨j + 1, hj⟩)) (col (.lit u ⟨j + 1, hj⟩))
          (col (.orc u ⟨j + 1, hj⟩ 0)) (col (.orc u ⟨j + 1, hj⟩ 1)) _ htf htb hfb hin (hl _) ?_ ?_ ?_ ?_ ?_ ?_
        · exact hcol _ _ (Or.inl (by simp [HR]))
        · exact hcol _ _ (Or.inl (by simp [HR]))
        · exact hcol _ _ (Or.inl (by simp [HR]))
        · exact hcol _ _ (Or.inl (by simp [HR]))
        · exact hcol _ _ (Or.inl (by simp [HR]))
        · exact (hcol (.pal 2) _ (Or.inl (by simp [HR]))).symm
    -- but the last output is joined to the palette's false
    have hlt : c - 1 < c := Nat.sub_lt hc Nat.one_pos
    have := hout (c - 1) hlt
    have hadj : HAdj E (.pal 1) (.orc u ⟨c - 1, hlt⟩ 2) := Or.inl (by
      show (1 : Fin 3) = 2 ∨ ((1 : Fin 3) = 1 ∧ c - 1 + 1 = c)
      exact Or.inr ⟨rfl, Nat.sub_add_cancel hc⟩)
    exact hcol _ _ hadj (by rw [this])
  choose χ hχ using hex
  refine ⟨χ, fun u v huv hE heq => ?_⟩
  -- both negations of the common colour are false, so the output of the switched gadget is false
  have hnu : col (.neg u (χ u)) = f := by
    refine (tf_of_ne t f b _ htf htb hfb (hneg u _)).resolve_left fun h => ?_
    exact hcol (.lit u (χ u)) (.neg u (χ u)) (Or.inl (by simp [HR])) (by rw [hχ u, h])
  have hnv : col (.neg v (χ u)) = f := by
    refine (tf_of_ne t f b _ htf htb hfb (hneg v _)).resolve_left fun h => ?_
    exact hcol (.lit v (χ u)) (.neg v (χ u)) (Or.inl (by simp [HR])) (by rw [heq, hχ v, ← heq, h])
  have ho := or_forced t f b _ _ (col (.nb u v (χ u) 0)) (col (.nb u v (χ u) 1)) (col (.nb u v (χ u) 2))
    htf htb hfb hnu hnv (hcol _ _ (Or.inl (by simp [HR]))) (hcol _ _ (Or.inl (by simp [HR])))
    (hcol _ _ (Or.inl (by simp [HR]))) (hcol _ _ (Or.inl (by simp [HR]))) (hcol _ _ (Or.inl (by simp [HR])))
    (hcol (.pal 2) _ (Or.inl (by simp [HR]))).symm
  exact hcol (.pal 1) (.nb u v (χ u) 2) (Or.inl (by simp [HR, huv, hE])) (by rw [ho])

/-! The other direction: a colouring of `E` gives a colouring of the reduction graph. -/

def orOut (a b : Fin 3) : Fin 3 := if a = 0 ∨ b = 0 then 0 else 1
def orP (a b : Fin 3) : Fin 3 := if a = 0 then 1 else if b = 0 then 2 else 0
def orQ (a b : Fin 3) : Fin 3 := if a = 1 ∧ b = 0 then 1 else 2

private theorem wm__gh_jkivilin_c7a04c3b_11 : True := trivial

theorem or_fill : ∀ a b : Fin 3, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
    a ≠ orP a b ∧ b ≠ orQ a b ∧ orP a b ≠ orQ a b ∧ orP a b ≠ orOut a b ∧ orQ a b ≠ orOut a b ∧
      orOut a b ≠ 2 := by decide

/-- Truth values as colours. -/
def tv (p : Prop) [Decidable p] : Fin 3 := if p then 0 else 1

theorem tv_tf (p : Prop) [Decidable p] : tv p = 0 ∨ tv p = 1 := by
  unfold tv; split_ifs <;> simp

/-- The colouring of the reduction graph that belongs to a colouring `χ` of `E`. -/
def redCol (χ : Fin q → Fin c) : HV q c → Fin 3
  | .pal i => i
  | .lit u a => tv (χ u = a)
  | .neg u a => tv (χ u ≠ a)
  | .orc u j 0 => orP (tv ((χ u).val < j.val)) (tv (χ u = j))
  | .orc u j 1 => orQ (tv ((χ u).val < j.val)) (tv (χ u = j))
  | .orc u j 2 => orOut (tv ((χ u).val < j.val)) (tv (χ u = j))
  | .nb u v a 0 => orP (tv (χ u ≠ a)) (tv (χ v ≠ a))
  | .nb u v a 1 => orQ (tv (χ u ≠ a)) (tv (χ v ≠ a))
  | .nb u v a 2 => orOut (tv (χ u ≠ a)) (tv (χ v ≠ a))

theorem orOut_tv (p p' : Prop) [Decidable p] [Decidable p'] : orOut (tv p) (tv p') = tv (p ∨ p') := by
  unfold orOut tv
  by_cases h : p <;> by_cases h' : p' <;> simp [h, h']

theorem redCol_chainIn (χ : Fin q → Fin c) (u : Fin q) (j : Fin c) :
    redCol χ (chainIn u j) = tv ((χ u).val < j.val) := by
  unfold chainIn
  split_ifs with h
  · simp [redCol, tv, h]
  · have h1 : ((χ u).val < j.val - 1 ∨ χ u = ⟨j.val - 1, by omega⟩) ↔ ((χ u).val < j.val) := by
      constructor
      · rintro (h' | h')
        · omega
        · rw [h']; show j.val - 1 < j.val; omega
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_12
      · intro h'
        by_cases e : (χ u).val = j.val - 1
        · exact Or.inr (Fin.ext e)
        · left; omega
    show orOut _ _ = _
    rw [orOut_tv]
    unfold tv
    simp only [h1]

private theorem wm__gh_jkivilin_c7a04c3b_12 : True := trivial

theorem red_complete (E : Fin q → Fin q → Prop) (χ : Fin q → Fin c)
    (hχ : ∀ u v, u < v → E u v → χ u ≠ χ v) :
    ∀ x y : HV q c, HAdj E x y → redCol χ x ≠ redCol χ y := by
  suffices key : ∀ x y : HV q c, HR E x y → redCol χ x ≠ redCol χ y by
    rintro x y (h | h)
    · exact key x y h
    · exact (key y x h).symm
  intro x y h
  rcases y with j | ⟨v, b⟩ | ⟨v, b⟩ | ⟨v, k, w⟩ | ⟨u', v', a', w⟩
  · rcases x with i | _ | _ | _ | _ <;> simp [HR] at h
    simpa [redCol] using h
  · rcases x with i | _ | _ | _ | _ <;> simp [HR] at h
    subst h
    rcases tv_tf (χ v = b) with e | e <;> simp [redCol, e]
  · rcases x with i | ⟨u, a⟩ | _ | _ | _ <;> simp [HR] at h
    · subst h
      rcases tv_tf (χ v ≠ b) with e | e <;> simp [redCol, e]
    · obtain ⟨rfl, rfl⟩ := h
      simp only [redCol, tv]
      split_ifs <;> simp_all
  · have hf := or_fill _ _ (tv_tf ((χ v).val < k.val)) (tv_tf (χ v = k))
    fin_cases w
    · have hx : x = chainIn v k := by
        rcases x with _ | _ | _ | _ | _ <;> simpa [HR] using h
      subst hx
      rw [redCol_chainIn]
      exact hf.1
    · rcases x with _ | ⟨u, a⟩ | _ | ⟨u, j, w'⟩ | _
      · simp [HR] at h
      · simp [HR] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hf.2.1
      · simp [HR] at h
      · fin_cases w' <;> simp [HR] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hf.2.2.1
      · simp [HR] at h
    · rcases x with i | _ | _ | ⟨u, j, w'⟩ | _
      · simp [HR] at h
        rcases h with rfl | ⟨rfl, hk⟩
        · exact fun e => hf.2.2.2.2.2 e.symm
        · show (1 : Fin 3) ≠ orOut _ _
          have : (χ v).val < k.val ∨ χ v = k := by
            rw [Fin.ext_iff]
            have := (χ v).isLt
            omega
          rcases this with h1 | h1 <;> simp [orOut, tv, h1]
      · simp [HR] at h
      · simp [HR] at h
      · fin_cases w' <;> simp [HR] at h
        · obtain ⟨rfl, rfl⟩ := h
          exact hf.2.2.2.1
        · obtain ⟨rfl, rfl⟩ := h
          exact hf.2.2.2.2.1
      · simp [HR] at h
  · have hf := or_fill _ _ (tv_tf (χ u' ≠ a')) (tv_tf (χ v' ≠ a'))
    fin_cases w
    · rcases x with _ | _ | ⟨u, a⟩ | _ | ⟨u, v, a, w'⟩
      · simp [HR] at h
      · simp [HR] at h
      · simp [HR] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hf.1
      · simp [HR] at h
      · fin_cases w' <;> simp [HR] at h
    · rcases x with _ | _ | ⟨u, a⟩ | _ | ⟨u, v, a, w'⟩
      · simp [HR] at h
      · simp [HR] at h
      · simp [HR] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hf.2.1
      · simp [HR] at h
      · fin_cases w' <;> simp [HR] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hf.2.2.1
    · rcases x with i | _ | _ | _ | ⟨u, v, a, w'⟩
      · simp [HR] at h
        rcases h with rfl | ⟨rfl, huv, hE⟩
        · exact fun e => hf.2.2.2.2.2 e.symm
        · show (1 : Fin 3) ≠ orOut _ _
          have hne := hχ u' v' huv hE
          by_cases h1 : χ u' = a'
          · have h2 : χ v' ≠ a' := fun e => hne (h1.trans e.symm)
            simp [orOut, tv, h1, h2]
          · simp [orOut, tv, h1]
      · simp [HR] at h
      · simp [HR] at h
      · simp [HR] at h
      · fin_cases w' <;> simp [HR] at h
        · obtain ⟨rfl, rfl, rfl⟩ := h
          exact hf.2.2.2.1
        · obtain ⟨rfl, rfl, rfl⟩ := h
          exact hf.2.2.2.2.1

/-! Two facts for the transport to masks. -/

theorem HR_irrefl (E : Fin q → Fin q → Prop) (x : HV q c) : ¬ HR E x x := by
  rcases x with i | _ | _ | ⟨u, j, w⟩ | ⟨u, v, a, w⟩
  · simp [HR]
  · simp [HR]
  · simp [HR]
  · fin_cases w
    · show ¬ (HV.orc u j 0 = chainIn u j)
      unfold chainIn
      split_ifs <;> simp
    · simp [HR]
    · simp [HR]
  · fin_cases w <;> simp [HR]

theorem HAdj_irrefl (E : Fin q → Fin q → Prop) (x : HV q c) : ¬ HAdj E x x := by
  rintro (h | h) <;> exact HR_irrefl E x h

theorem HAdj_symm (E : Fin q → Fin q → Prop) (x y : HV q c) : HAdj E x y ↔ HAdj E y x := Or.comm

/-- An adjacency of the reduction graph either does not depend on `E`, or is one edge of `E`. -/
theorem HAdj_dep (x y : HV q c) :
    (∀ E E' : Fin q → Fin q → Prop, HAdj E x y ↔ HAdj E' x y) ∨
      ∃ u v : Fin q, u < v ∧ ∀ E : Fin q → Fin q → Prop, HAdj E x y ↔ E u v := by
  rcases x with i | ⟨u, a⟩ | ⟨u, a⟩ | ⟨u, j, w⟩ | ⟨u, v, a, w⟩ <;>
    rcases y with i' | ⟨u', a'⟩ | ⟨u', a'⟩ | ⟨u', j', w'⟩ | ⟨u', v', a', w'⟩
  any_goals (fin_cases w)
  any_goals (fin_cases w')
  all_goals first
    | exact Or.inl (fun _ _ => Iff.rfl)
    | (by_cases h : i = 1 ∧ u' < v'
       · right
         refine ⟨u', v', h.2, fun E => ?_⟩
         have h2 : i ≠ 2 := by rw [h.1]; decide
         simp [HAdj, HR, h.1, h.2]
       · left
         intro E E'
         simp only [HAdj, HR, or_false]
         constructor <;> rintro (h1 | ⟨h1, h2, -⟩) <;>
           first | exact Or.inl h1 | exact absurd ⟨h1, h2⟩ h)
    | (by_cases h : i' = 1 ∧ u < v
       · right
         refine ⟨u, v, h.2, fun E => ?_⟩
         simp [HAdj, HR, h.1, h.2]
       · left
         intro E E'
         simp only [HAdj, HR, false_or]
         constructor <;> rintro (h1 | ⟨h1, h2, -⟩) <;>
           first | exact Or.inl h1 | exact absurd ⟨h1, h2⟩ h)

end MustNegate


/-! ### Glue: the reduction graph as a mask, and the circuit

`T`, `T_succ`, `T_mono`, `T_inj`, `exists_mask`, `threeCol_iff` are pasted from the merged file
`Outside/L_lib_25496.lean` (there credited to hbdaniels, PR 214556). -/

namespace MustNegate

open PEqualNP.UniformTemplate NBCircuits

def T (h : ℕ) : ℕ := h * (h - 1) / 2

lemma T_succ (h : ℕ) : T (h + 1) = T h + h := by
  unfold T
  have : (h + 1) * (h + 1 - 1) = h * (h - 1) + h * 2 := by
    cases h with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

lemma T_mono : Monotone T :=
  monotone_nat_of_le_succ (fun n => by rw [T_succ]; omega)

lemma T_inj (h l h' l' : ℕ) (a : l < h) (b : l' < h') (e : T h + l = T h' + l') :
    h = h' ∧ l = l' := by
  rcases lt_trichotomy h h' with c | c | c
  · have := T_mono (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one, T_succ] at this
    omega
  · subst c; omega
  · have := T_mono (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one, T_succ] at this
    omega

lemma exists_mask (n : ℕ) (A : ℕ → ℕ → Bool) (hs : ∀ u v, A u v = A v u)
    (hl : ∀ u, A u u = false) :
    ∃ m, m < 2 ^ (n * (n - 1) / 2) ∧ ∀ u v, u < n → v < n → adj m u v = A u v := by
  classical
  let p : ℕ → Bool := fun i => decide (∃ lo hi, lo < hi ∧ hi < n ∧ T hi + lo = i ∧ A lo hi = true)
  refine ⟨maskOf (T n) p, ?_, ?_⟩
  · change _ < 2 ^ (T n)
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [maskOf_testBit]
    have : ¬ i < T n := by omega
    simp [this]
  · intro u v hu hv
    unfold adj
    by_cases huv : u = v
    · subst huv; simp [hl]
    have key : ∀ lo hi, lo < hi → hi < n → (maskOf (T n) p).testBit (T hi + lo) = A lo hi := by
      intro lo hi h1 h2
      rw [maskOf_testBit]
      have h3 : T hi + lo < T n := by
        have := T_mono (Nat.succ_le_of_lt h2)
        rw [Nat.succ_eq_add_one, T_succ] at this
        omega
      rw [decide_eq_true h3, Bool.true_and, Bool.eq_iff_iff]
      simp only [p, decide_eq_true_eq]
      constructor
      · rintro ⟨lo', hi', a, _, e, hA⟩
        obtain ⟨rfl, rfl⟩ := T_inj _ _ _ _ a h1 e
        exact hA
      · intro hA
        exact ⟨lo, hi, h1, h2, rfl, hA⟩
    have hne : (u != v) = true := by simpa using huv
    rw [hne, Bool.true_and]
    change (maskOf (T n) p).testBit (T (max u v) + min u v) = A u v
    rcases Nat.lt_or_ge u v with h | h
    · rw [max_eq_right h.le, min_eq_left h.le]
      exact key u v h hv
    · have h' : v < u := by omega
      rw [max_eq_left h'.le, min_eq_right h'.le, hs]
      exact key v u h' hu

lemma threeCol_iff (n m : ℕ) :
    threeCol n m = true ↔ ∃ χ : Fin n → Fin 3, ∀ u v : Fin n, adj m u v = true → χ u ≠ χ v := by
  unfold threeCol
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, h⟩
    rw [List.mem_range] at hc
    refine ⟨finFunctionFinEquiv.symm ⟨c, hc⟩, ?_⟩
    intro u v huv e
    rw [List.all_eq_true] at h
    have h1 := h u.val (List.mem_range.2 u.isLt)
    rw [List.all_eq_true] at h1
    have h2 := h1 v.val (List.mem_range.2 v.isLt)
    have e' : dig 3 c (u.val + 1) = dig 3 c (v.val + 1) := congrArg Fin.val e
    simp [huv, e'] at h2
  · rintro ⟨χ, h⟩
    refine ⟨(finFunctionFinEquiv χ).val, List.mem_range.2 (finFunctionFinEquiv χ).isLt, ?_⟩
    have hd : ∀ u : Fin n, dig 3 (finFunctionFinEquiv χ).val (u.val + 1) = (χ u).val := by
      intro u
      have := congrFun (finFunctionFinEquiv.symm_apply_apply χ) u
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_13
      exact congrArg Fin.val this
    rw [List.all_eq_true]
    intro u hu
    rw [List.all_eq_true]
    intro v hv
    rw [List.mem_range] at hu hv
    have h1 := hd ⟨u, hu⟩
    have h2 := hd ⟨v, hv⟩
    simp only at h1 h2
    rw [h1, h2]
    cases ha : adj m u v with
    | false => simp
    | true =>
      have := h ⟨u, hu⟩ ⟨v, hv⟩ ha
      have hv' : (χ ⟨u, hu⟩).val ≠ (χ ⟨v, hv⟩).val := fun e => this (Fin.ext e)
      simp [hv']


section glue

open Kit

variable (q c : ℕ)

/-- The number of vertices of the reduction graph. -/
noncomputable def NN : ℕ := Fintype.card (HV q c)

private theorem wm__gh_jkivilin_c7a04c3b_13 : True := trivial

noncomputable def enc : HV q c ≃ Fin (NN q c) := Fintype.equivFin _

/-- The graph on `Fin q` given by the input bits. -/
def Ex (x : Fin (q * (q - 1) / 2) → Bool) (u v : Fin q) : Prop :=
  (List.ofFn x).getD (v.val * (v.val - 1) / 2 + u.val) false = true

open Classical in
/-- The adjacency of the reduction graph as functions of the input bits. -/
noncomputable def AF (i j : ℕ) : Fn (q * (q - 1) / 2) := fun x =>
  if h : i < NN q c ∧ j < NN q c then
    decide (HAdj (Ex q x) ((enc q c).symm ⟨i, h.1⟩) ((enc q c).symm ⟨j, h.2⟩))
  else false

/-- The functions available before any template gate: the inputs and the two constants. -/
def S0 : Set (Fn (q * (q - 1) / 2)) :=
  insert (fun _ => true) (insert (fun _ => false) {f | ∃ i : Fin (q * (q - 1) / 2), f = fun x => x i})

theorem pair_lt {u v : ℕ} (huv : u < v) (hv : v < q) : v * (v - 1) / 2 + u < q * (q - 1) / 2 := by
  have := T_mono (Nat.succ_le_of_lt hv)
  rw [Nat.succ_eq_add_one, T_succ] at this
  unfold T at this
  omega

theorem AF_mem (i j : ℕ) : AF q c i j ∈ S0 q := by
  classical
  by_cases h : i < NN q c ∧ j < NN q c
  swap
  · have : AF q c i j = fun _ => false := by funext x; simp [AF, h]
    rw [this]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  rcases HAdj_dep ((enc q c).symm ⟨i, h.1⟩) ((enc q c).symm ⟨j, h.2⟩) with hd | ⟨u, v, huv, hd⟩
  · by_cases hb : HAdj (fun _ _ => False) ((enc q c).symm ⟨i, h.1⟩) ((enc q c).symm ⟨j, h.2⟩)
    · have : AF q c i j = fun _ => true := by
        funext x; simp only [AF, dif_pos h]; exact decide_eq_true ((hd _ _).2 hb)
      rw [this]; exact Set.mem_insert _ _
    · have : AF q c i j = fun _ => false := by
        funext x; simp only [AF, dif_pos h]; exact decide_eq_false (fun h' => hb ((hd _ _).1 h'))
      rw [this]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · have hlt := pair_lt q huv v.isLt
    have : AF q c i j = fun x => x ⟨v.val * (v.val - 1) / 2 + u.val, hlt⟩ := by
      funext x
      simp only [AF, dif_pos h]
      have hx : (List.ofFn x).getD (v.val * (v.val - 1) / 2 + u.val) false =
          x ⟨v.val * (v.val - 1) / 2 + u.val, hlt⟩ := by
        simp [List.getD, hlt]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, hd (Ex q x)]
      unfold Ex
      rw [hx]
    rw [this]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_setOf.2 ⟨_, rfl⟩))

/-- The mask of the reduction graph of the input `x`. -/
theorem red_mask (x : Fin (q * (q - 1) / 2) → Bool) :
    ∃ m, (adj m = fun i j => AF q c i j x) ∧
      (threeCol (NN q c) m = true ↔ ∃ col : HV q c → Fin 3, ∀ a b, HAdj (Ex q x) a b → col a ≠ col b) := by
  classical
  obtain ⟨m, hm, hadj⟩ := exists_mask (NN q c) (fun i j => AF q c i j x)
    (by
      intro i j
      by_cases h : i < NN q c ∧ j < NN q c
      · have h' : j < NN q c ∧ i < NN q c := ⟨h.2, h.1⟩
        simp only [AF, dif_pos h, dif_pos h']
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        exact HAdj_symm _ _ _
      · have h' : ¬ (j < NN q c ∧ i < NN q c) := fun h'' => h ⟨h''.2, h''.1⟩
        simp [AF, h, h'])
    (by
      intro i
      by_cases h : i < NN q c ∧ i < NN q c
      · simp only [AF, dif_pos h]
        exact decide_eq_false (HAdj_irrefl _ _)
      · have h' : ¬ i < NN q c := fun h1 => h ⟨h1, h1⟩
        simp [AF, h'])
  have hall : adj m = fun i j => AF q c i j x := by
    funext i j
    by_cases h : i < NN q c ∧ j < NN q c
    · exact hadj i j h.1 h.2
    · have hAF : AF q c i j x = false := by simp [AF, h]
      rw [hAF]
      unfold adj
      have hbig : NN q c ≤ max i j := by
        rcases Nat.lt_or_ge i (NN q c) with h1 | h1
        · have : NN q c ≤ j := by
            by_contra h2
            exact h ⟨h1, by omega⟩
          exact le_trans this (le_max_right _ _)
        · exact le_trans h1 (le_max_left _ _)
      have hidx : NN q c * (NN q c - 1) / 2 ≤ pairIdx i j := by
        unfold pairIdx
        have := T_mono hbig
        unfold T at this
        simp only
        omega
      have : m.testBit (pairIdx i j) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hidx))
      simp [this]
  refine ⟨m, hall, ?_⟩
  rw [threeCol_iff]
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨fun a => χ (enc q c a), fun a b hab => ?_⟩
    apply hχ
    rw [hall]
    have h : ((enc q c a : Fin (NN q c)) : ℕ) < NN q c ∧ ((enc q c b : Fin (NN q c)) : ℕ) < NN q c :=
      ⟨(enc q c a).isLt, (enc q c b).isLt⟩
    simp only [AF, dif_pos h]
    simpa using hab
  · rintro ⟨col, hcol⟩
    refine ⟨fun i => col ((enc q c).symm i), fun i j hij => ?_⟩
    apply hcol
    rw [hall] at hij
    have h : (i : ℕ) < NN q c ∧ (j : ℕ) < NN q c := ⟨i.isLt, j.isLt⟩
    simp only [AF, dif_pos h] at hij
    simpa using hij

end glue

section assembly

open Kit

variable (q c : ℕ)

/-- The circuit on the edge bits of a graph on `q` vertices that computes the answer of the template on
the reduction graph. -/
theorem red_circuit (r : ℕ) (rules : List Rule) (hnf : NotFree rules)
    (hans : ∀ n ≥ 1, ∀ m, answer n r m rules = !threeCol n m) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ 2 + gateBound rules.length (NN q c) r ∧
      ∀ x : Fin (q * (q - 1) / 2) → Bool,
        (D.eval (List.ofFn x) = true ↔
          ¬ ∃ col : HV q c → Fin 3, ∀ a b, HAdj (Ex q x) a b → col a ≠ col b) := by
  have h0 : Avail MB (q * (q - 1) / 2) 2 (S0 q) :=
    ((Avail.inputs MB (q * (q - 1) / 2)).false or_mem).true and_mem
  obtain ⟨S', hav, hF⟩ := template_avail (N := NN q c) (r := r) (AF q c) rules h0 (AF_mem q c)
  obtain ⟨D, hsize, hops, -, -, heval⟩ := hav.circuit hF
  refine ⟨D, hops, hsize, fun x => ?_⟩
  obtain ⟨m, hadj, h3⟩ := red_mask q c x
  have hN : 1 ≤ NN q c := Fintype.card_pos_iff.2 ⟨HV.pal 0⟩
  have he : D.eval (List.ofFn x) = answer (NN q c) r m rules := by
    rw [heval, answer_bits _ _ _ _ hnf, hadj]
  rw [he, hans _ hN m, ← h3]
  simp

/-- The floor, applied to that circuit. -/
theorem floor_apply (hc : 0 < c) (l : ℕ) (hl : 2 ≤ l) (hcl : l * (l - 1) ≤ c)
    (r : ℕ) (rules : List Rule) (hnf : NotFree rules)
    (hans : ∀ n ≥ 1, ∀ m, answer n r m rules = !threeCol n m) :
    (q / (4 * (c + 1) * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l ≤ 2 + gateBound rules.length (NN q c) r := by
  obtain ⟨D, hm, hs, hD⟩ := red_circuit q c r rules hnf hans
  refine le_trans (Floor.MonotoneBound q (c + 1) l c D hl hcl hm ?_ ⟨∅, by simp, ?_⟩) hs
  · rintro x ⟨K, hK, hclq⟩
    rw [hD]
    rintro ⟨col, hcol⟩
    obtain ⟨χ, hχ⟩ := red_sound hc (Ex q x) col hcol
    have hinj : Set.InjOn χ (K : Set (Fin q)) := by
      intro i hi j hj hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hχ i j h (hclq i hi j hj h) hij
      · exact hχ j i h (hclq j hj i hi h) hij.symm
    have := Finset.card_le_card_of_injOn χ (fun _ _ => Finset.mem_univ _) hinj
    rw [hK, Finset.card_univ, Fintype.card_fin] at this
    omega
  · intro χ _ x hx
    by_contra hne
    have ht : D.eval (List.ofFn x) = true := by simpa using hne
    rw [hD] at ht
    apply ht
    refine ⟨redCol χ, red_complete (Ex q x) χ ?_⟩
    intro u v huv hE
    have := hx u v huv
    unfold Ex at hE
    rw [hE] at this
    simpa using this.symm

end assembly

section arithmetic

theorem sq_le_two_pow (s : ℕ) (hs : 4 ≤ s) : s * s ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith

/-- A power of two beats a polynomial. -/
theorem pow_beats (P d : ℕ) : ∃ M, P * (M + 1) ^ d ≤ 2 ^ M := by
  obtain ⟨s, hs⟩ : ∃ s, s = P + d + 4 := ⟨_, rfl⟩
  have hs4 : 4 ≤ s := by omega
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  refine ⟨2 ^ s - 1, ?_⟩
  rw [Nat.sub_add_cancel h1, ← pow_mul]
  have hP : P ≤ 2 ^ P := Nat.lt_two_pow_self.le
  have hsq := sq_le_two_pow s hs4
  have hlin : P + s * d + 1 ≤ s * s := by
    have : s * s = s * d + s * (P + 4) := by rw [hs]; ring
    nlinarith
  calc P * 2 ^ (s * d) ≤ 2 ^ P * 2 ^ (s * d) := Nat.mul_le_mul_right _ hP
    _ = 2 ^ (P + s * d) := by rw [pow_add]
    _ ≤ 2 ^ (2 ^ s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

variable {q c : ℕ}

/-- The vertices of the reduction graph, coded in a sum of products. -/
def hvCode : HV q c →
    Fin 3 ⊕ (Fin q × Fin c) ⊕ (Fin q × Fin c) ⊕ (Fin q × Fin c × Fin 3) ⊕ (Fin q × Fin q × Fin c × Fin 3)
  | .pal i => .inl i
  | .lit u a => .inr (.inl (u, a))
  | .neg u a => .inr (.inr (.inl (u, a)))
  | .orc u j w => .inr (.inr (.inr (.inl (u, j, w))))
  | .nb u v a w => .inr (.inr (.inr (.inr (u, v, a, w))))

theorem hvCode_inj : Function.Injective (hvCode (q := q) (c := c)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [hvCode]

theorem NN_le (q c : ℕ) : NN q c ≤ 3 + 5 * q * c + 3 * q * q * c := by
  have h := Fintype.card_le_of_injective _ (hvCode_inj (q := q) (c := c))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  unfold NN
  nlinarith

theorem gateBound_mono (len r : ℕ) {N N' : ℕ} (h : N ≤ N') : gateBound len N r ≤ gateBound len N' r := by
  unfold gateBound
  gcongr
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_14

private theorem wm__gh_jkivilin_c7a04c3b_14 : True := trivial

theorem gateBound_le (len N r : ℕ) (hN : 1 ≤ N) : gateBound len N r ≤ (3 + 2 * len ^ 2) * N ^ (2 * r + 1) := by
  unfold gateBound
  obtain ⟨A, hA⟩ : ∃ A, A = N ^ r := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact Nat.one_le_pow _ _ hN
  have hX : N ^ (2 * r + 1) = A * A * N := by rw [hA]; ring
  rw [hX, ← hA]
  have h1 : A * A * (N + 1) ≤ 2 * (A * A * N) := by nlinarith
  have h2 : A ≤ A * A * N := by nlinarith
  have h3 : 1 ≤ A * A * N := by nlinarith
  calc 2 + len * A * (len * (A * (N + 1))) + A
      = 2 + len ^ 2 * (A * A * (N + 1)) + A := by ring
    _ ≤ 2 * (A * A * N) + len ^ 2 * (2 * (A * A * N)) + A * A * N := by
        have := Nat.mul_le_mul_left (len ^ 2) h1
        omega
    _ = (3 + 2 * len ^ 2) * (A * A * N) := by ring

end arithmetic

set_option maxHeartbeats 1000000 in
/-- **A template for non-three-colourability must negate.** No rule list without NOT has, for every
`n ≥ 1` and every mask `m`, `answer n r m = !threeCol n m`. (Neither the grammar nor the order is used.) -/
theorem must_negate (r : ℕ) (rules : List Rule) (hnf : NotFree rules) :
    ¬ ∀ n ≥ 1, ∀ m, answer n r m rules = !threeCol n m := by
  intro hans
  obtain ⟨l, hl⟩ : ∃ l, l = 4 * r + 3 := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = l * (l - 1) := ⟨_, rfl⟩
  have hl2 : 2 ≤ l := by omega
  have hc : 0 < c := by
    rw [hcdef]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (c + 1) * l ^ 4 := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    rw [hK]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (pow_pos (by omega) _)
  obtain ⟨B1, hB1⟩ : ∃ B1, B1 = 3 + 2 * rules.length ^ 2 := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2, B2 = 2 + B1 * (11 * c) ^ (2 * r + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 4 * r + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := pow_beats ((B2 * (2 * K) ^ e + 1) * K) (2 * e + 2)
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ M := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = M + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by omega
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.one_le_two_pow
  have hfl := floor_apply q c hc l hl2 (le_of_eq hcdef.symm) r rules hnf hans
  have hlog : Nat.log 2 q = M := by rw [hq]; exact Nat.log_pow (by norm_num) M
  rw [hlog, ← hK, ← hL] at hfl
  -- the right-hand side is at most B2 * q ^ e
  have hrhs : 2 + gateBound rules.length (NN q c) r ≤ B2 * q ^ e := by
    have hN1 : NN q c ≤ 11 * c * q ^ 2 := by
      have hNN := NN_le q c
      have hqq : q ≤ q * q := Nat.le_mul_self q
      have hcq : c ≤ c * (q * q) := Nat.le_mul_of_pos_right c (Nat.mul_pos hq1 hq1)
      have h2 : q * c ≤ c * (q * q) := by
        rw [mul_comm q c]; exact Nat.mul_le_mul_left c hqq
      have h3 : 3 * q * q * c = 3 * (c * (q * q)) := by ring
      have h4 : 5 * q * c = 5 * (q * c) := by ring
      have h5 : 11 * c * q ^ 2 = 11 * (c * (q * q)) := by ring
      rw [h5]
      omega
    have hN0 : 1 ≤ 11 * c * q ^ 2 := by
      have hcq : 1 ≤ c * q ^ 2 := Nat.mul_pos hc (pow_pos hq1 2)
      have : 11 * c * q ^ 2 = 11 * (c * q ^ 2) := by ring
      omega
    have h1 := (gateBound_mono rules.length r hN1).trans (gateBound_le rules.length _ r hN0)
    have h2 : (11 * c * q ^ 2) ^ (2 * r + 1) = (11 * c) ^ (2 * r + 1) * q ^ e := by
      rw [mul_pow, ← pow_mul, he]; congr 2; ring
    rw [h2, ← hB1] at h1
    have h3 : 2 ≤ 2 * q ^ e := by
      have := Nat.one_le_pow e q hq1
      omega
    rw [hB2]
    calc 2 + gateBound rules.length (NN q c) r ≤ 2 * q ^ e + B1 * ((11 * c) ^ (2 * r + 1) * q ^ e) :=
          Nat.add_le_add h3 h1
      _ = (2 + B1 * (11 * c) ^ (2 * r + 1)) * q ^ e := by ring
  -- the left-hand side
  obtain ⟨y, hy⟩ : ∃ y, y = q / (K * L ^ 2) := ⟨_, rfl⟩
  rw [← hy] at hfl
  have hKL : 0 < K * L ^ 2 := Nat.mul_pos hKpos (pow_pos (by omega) _)
  obtain ⟨W, hW⟩ : ∃ W, W = B2 * (2 * K * L ^ 2) ^ e := ⟨_, rfl⟩
  have hWy : W + 1 ≤ y := by
    rw [hy, Nat.le_div_iff_mul_le hKL]
    have hLe : 1 ≤ L ^ (2 * e) := Nat.one_le_pow _ _ hL1
    calc (W + 1) * (K * L ^ 2)
        = (B2 * (2 * K) ^ e * L ^ (2 * e) + 1) * (K * L ^ 2) := by
          rw [hW, mul_pow (2 * K) (L ^ 2) e, ← pow_mul]; ring
      _ ≤ ((B2 * (2 * K) ^ e + 1) * L ^ (2 * e)) * (K * L ^ 2) := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = (B2 * (2 * K) ^ e + 1) * K * L ^ (2 * e + 2) := by ring
      _ ≤ q := by rw [hL, hq]; exact hM
  have hqy : q ≤ 2 * y * (K * L ^ 2) := by
    have h1 := Nat.lt_mul_div_succ q hKL
    rw [← hy] at h1
    nlinarith
  have hy1 : 1 ≤ y := by omega
  have hle : y ^ l ≤ W * y ^ e := by
    calc y ^ l ≤ B2 * q ^ e := hfl.trans hrhs
      _ ≤ B2 * (2 * y * (K * L ^ 2)) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqy e)
      _ = W * y ^ e := by rw [hW]; rw [show 2 * y * (K * L ^ 2) = (2 * K * L ^ 2) * y by ring, mul_pow]; ring
  have hl' : y ^ l = y ^ e * y := by rw [hl, he, ← pow_succ]
  rw [hl', mul_comm W] at hle
  have := Nat.le_of_mul_le_mul_left hle (pow_pos hy1 e)
  omega

/-- The statement in the words of the hub question: a well formed ordered template that decides
non-three-colourability contains a NOT rule. -/
theorem template_must_negate (r : ℕ) (rules : List Rule)
    (_hwf : WellFormed r true rules = true)
    (hans : ∀ n ≥ 1, ∀ m, answer n r m rules = !threeCol n m) :
    ∃ rl ∈ rules, ∃ i, rl = Rule.not i := by
  by_contra hno
  push Not at hno
  exact must_negate r rules ((NotFree_iff rules).2 hno) hans

/-- The same for three-colourability itself (the easy half). -/
theorem template_must_negate' (r : ℕ) (rules : List Rule)
    (hans : ∀ n ≥ 1, ∀ m, answer n r m rules = threeCol n m) :
    ∃ rl ∈ rules, ∃ i, rl = Rule.not i := by
  by_contra hno
  push Not at hno
  exact not_threeCol r rules ((NotFree_iff rules).2 hno) hans

end MustNegate


namespace PEqualNP.NeedsOrder

/- Row L-lib-25496: for every width r >= 1, from N0 = 12 (r+1)^2 on, no well-formed unordered width-r rule list is right to N.
   The every-width form of the root L-lib-25398 (which is width four, N >= 60).
   The graphs are the parity gadget graphs of the checked row L-lib-25394 (public file by hbdaniels, PR 214556) over the torus on
   (r+1) x (r+1) base vertices, with zero charge and with one odd charge: 12 (r+1)^2 vertices. Reused from that file (credit
   hbdaniels): maskOf_testBit, T, T_succ, T_mono, T_inj, exists_mask, threeCol_iff, tup, dig_tup, setDig_tup, the simulation lemmas
   Sim .. answer_eq, and (with Fin ne, Fin nb replaced by types) the gadget graph A, the flip map, A_phi, A_charge, col0, side0,
   side1, four3, gadget. The torus base, the double count and the relation (the odd charge slides along a row or column without
   pebbles) are ours, the same as in our file for row L-lib-25476 (Discussion 214750). -/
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

def T (h : ℕ) : ℕ := h * (h - 1) / 2

lemma T_succ (h : ℕ) : T (h + 1) = T h + h := by
  unfold T
  have : (h + 1) * (h + 1 - 1) = h * (h - 1) + h * 2 := by
    cases h with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

lemma T_mono : Monotone T :=
  monotone_nat_of_le_succ (fun n => by rw [T_succ]; omega)

lemma T_inj (h l h' l' : ℕ) (a : l < h) (b : l' < h') (e : T h + l = T h' + l') :
    h = h' ∧ l = l' := by
  rcases lt_trichotomy h h' with c | c | c
  · have := T_mono (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one, T_succ] at this
    omega
  · subst c; omega
  · have := T_mono (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one, T_succ] at this
    omega

lemma exists_mask (n : ℕ) (A : ℕ → ℕ → Bool) (hs : ∀ u v, A u v = A v u)
    (hl : ∀ u, A u u = false) :
    ∃ m, m < 2 ^ (n * (n - 1) / 2) ∧ ∀ u v, u < n → v < n → adj m u v = A u v := by
  classical
  let p : ℕ → Bool := fun i => decide (∃ lo hi, lo < hi ∧ hi < n ∧ T hi + lo = i ∧ A lo hi = true)
  refine ⟨maskOf (T n) p, ?_, ?_⟩
  · change _ < 2 ^ (T n)
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [maskOf_testBit]
    have : ¬ i < T n := by omega
    simp [this]
  · intro u v hu hv
    unfold adj
    by_cases huv : u = v
    · subst huv; simp [hl]
    have key : ∀ lo hi, lo < hi → hi < n → (maskOf (T n) p).testBit (T hi + lo) = A lo hi := by
      intro lo hi h1 h2
      rw [maskOf_testBit]
      have h3 : T hi + lo < T n := by
        have := T_mono (Nat.succ_le_of_lt h2)
        rw [Nat.succ_eq_add_one, T_succ] at this
        omega
      rw [decide_eq_true h3, Bool.true_and, Bool.eq_iff_iff]
      simp only [p, decide_eq_true_eq]
      constructor
      · rintro ⟨lo', hi', a, _, e, hA⟩
        obtain ⟨rfl, rfl⟩ := T_inj _ _ _ _ a h1 e
        exact hA
      · intro hA
        exact ⟨lo, hi, h1, h2, rfl, hA⟩
    have hne : (u != v) = true := by simpa using huv
    rw [hne, Bool.true_and]
    change (maskOf (T n) p).testBit (T (max u v) + min u v) = A u v
    rcases Nat.lt_or_ge u v with h | h
    · rw [max_eq_right h.le, min_eq_left h.le]
      exact key u v h hv
    · have h' : v < u := by omega
      rw [max_eq_left h'.le, min_eq_right h'.le, hs]
      exact key v u h' hu

lemma threeCol_iff (n m : ℕ) :
    threeCol n m = true ↔ ∃ χ : Fin n → Fin 3, ∀ u v : Fin n, adj m u v = true → χ u ≠ χ v := by
  unfold threeCol
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, h⟩
    rw [List.mem_range] at hc
    refine ⟨finFunctionFinEquiv.symm ⟨c, hc⟩, ?_⟩
    intro u v huv e
    rw [List.all_eq_true] at h
    have h1 := h u.val (List.mem_range.2 u.isLt)
    rw [List.all_eq_true] at h1
    have h2 := h1 v.val (List.mem_range.2 v.isLt)
    have e' : dig 3 c (u.val + 1) = dig 3 c (v.val + 1) := congrArg Fin.val e
    simp [huv, e'] at h2
  · rintro ⟨χ, h⟩
    refine ⟨(finFunctionFinEquiv χ).val, List.mem_range.2 (finFunctionFinEquiv χ).isLt, ?_⟩
    have hd : ∀ u : Fin n, dig 3 (finFunctionFinEquiv χ).val (u.val + 1) = (χ u).val := by
      intro u
      have := congrFun (finFunctionFinEquiv.symm_apply_apply χ) u
      exact congrArg Fin.val this
    rw [List.all_eq_true]
    intro u hu
    rw [List.all_eq_true]
    intro v hv
    rw [List.mem_range] at hu hv
    have h1 := hd ⟨u, hu⟩
    have h2 := hd ⟨v, hv⟩
    simp only at h1 h2
    rw [h1, h2]
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_15
    cases ha : adj m u v with
    | false => simp
    | true =>
      have := h ⟨u, hu⟩ ⟨v, hv⟩ ha
      have hv' : (χ ⟨u, hu⟩).val ≠ (χ ⟨v, hv⟩).val := fun e => this (Fin.ext e)
      simp [hv']

private theorem wm__gh_jkivilin_c7a04c3b_15 : True := trivial

def tup (n r t : ℕ) (h : t < n ^ r) : Fin r → Fin n := finFunctionFinEquiv.symm ⟨t, h⟩

lemma dig_tup (n r t : ℕ) (h : t < n ^ r) (a : ℕ) (ha : a - 1 < r) :
    dig n t a = (tup n r t h ⟨a - 1, ha⟩).val := rfl

lemma setDig_tup (n r t : ℕ) (h : t < n ^ r) (a : ℕ) (ha : a - 1 < r) (v : Fin n) :
    setDig n t a v.val =
      (finFunctionFinEquiv (Function.update (tup n r t h) ⟨a - 1, ha⟩ v)).val := by
  have ht : (finFunctionFinEquiv (tup n r t h)).val = t := by
    unfold tup; rw [Equiv.apply_symm_apply]
  have key : ∀ f : Fin r → Fin n, (finFunctionFinEquiv f).val =
      (∑ i ∈ Finset.univ.erase (⟨a - 1, ha⟩ : Fin r), (f i).val * n ^ i.val)
        + (f ⟨a - 1, ha⟩).val * n ^ (a - 1) := by
    intro f
    rw [finFunctionFinEquiv_apply]
    exact (Finset.sum_erase_add Finset.univ (fun i : Fin r => (f i).val * n ^ i.val)
      (Finset.mem_univ (⟨a - 1, ha⟩ : Fin r))).symm
  have hrest : (∑ i ∈ Finset.univ.erase (⟨a - 1, ha⟩ : Fin r),
        (Function.update (tup n r t h) ⟨a - 1, ha⟩ v i).val * n ^ i.val)
      = ∑ i ∈ Finset.univ.erase (⟨a - 1, ha⟩ : Fin r), (tup n r t h i).val * n ^ i.val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [key, hrest, Function.update_self]
  unfold setDig
  rw [dig_tup n r t h a ha]
  have := key (tup n r t h)
  rw [ht] at this
  omega

section
variable (n r m m' : ℕ) (R : (Fin r → Fin n) → (Fin r → Fin n) → Prop)

def Sim (x y : ℕ) : Prop :=
  (∀ t, n ^ r ≤ t → x.testBit t = false) ∧ (∀ t, n ^ r ≤ t → y.testBit t = false) ∧
  ∀ (t t' : ℕ) (h : t < n ^ r) (h' : t' < n ^ r), R (tup n r t h) (tup n r t' h') →
    x.testBit t = y.testBit t'

lemma Sim_zero : Sim n r R 0 0 :=
  ⟨fun _ _ => Nat.zero_testBit _, fun _ _ => Nat.zero_testBit _, fun _ _ _ _ _ => by simp⟩

lemma Sim_mask (p q : ℕ → Bool)
    (h : ∀ (t t' : ℕ) (h : t < n ^ r) (h' : t' < n ^ r), R (tup n r t h) (tup n r t' h') → p t = q t') :
    Sim n r R (maskOf (n ^ r) p) (maskOf (n ^ r) q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have : ¬ t < n ^ r := by omega
    rw [maskOf_testBit]; simp [this]
  · intro t ht
    have : ¬ t < n ^ r := by omega
    rw [maskOf_testBit]; simp [this]
  · intro t t' h1 h2 hR
    rw [maskOf_testBit, maskOf_testBit, h t t' h1 h2 hR]
    simp [h1, h2]

lemma Sim_getRel (s s' : List ℕ) (h : List.Forall₂ (Sim n r R) s s') (i : ℕ) :
    Sim n r R (getRel s i) (getRel s' i) := by
  unfold getRel
  generalize i - 1 = j
  induction h generalizing j with
  | nil => simpa using Sim_zero n r R
  | cons hx _ ih =>
    cases j with
    | zero => simpa using hx
    | succ j => simpa using ih j

def good : Rule → Prop
  | .E a b => (1 ≤ a ∧ a ≤ r) ∧ (1 ≤ b ∧ b ≤ r)
  | .eq a b => (1 ≤ a ∧ a ≤ r) ∧ (1 ≤ b ∧ b ≤ r)
  | .lt _ _ => False
  | .ex a _ => 1 ≤ a ∧ a ≤ r
  | _ => True

lemma wf_good (d : ℕ) (j : ℕ) (rules : List Rule) (h : wfAux r d false j rules = true) :
    ∀ rl ∈ rules, good r rl := by
  induction rules generalizing j with
  | nil => simp
  | cons a l ih =>
    unfold wfAux at h
    simp only [Bool.and_eq_true] at h
    intro rl hrl
    rcases List.mem_cons.1 hrl with rfl | hrl
    · have h1 := h.1
      cases rl <;> simp [good] at h1 ⊢ <;> omega
    · exact ih _ h.2 rl hrl

variable (hE : ∀ f g, R f g → ∀ i j, adj m (f i) (f j) = adj m' (g i) (g j))
variable (hQ : ∀ f g, R f g → ∀ i j, (f i = f j ↔ g i = g j))
variable (hforth : ∀ f g, R f g → ∀ k z, ∃ z', R (Function.update f k z) (Function.update g k z'))
variable (hback : ∀ f g, R f g → ∀ k z', ∃ z, R (Function.update f k z) (Function.update g k z'))
include hE hQ hforth hback

lemma Sim_eval (prv prv' cur cur' : List ℕ) (hp : List.Forall₂ (Sim n r R) prv prv')
    (hc : List.Forall₂ (Sim n r R) cur cur') (rl : Rule) (hg : good r rl) :
    Sim n r R (evalRule n r m prv cur rl) (evalRule n r m' prv' cur' rl) := by
  cases rl with
  | E a b =>
    obtain ⟨ha, hb⟩ := hg
    apply Sim_mask
    intro t t' h h' hR
    have a1 : a - 1 < r := by omega
    have b1 : b - 1 < r := by omega
    rw [dig_tup n r t h a a1, dig_tup n r t h b b1, dig_tup n r t' h' a a1,
      dig_tup n r t' h' b b1]
    exact hE _ _ hR _ _
  | eq a b =>
    obtain ⟨ha, hb⟩ := hg
    apply Sim_mask
    intro t t' h h' hR
    have a1 : a - 1 < r := by omega
    have b1 : b - 1 < r := by omega
    rw [dig_tup n r t h a a1, dig_tup n r t h b b1, dig_tup n r t' h' a a1,
      dig_tup n r t' h' b b1]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, Fin.val_inj]
    exact hQ _ _ hR _ _
  | lt a b => exact absurd hg (by simp [good])
  | and i k =>
    have x := Sim_getRel n r R _ _ hc i
    have y := Sim_getRel n r R _ _ hc k
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp [evalRule, Nat.testBit_and, x.1 t ht]
    · intro t ht
      simp [evalRule, Nat.testBit_and, x.2.1 t ht]
    · intro t t' h h' hR
      simp only [evalRule, Nat.testBit_and, x.2.2 t t' h h' hR, y.2.2 t t' h h' hR]
  | or i k =>
    have x := Sim_getRel n r R _ _ hc i
    have y := Sim_getRel n r R _ _ hc k
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp [evalRule, Nat.testBit_or, x.1 t ht, y.1 t ht]
    · intro t ht
      simp [evalRule, Nat.testBit_or, x.2.1 t ht, y.2.1 t ht]
    · intro t t' h h' hR
      simp only [evalRule, Nat.testBit_or, x.2.2 t t' h h' hR, y.2.2 t t' h h' hR]
  | not i =>
    have x := Sim_getRel n r R _ _ hc i
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have : ¬ t < n ^ r := by omega
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, x.1 t ht]
      simp [this]
    · intro t ht
      have : ¬ t < n ^ r := by omega
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, x.2.1 t ht]
      simp [this]
    · intro t t' h h' hR
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, x.2.2 t t' h h' hR]
      simp [h, h']
  | ex a i =>
    have ha : 1 ≤ a ∧ a ≤ r := hg
    have a1 : a - 1 < r := by omega
    have x := Sim_getRel n r R _ _ hc i
    apply Sim_mask
    intro t t' h h' hR
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range]
    have tr : ∀ z z' : Fin n,
        R (Function.update (tup n r t h) ⟨a - 1, a1⟩ z)
          (Function.update (tup n r t' h') ⟨a - 1, a1⟩ z') →
        (getRel cur i).testBit (setDig n t a z.val)
          = (getRel cur' i).testBit (setDig n t' a z'.val) := by
      intro z z' hz
      rw [setDig_tup n r t h a a1 z, setDig_tup n r t' h' a a1 z']
      apply x.2.2 _ _ (Fin.isLt _) (Fin.isLt _)
      unfold tup at hz ⊢
      simpa only [Fin.eta, Equiv.symm_apply_apply] using hz
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨z', hz⟩ := hforth _ _ hR ⟨a - 1, a1⟩ ⟨v, hv⟩
      refine ⟨z'.val, z'.isLt, ?_⟩
      rw [← tr ⟨v, hv⟩ z' hz]
      exact hb
    · rintro ⟨v, hv, hb⟩
      obtain ⟨z, hz⟩ := hback _ _ hR ⟨a - 1, a1⟩ ⟨v, hv⟩
      refine ⟨z.val, z.isLt, ?_⟩
      rw [tr z ⟨v, hv⟩ hz]
      exact hb
  | prev i => exact Sim_getRel n r R _ _ hp i

lemma Sim_round (rules : List Rule) (hg : ∀ rl ∈ rules, good r rl) (prv prv' : List ℕ)
    (hp : List.Forall₂ (Sim n r R) prv prv') :
    List.Forall₂ (Sim n r R) (PEqualNP.UniformTemplate.round n r m rules prv)
      (PEqualNP.UniformTemplate.round n r m' rules prv') := by
  unfold PEqualNP.UniformTemplate.round
  have main : ∀ (l : List Rule), (∀ rl ∈ l, good r rl) → ∀ cur cur',
      List.Forall₂ (Sim n r R) cur cur' →
      List.Forall₂ (Sim n r R) (l.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur)
        (l.foldl (fun cur rl => cur ++ [evalRule n r m' prv' cur rl]) cur') := by
    intro l
    induction l with
    | nil => intro _ cur cur' h; simpa using h
    | cons a l ih =>
      intro hl cur cur' h
      simp only [List.foldl_cons]
      apply ih (fun rl hrl => hl rl (List.mem_cons_of_mem _ hrl))
      apply List.rel_append h
      exact List.Forall₂.cons
        (Sim_eval n r m m' R hE hQ hforth hback _ _ _ _ hp h a (hl a List.mem_cons_self))
        List.Forall₂.nil
  exact main rules hg [] [] List.Forall₂.nil

lemma Sim_iter (rules : List Rule) (hg : ∀ rl ∈ rules, good r rl) (k : ℕ) (s s' : List ℕ)
    (hs : List.Forall₂ (Sim n r R) s s') :
    List.Forall₂ (Sim n r R) (iter n r m rules k s) (iter n r m' rules k s') := by
  induction k generalizing s s' with
  | zero => simpa [iter] using hs
  | succ k ih =>
    simp only [iter]
    exact ih _ _ (Sim_round n r m m' R hE hQ hforth hback rules hg _ _ hs)

lemma answer_eq (htot : ∀ f, ∃ g, R f g) (htot' : ∀ g, ∃ f, R f g)
    (rules : List Rule) (hg : ∀ rl ∈ rules, good r rl) :
    answer n r m rules = answer n r m' rules := by
  have h0 : List.Forall₂ (Sim n r R) (rules.map fun _ => 0) (rules.map fun _ => 0) := by
    clear hg
    induction rules with
    | nil => exact List.Forall₂.nil
    | cons a l ih => exact List.Forall₂.cons (Sim_zero n r R) ih
  have h := Sim_getRel n r R _ _
    (Sim_iter n r m m' R hE hQ hforth hback rules hg (rules.length * n ^ r) _ _ h0) rules.length
  unfold answer
  simp only []
  revert h
  generalize getRel (iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0))
    rules.length = x
  generalize getRel (iter n r m' rules (rules.length * n ^ r) (rules.map fun _ => 0))
    rules.length = y
  intro h
  have full : ∀ z : ℕ, (∀ t, n ^ r ≤ t → z.testBit t = false) →
      (z = 2 ^ (n ^ r) - 1 ↔ ∀ t, t < n ^ r → z.testBit t = true) := by
    intro z hz
    constructor
    · intro e t ht
      rw [e, Nat.testBit_two_pow_sub_one]
      simpa using ht
    · intro hh
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_two_pow_sub_one]
      by_cases ht : t < n ^ r
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_16
      · rw [hh t ht]; simp [ht]
      · rw [hz t (by omega)]; simp [ht]
  have hxy : x = 2 ^ (n ^ r) - 1 ↔ y = 2 ^ (n ^ r) - 1 := by
    rw [full x h.1, full y h.2.1]
    have back : ∀ f : Fin r → Fin n, ∃ (t : ℕ) (ht : t < n ^ r), tup n r t ht = f := by
      intro f
      refine ⟨(finFunctionFinEquiv f).val, Fin.isLt _, ?_⟩
      unfold tup
      simp only [Fin.eta, Equiv.symm_apply_apply]
    constructor
    · intro hh t' ht'
      obtain ⟨f, hf⟩ := htot' (tup n r t' ht')
      obtain ⟨t, ht, e⟩ := back f
      rw [← e] at hf
      rw [← h.2.2 t t' ht ht' hf]
      exact hh t ht
    · intro hh t ht
      obtain ⟨g, hg'⟩ := htot (tup n r t ht)
      obtain ⟨t', ht', e⟩ := back g
      rw [← e] at hg'
      rw [h.2.2 t t' ht ht' hg']
      exact hh t' ht'
  rw [Bool.eq_iff_iff]
  simpa only [beq_iff_eq] using hxy

end

private theorem wm__gh_jkivilin_c7a04c3b_16 : True := trivial

abbrev V (E B : Type) := (E × Bool) ⊕ (B × Bool × Bool × Bool)

section
variable {E B : Type} [DecidableEq E] [DecidableEq B] (I : B → Fin 4 → E)

def sl0 (s : Bool) : Fin 4 := if s then 2 else 0
def sl1 (s : Bool) : Fin 4 := if s then 3 else 1

def A (c : B → Bool) : V E B → V E B → Prop
  | .inl (e, x), .inl (e', y) => e = e' ∧ x ≠ y
  | .inl (e, x), .inr (v, s, a, b) =>
      (e = I v (sl0 s) ∧ x = !a) ∨ (e = I v (sl1 s) ∧ x = !b)
  | .inr (v, s, a, b), .inl (e, x) =>
      (e = I v (sl0 s) ∧ x = !a) ∨ (e = I v (sl1 s) ∧ x = !b)
  | .inr (v, s, a, b), .inr (v', s', a', b') =>
      v = v' ∧ (a ^^ b ^^ (s && c v)) ≠ (a' ^^ b' ^^ (s' && c v'))

lemma A_symm (c : B → Bool) (p q : V E B) : A I c p q ↔ A I c q p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rcases q with ⟨e', y⟩ | ⟨v', s', a', b'⟩
  · simp only [A]; exact and_congr eq_comm ne_comm
  · simp only [A]
  · simp only [A]
  · simp only [A]
    constructor
    · rintro ⟨h, k⟩; exact ⟨h.symm, k.symm⟩
    · rintro ⟨h, k⟩; exact ⟨h.symm, k.symm⟩

lemma A_irrefl (c : B → Bool) (p : V E B) : ¬ A I c p p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> simp [A]

def dF (F : E → Bool) (v : B) : Bool :=
  F (I v 0) ^^ F (I v 1) ^^ F (I v 2) ^^ F (I v 3)

def φ (F : E → Bool) : V E B → V E B
  | .inl (e, x) => .inl (e, x ^^ F e)
  | .inr (v, s, a, b) => .inr (v, s, a ^^ F (I v (sl0 s)), b ^^ F (I v (sl1 s)))

def base : V E B → Option B
  | .inl _ => none
  | .inr p => some p.1

lemma base_phi (F : E → Bool) (p : V E B) : base (φ I F p) = base p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rfl

lemma phi_phi (F : E → Bool) (p : V E B) : φ I F (φ I F p) = p := by
  have h : ∀ x y : Bool, ((x ^^ y) ^^ y) = x := by decide
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> simp only [φ, h]

lemma phi_zero (p : V E B) : φ I (fun _ => false) p = p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> simp only [φ, Bool.xor_false]

lemma A_phi (c : B → Bool) (F : E → Bool) (p q : V E B) :
    A I (fun v => c v ^^ dF I F v) (φ I F p) (φ I F q) ↔ A I c p q := by
  have h1 : ∀ x a f : Bool, ((x ^^ f) = !(a ^^ f)) ↔ (x = !a) := by decide
  have h2 : ∀ (e e' : E) (x a : Bool),
      (e = e' ∧ (x ^^ F e) = !(a ^^ F e')) ↔ (e = e' ∧ x = !a) := by
    intro e e' x a
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, (h1 _ _ _).1 h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, (h1 _ _ _).2 h⟩
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rcases q with ⟨e', y⟩ | ⟨v', s', a', b'⟩
  · simp only [A, φ]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, fun k => h (by rw [k])⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, fun k => h (by
        have := congrArg (fun z => z ^^ F e) k
        simpa using this)⟩
  · simp only [A, φ, h2]
  · simp only [A, φ, h2]
  · simp only [A, φ]
    apply and_congr_right
    rintro rfl
    have key : ∀ (s a b : Bool),
        ((a ^^ F (I v (sl0 s))) ^^ (b ^^ F (I v (sl1 s))) ^^ (s && (c v ^^ dF I F v)))
        = ((a ^^ b ^^ (s && c v)) ^^ (F (I v 0) ^^ F (I v 1))) := by
      intro s a b
      unfold dF
      cases s <;> simp only [sl0, sl1, Bool.false_eq_true, if_false, if_true] <;>
        generalize F (I v 0) = f0 <;> generalize F (I v 1) = f1 <;>
        generalize F (I v 2) = f2 <;> generalize F (I v 3) = f3 <;>
        generalize c v = d <;> revert a b d f0 f1 f2 f3 <;> decide
    rw [key, key]
    have h3 : ∀ x y z : Bool, ((x ^^ z) ≠ (y ^^ z)) ↔ x ≠ y := by decide
    exact h3 _ _ _

lemma A_charge (c c' : B → Bool) (w : B) (h : ∀ v, v ≠ w → c v = c' v)
    (p q : V E B) (hp : base p ≠ some w) : A I c p q ↔ A I c' p q := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rcases q with ⟨e', y⟩ | ⟨v', s', a', b'⟩
  · simp only [A]
  · simp only [A]
  · simp only [A]
  · simp only [A]
    apply and_congr_right
    rintro rfl
    have : v ≠ w := fun e => hp (by simp [base, e])
    rw [h v this]

def col0 : V E B → Fin 3
  | .inl (_, x) => if x then 1 else 0
  | .inr (_, _, a, b) => if a = b then (if a then 1 else 0) else 2

lemma col0_proper (p q : V E B) (h : A I (fun _ => false) p q) : col0 p ≠ col0 q := by
  have h1 : ∀ x a b : Bool, x = !a →
      (if x then (1 : Fin 3) else 0) ≠ (if a = b then (if a then 1 else 0) else 2) := by decide
  have h1' : ∀ x a b : Bool, x = !b →
      (if x then (1 : Fin 3) else 0) ≠ (if a = b then (if a then 1 else 0) else 2) := by decide
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rcases q with ⟨e', y⟩ | ⟨v', s', a', b'⟩
  · simp only [A] at h
    have h2 : ∀ x y : Bool, x ≠ y → (if x then (1 : Fin 3) else 0) ≠ (if y then 1 else 0) := by decide
    exact h2 _ _ h.2
  · simp only [A] at h
    rcases h with h | h
    · exact h1 _ _ _ h.2
    · exact h1' _ _ _ h.2
  · simp only [A] at h
    rcases h with h | h
    · exact (h1 _ _ _ h.2).symm
    · exact (h1' _ _ _ h.2).symm
  · simp only [A, Bool.and_false, Bool.xor_false] at h
    have h2 : ∀ a b a' b' : Bool, (a ^^ b) ≠ (a' ^^ b') →
        (if a = b then (if a then (1 : Fin 3) else 0) else 2)
          ≠ (if a' = b' then (if a' then 1 else 0) else 2) := by decide
    exact h2 _ _ _ _ h.2

def ori (x y : Fin 3) : Bool := decide (y = x + 2)

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma side0 :∀ p0 p1 q0 q1 : Fin 3, p0 ≠ p1 → q0 ≠ q1 → (ori p0 p1 ^^ ori q0 q1) = false →
    ∀ k00 : Fin 3, k00 ≠ p1 → k00 ≠ q1 → ∀ k11 : Fin 3, k11 ≠ p0 → k11 ≠ q0 →
    ∀ k01 : Fin 3, k01 ≠ p1 → k01 ≠ q0 → k01 ≠ k00 → k01 ≠ k11 →
    ∀ k10 : Fin 3, k10 ≠ p0 → k10 ≠ q1 → k10 ≠ k00 → k10 ≠ k11 → k00 ≠ k11 := by
  unfold ori; decide

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma side1 :∀ p0 p1 q0 q1 : Fin 3, p0 ≠ p1 → q0 ≠ q1 → (ori p0 p1 ^^ ori q0 q1) = true →
    ∀ k00 : Fin 3, k00 ≠ p1 → k00 ≠ q1 → ∀ k11 : Fin 3, k11 ≠ p0 → k11 ≠ q0 →
    ∀ k01 : Fin 3, k01 ≠ p1 → k01 ≠ q0 → k01 ≠ k00 → k01 ≠ k11 →
    ∀ k10 : Fin 3, k10 ≠ p0 → k10 ≠ q1 → k10 ≠ k00 → k10 ≠ k11 → k01 ≠ k10 := by
  unfold ori; decide

set_option synthInstance.maxSize 4000 in
lemma four3 : ∀ p q u s : Fin 3, p ≠ q → u ≠ s → p ≠ u → p ≠ s → q ≠ u → q ≠ s → False := by
  decide

lemma gadget (c : B → Bool) (χ : V E B → Fin 3) (hχ : ∀ p q, A I c p q → χ p ≠ χ q)
    (v : B) :
    dF I (fun e => ori (χ (.inl (e, false))) (χ (.inl (e, true)))) v = c v := by
  have hpair : ∀ e : E, χ (.inl (e, false)) ≠ χ (.inl (e, true)) := by
    intro e
    apply hχ
    simp [A]
  have side : ∀ s : Bool, ∃ a b a' b' : Bool,
      (a ^^ b) = (ori (χ (.inl (I v (sl0 s), false))) (χ (.inl (I v (sl0 s), true)))
        ^^ ori (χ (.inl (I v (sl1 s), false))) (χ (.inl (I v (sl1 s), true))))
      ∧ (a' ^^ b') = (a ^^ b)
      ∧ χ (.inr (v, s, a, b)) ≠ χ (.inr (v, s, a', b')) := by
    intro s
    have l0 : ∀ a b : Bool, χ (.inr (v, s, a, b)) ≠ χ (.inl (I v (sl0 s), !a)) := by
      intro a b
      apply hχ
      simp [A]
    have l1 : ∀ a b : Bool, χ (.inr (v, s, a, b)) ≠ χ (.inl (I v (sl1 s), !b)) := by
      intro a b
      apply hχ
      simp [A]
    have cyc : ∀ a b a' b' : Bool, (a ^^ b) ≠ (a' ^^ b') →
        χ (.inr (v, s, a, b)) ≠ χ (.inr (v, s, a', b')) := by
      intro a b a' b' h
      apply hχ
      refine ⟨rfl, fun k => h ?_⟩
      have := congrArg (fun z => z ^^ (s && c v)) k
      simpa using this
    cases hσ : (ori (χ (.inl (I v (sl0 s), false))) (χ (.inl (I v (sl0 s), true)))
        ^^ ori (χ (.inl (I v (sl1 s), false))) (χ (.inl (I v (sl1 s), true))))
    · refine ⟨false, false, true, true, rfl, rfl, ?_⟩
      exact side0 _ _ _ _ (hpair _) (hpair _) hσ
        _ (l0 false false) (l1 false false) _ (l0 true true) (l1 true true)
        _ (l0 false true) (l1 false true) (cyc _ _ _ _ (by decide)) (cyc _ _ _ _ (by decide))
        _ (l0 true false) (l1 true false) (cyc _ _ _ _ (by decide)) (cyc _ _ _ _ (by decide))
    · refine ⟨false, true, true, false, rfl, rfl, ?_⟩
      exact side1 _ _ _ _ (hpair _) (hpair _) hσ
        _ (l0 false false) (l1 false false) _ (l0 true true) (l1 true true)
        _ (l0 false true) (l1 false true) (cyc _ _ _ _ (by decide)) (cyc _ _ _ _ (by decide))
        _ (l0 true false) (l1 true false) (cyc _ _ _ _ (by decide)) (cyc _ _ _ _ (by decide))
  obtain ⟨a, b, a', b', e1, e1', n1⟩ := side false
  obtain ⟨x, y, x', y', e2, e2', n2⟩ := side true
  simp only [sl0, sl1, Bool.false_eq_true, if_false, if_true] at e1 e2
  unfold dF
  simp only []
  rw [Bool.xor_assoc (_ ^^ _), ← e1, ← e2]
  by_contra hne
  have hk : ∀ k l d : Bool, (k ^^ l) ≠ d → k ≠ (l ^^ d) := by decide
  have h12 := hk _ _ _ hne
  have cross : ∀ p q p' q' : Bool, (p ^^ q) = (a ^^ b) → (p' ^^ q') = (x ^^ y) →
      χ (.inr (v, false, p, q)) ≠ χ (.inr (v, true, p', q')) := by
    intro p q p' q' h h'
    apply hχ
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_and, Bool.true_and, Bool.xor_false]
    rw [h, h']
    exact h12
  have c1 := cross a b x y rfl rfl
  have c2 := cross a b x' y' rfl e2'
  have c3 := cross a' b' x y e1' rfl
  have c4 := cross a' b' x' y' e1' e2'
  exact four3 _ _ _ _ n1 n2 c1 c2 c3 c4

/-- the flip of a sum of two edge sets -/
lemma dF_xor (F G : E → Bool) (v : B) :
    dF I (fun x => F x ^^ G x) v = (dF I F v ^^ dF I G v) := by
  unfold dF
  have l : ∀ a b c d a' b' c' d' : Bool,
      ((a ^^ a') ^^ (b ^^ b') ^^ (c ^^ c') ^^ (d ^^ d'))
        = ((a ^^ b ^^ c ^^ d) ^^ (a' ^^ b' ^^ c' ^^ d')) := by decide
  exact l _ _ _ _ _ _ _ _

-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_17
end

/-! ### The torus base on (k+1) x (k+1) vertices -/

abbrev Bt (k : ℕ) := ZMod (k + 1) × ZMod (k + 1)
abbrev Et (k : ℕ) := Bt k × Bool

/-- slots of the base vertex (i, j): the horizontal edges h(i,j), h(i,j-1) and the vertical edges v(i,j), v(i-1,j) -/
def It (k : ℕ) (v : Bt k) : Fin 4 → Et k
  | ⟨0, _⟩ => (v, false)
  | ⟨1, _⟩ => ((v.1, v.2 - 1), false)
  | ⟨2, _⟩ => (v, true)
  | ⟨_ + 3, _⟩ => ((v.1 - 1, v.2), true)

private theorem wm__gh_jkivilin_c7a04c3b_17 : True := trivial

lemma It_0 (k : ℕ) (v : Bt k) : It k v 0 = (v, false) := rfl
lemma It_1 (k : ℕ) (v : Bt k) : It k v 1 = ((v.1, v.2 - 1), false) := rfl
lemma It_2 (k : ℕ) (v : Bt k) : It k v 2 = (v, true) := rfl
lemma It_3 (k : ℕ) (v : Bt k) : It k v 3 = ((v.1 - 1, v.2), true) := rfl

/-- the base position of a pebble -/
def cop (k : ℕ) : V (Et k) (Bt k) → Bt k
  | .inl (e, _) => e.1
  | .inr (v, _) => v

lemma cop_phi (k : ℕ) (F : Et k → Bool) (p : V (Et k) (Bt k)) : cop k (φ (It k) F p) = cop k p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rfl

lemma base_cop (k : ℕ) (p : V (Et k) (Bt k)) (w : Bt k) (h : base p = some w) : cop k p = w := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩
  · cases h
  · exact Option.some.inj h

lemma It_row (k : ℕ) (v : Bt k) (t : Fin 4) : (It k v t).2 = true ∨ (It k v t).1.1 = v.1 := by
  fin_cases t
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

lemma It_col (k : ℕ) (v : Bt k) (t : Fin 4) : (It k v t).2 = false ∨ (It k v t).1.2 = v.2 := by
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

/-- two edge sets that differ only on horizontal edges of row i flip a pebble off that row in the same way -/
lemma phi_congr_row (k : ℕ) (F F' : Et k → Bool) (i : ZMod (k + 1))
    (h : ∀ e : Et k, ¬ (e.2 = false ∧ e.1.1 = i) → F' e = F e)
    (p : V (Et k) (Bt k)) (hp : (cop k p).1 ≠ i) : φ (It k) F' p = φ (It k) F p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩
  · have : F' e = F e := h e (fun hh => hp hh.2)
    simp only [φ, this]
  · have : ∀ t : Fin 4, F' (It k v t) = F (It k v t) := by
      intro t
      apply h
      rintro ⟨h1, h2⟩
      rcases It_row k v t with h3 | h3
      · rw [h3] at h1; cases h1
      · exact hp (h3.symm.trans h2)
    simp only [φ, this]

lemma phi_congr_col (k : ℕ) (F F' : Et k → Bool) (j : ZMod (k + 1))
    (h : ∀ e : Et k, ¬ (e.2 = true ∧ e.1.2 = j) → F' e = F e)
    (p : V (Et k) (Bt k)) (hp : (cop k p).2 ≠ j) : φ (It k) F' p = φ (It k) F p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩
  · have : F' e = F e := h e (fun hh => hp hh.2)
    simp only [φ, this]
  · have : ∀ t : Fin 4, F' (It k v t) = F (It k v t) := by
      intro t
      apply h
      rintro ⟨h1, h2⟩
      rcases It_col k v t with h3 | h3
      · rw [h3] at h1; cases h1
      · exact hp (h3.symm.trans h2)
    simp only [φ, this]

/-- one horizontal edge moves the charge one step along its row -/
lemma dF_hedge (k : ℕ) (u v : Bt k) :
    dF (It k) (fun x => decide (x = (u, false))) v = (decide (v = u) ^^ decide (v = (u.1, u.2 + 1))) := by
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := u
  have e1 : decide (It k (a, b) 0 = ((c, d), false)) = decide (((a, b) : Bt k) = (c, d)) := by
    apply decide_eq_decide.2
    show (((a, b) : Bt k), false) = ((c, d), false) ↔ _
    simp only [Prod.mk.injEq, and_true]
  have e2 : decide (It k (a, b) 1 = ((c, d), false)) = decide (((a, b) : Bt k) = (c, d + 1)) := by
    apply decide_eq_decide.2
    show (((a, b - 1) : Bt k), false) = ((c, d), false) ↔ _
    simp only [Prod.mk.injEq, and_true]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, (sub_add_cancel b 1).symm⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, add_sub_cancel_right d 1⟩
  have e3 : decide (It k (a, b) 2 = ((c, d), false)) = false := by
    apply decide_eq_false
    show ¬ ((((a, b) : Bt k), true) = ((c, d), false))
    simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, not_false_eq_true]
  have e4 : decide (It k (a, b) 3 = ((c, d), false)) = false := by
    apply decide_eq_false
    show ¬ ((((a - 1, b) : Bt k), true) = ((c, d), false))
    simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, not_false_eq_true]
  show (decide (It k (a, b) 0 = ((c, d), false)) ^^ decide (It k (a, b) 1 = ((c, d), false))
    ^^ decide (It k (a, b) 2 = ((c, d), false)) ^^ decide (It k (a, b) 3 = ((c, d), false)))
    = (decide (((a, b) : Bt k) = (c, d)) ^^ decide (((a, b) : Bt k) = (c, d + 1)))
  rw [e1, e2, e3, e4, Bool.xor_false, Bool.xor_false]

/-- one vertical edge moves the charge one step along its column -/
lemma dF_vedge (k : ℕ) (u v : Bt k) :
    dF (It k) (fun x => decide (x = (u, true))) v = (decide (v = u) ^^ decide (v = (u.1 + 1, u.2))) := by
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := u
  have e1 : decide (It k (a, b) 2 = ((c, d), true)) = decide (((a, b) : Bt k) = (c, d)) := by
    apply decide_eq_decide.2
    show (((a, b) : Bt k), true) = ((c, d), true) ↔ _
    simp only [Prod.mk.injEq, and_true]
  have e2 : decide (It k (a, b) 3 = ((c, d), true)) = decide (((a, b) : Bt k) = (c + 1, d)) := by
    apply decide_eq_decide.2
    show (((a - 1, b) : Bt k), true) = ((c, d), true) ↔ _
    simp only [Prod.mk.injEq, and_true]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨(sub_add_cancel a 1).symm, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨add_sub_cancel_right c 1, rfl⟩
  have e3 : decide (It k (a, b) 0 = ((c, d), true)) = false := by
    apply decide_eq_false
    show ¬ ((((a, b) : Bt k), false) = ((c, d), true))
    simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, not_false_eq_true]
  have e4 : decide (It k (a, b) 1 = ((c, d), true)) = false := by
    apply decide_eq_false
    show ¬ ((((a, b - 1) : Bt k), false) = ((c, d), true))
    simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, not_false_eq_true]
  show (decide (It k (a, b) 0 = ((c, d), true)) ^^ decide (It k (a, b) 1 = ((c, d), true))
    ^^ decide (It k (a, b) 2 = ((c, d), true)) ^^ decide (It k (a, b) 3 = ((c, d), true)))
    = (decide (((a, b) : Bt k) = (c, d)) ^^ decide (((a, b) : Bt k) = (c + 1, d)))
  rw [e1, e2, e3, e4, Bool.false_xor, Bool.false_xor]

lemma row_walk (k : ℕ) (v0 w : Bt k) (F : Et k → Bool)
    (hF : ∀ v, dF (It k) F v = (decide (v = v0) ^^ decide (v = w))) (n : ℕ) :
    ∃ F' : Et k → Bool, (∀ v, dF (It k) F' v = (decide (v = v0) ^^ decide (v = (w.1, w.2 + (n : ZMod (k + 1)))))) ∧
      ∀ e : Et k, ¬ (e.2 = false ∧ e.1.1 = w.1) → F' e = F e := by
  induction n with
  | zero =>
    refine ⟨F, fun v => ?_, fun _ _ => rfl⟩
    rw [hF v, Nat.cast_zero, add_zero]
  | succ n ih =>
    obtain ⟨F', h1, h2⟩ := ih
    refine ⟨fun x => F' x ^^ decide (x = ((w.1, w.2 + (n : ZMod (k + 1))), false)), fun v => ?_, fun e he => ?_⟩
    · rw [dF_xor, h1, dF_hedge]
      have l : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by decide
      rw [l, Nat.cast_succ, add_assoc]
    · have : decide (e = ((w.1, w.2 + (n : ZMod (k + 1))), false)) = false := by
        apply decide_eq_false
        intro hh
        apply he
        rw [hh]
        exact ⟨rfl, rfl⟩
      simp only [this, Bool.xor_false]
      exact h2 e he

lemma col_walk (k : ℕ) (v0 w : Bt k) (F : Et k → Bool)
    (hF : ∀ v, dF (It k) F v = (decide (v = v0) ^^ decide (v = w))) (n : ℕ) :
    ∃ F' : Et k → Bool, (∀ v, dF (It k) F' v = (decide (v = v0) ^^ decide (v = (w.1 + (n : ZMod (k + 1)), w.2)))) ∧
      ∀ e : Et k, ¬ (e.2 = true ∧ e.1.2 = w.2) → F' e = F e := by
  induction n with
  | zero =>
    refine ⟨F, fun v => ?_, fun _ _ => rfl⟩
    rw [hF v, Nat.cast_zero, add_zero]
  | succ n ih =>
    obtain ⟨F', h1, h2⟩ := ih
    refine ⟨fun x => F' x ^^ decide (x = ((w.1 + (n : ZMod (k + 1)), w.2), true)), fun v => ?_, fun e he => ?_⟩
    · rw [dF_xor, h1, dF_vedge]
      have l : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by decide
      rw [l, Nat.cast_succ, add_assoc]
    · have : decide (e = ((w.1 + (n : ZMod (k + 1)), w.2), true)) = false := by
        apply decide_eq_false
        intro hh
        apply he
        rw [hh]
        exact ⟨rfl, rfl⟩
      simp only [this, Bool.xor_false]
      exact h2 e he

lemma row_move (k : ℕ) (v0 w : Bt k) (F : Et k → Bool)
    (hF : ∀ v, dF (It k) F v = (decide (v = v0) ^^ decide (v = w))) (j : ZMod (k + 1)) :
    ∃ F' : Et k → Bool, (∀ v, dF (It k) F' v = (decide (v = v0) ^^ decide (v = (w.1, j)))) ∧
      ∀ e : Et k, ¬ (e.2 = false ∧ e.1.1 = w.1) → F' e = F e := by
  obtain ⟨F', h1, h2⟩ := row_walk k v0 w F hF (j - w.2).val
  refine ⟨F', fun v => ?_, h2⟩
  rw [h1 v, ZMod.natCast_zmod_val, add_sub_cancel]

lemma col_move (k : ℕ) (v0 w : Bt k) (F : Et k → Bool)
    (hF : ∀ v, dF (It k) F v = (decide (v = v0) ^^ decide (v = w))) (i : ZMod (k + 1)) :
    ∃ F' : Et k → Bool, (∀ v, dF (It k) F' v = (decide (v = v0) ^^ decide (v = (i, w.2)))) ∧
      ∀ e : Et k, ¬ (e.2 = true ∧ e.1.2 = w.2) → F' e = F e := by
  obtain ⟨F', h1, h2⟩ := col_walk k v0 w F hF (i - w.1).val
  refine ⟨F', fun v => ?_, h2⟩
  rw [h1 v, ZMod.natCast_zmod_val, add_sub_cancel]

/-- k pebbles leave one of k+1 values free -/
lemma free_val (k : ℕ) (c : Fin k → ZMod (k + 1)) : ∃ x, ∀ a, c a ≠ x := by
  by_contra h
  have surj : Function.Surjective c := by
    intro x
    by_contra hx
    exact h ⟨x, fun a ha => hx ⟨a, ha⟩⟩
  have := Fintype.card_le_of_surjective c surj
  rw [ZMod.card, Fintype.card_fin] at this
  omega

/-- the charge vertex has a row or a column without pebbles -/
def Inv (k : ℕ) (w : Bt k) (c : Fin k → Bt k) : Prop :=
  (∀ a, (c a).1 ≠ w.1) ∨ (∀ a, (c a).2 ≠ w.2)

lemma Inv_ne (k : ℕ) (w : Bt k) (c : Fin k → Bt k) (h : Inv k w c) (a : Fin k) : c a ≠ w := by
  intro e
  rcases h with h | h
  · exact h a (by rw [e])
  · exact h a (by rw [e])

/-- the robber move: whatever pebble is lifted and wherever it lands, the charge can slide to a place that is good again,
without changing the flip of any pebble that was on the board -/
lemma move (k : ℕ) (v0 w : Bt k) (F : Et k → Bool)
    (hF : ∀ v, dF (It k) F v = (decide (v = v0) ^^ decide (v = w)))
    (c : Fin k → Bt k) (hinv : Inv k w c) (c' : Fin k → Bt k) :
    ∃ (w' : Bt k) (F' : Et k → Bool),
      (∀ v, dF (It k) F' v = (decide (v = v0) ^^ decide (v = w'))) ∧ Inv k w' c' ∧
      ∀ p : V (Et k) (Bt k), (∃ a, cop k p = c a) → φ (It k) F' p = φ (It k) F p := by
  obtain ⟨x, hx⟩ := free_val k (fun a => (c' a).1)
  obtain ⟨y, hy⟩ := free_val k (fun a => (c' a).2)
  rcases hinv with h | h
  · obtain ⟨F', h1, h2⟩ := row_move k v0 w F hF y
    refine ⟨(w.1, y), F', h1, Or.inr hy, ?_⟩
    rintro p ⟨a, ha⟩
    exact phi_congr_row k F F' w.1 h2 p (ha ▸ h a)
  · obtain ⟨F', h1, h2⟩ := col_move k v0 w F hF x
    refine ⟨(x, w.2), F', h1, Or.inl hx, ?_⟩
    rintro p ⟨a, ha⟩
    exact phi_congr_col k F F' w.2 h2 p (ha ▸ h a)

/-- one odd charge on the torus has no edge bits: every edge sits in two slots -/
lemma no_bits (k : ℕ) (v0 : Bt k) (β : Et k → Bool) (h : ∀ v, dF (It k) β v = decide (v = v0)) : False := by
  let b : Et k → ZMod 2 := fun e => if β e then 1 else 0
  have conv : ∀ a b c d e : Bool, (a ^^ b ^^ c ^^ d) = e →
      (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) + (if c then 1 else 0)
        + (if d then 1 else 0) = (if e then 1 else 0) := by decide
  have hrow : ∀ v : Bt k, b (v, false) + b ((v.1, v.2 - 1), false) + b (v, true) + b ((v.1 - 1, v.2), true)
      = if v = v0 then 1 else 0 := by
    intro v
    have h1 := h v
    unfold dF at h1
    rw [It_0, It_1, It_2, It_3] at h1
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_18
    have := conv _ _ _ _ _ h1
    simpa only [b, decide_eq_true_eq] using this
  have tot : (∑ v : Bt k, (b (v, false) + b ((v.1, v.2 - 1), false) + b (v, true) + b ((v.1 - 1, v.2), true))) = 1 := by
    rw [Finset.sum_congr rfl (fun v _ => hrow v), Finset.sum_ite_eq' Finset.univ v0]
    simp
  have s2 : (∑ v : Bt k, b ((v.1, v.2 - 1), false)) = ∑ v : Bt k, b (v, false) :=
    Fintype.sum_equiv ((Equiv.refl (ZMod (k + 1))).prodCongr (Equiv.subRight (1 : ZMod (k + 1))))
      (fun v : Bt k => b ((v.1, v.2 - 1), false)) (fun v : Bt k => b (v, false)) (fun v => rfl)
  have s4 : (∑ v : Bt k, b ((v.1 - 1, v.2), true)) = ∑ v : Bt k, b (v, true) :=
    Fintype.sum_equiv ((Equiv.subRight (1 : ZMod (k + 1))).prodCongr (Equiv.refl (ZMod (k + 1))))
      (fun v : Bt k => b ((v.1 - 1, v.2), true)) (fun v : Bt k => b (v, true)) (fun v => rfl)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, s2, s4] at tot
  have two : ∀ x y : ZMod 2, x + x + y + y ≠ 1 := by decide
  exact two _ _ tot

/-- a pair mask for a symmetric loop-free relation on a finite type, through a numbering of the type -/
lemma mk_mask {α : Type} (n : ℕ) (eqv : α ≃ Fin n) (Aα : α → α → Prop)
    (hs : ∀ p q, Aα p q ↔ Aα q p) (hl : ∀ p, ¬ Aα p p) :
    ∃ m, ∀ x y : Fin n, (adj m x.val y.val = true ↔ Aα (eqv.symm x) (eqv.symm y)) := by
  classical
  let Bm : ℕ → ℕ → Bool := fun u v =>
    if h : u < n ∧ v < n then decide (Aα (eqv.symm ⟨u, h.1⟩) (eqv.symm ⟨v, h.2⟩)) else false
  have Bs : ∀ u v, Bm u v = Bm v u := by
    intro u v
    by_cases h : u < n ∧ v < n
    · have h' : v < n ∧ u < n := ⟨h.2, h.1⟩
      simp only [Bm, dif_pos h, dif_pos h']
      exact decide_eq_decide.2 (hs _ _)
    · have h' : ¬ (v < n ∧ u < n) := fun k => h ⟨k.2, k.1⟩
      simp only [Bm, dif_neg h, dif_neg h']
  have Bl : ∀ u, Bm u u = false := by
    intro u
    by_cases h : u < n ∧ u < n
    · simp only [Bm, dif_pos h]
      exact decide_eq_false (hl _)
    · simp only [Bm, dif_neg h]
  obtain ⟨m, _, hadj⟩ := exists_mask n Bm Bs Bl
  refine ⟨m, fun x y => ?_⟩
  rw [hadj _ _ x.isLt y.isLt]
  have h : x.val < n ∧ y.val < n := ⟨x.isLt, y.isLt⟩
  simp only [Bm, dif_pos h, Fin.eta, decide_eq_true_eq]

private theorem wm__gh_jkivilin_c7a04c3b_18 : True := trivial

lemma tup_fe (n r : ℕ) (f : Fin r → Fin n) (h : (finFunctionFinEquiv f).val < n ^ r) :
    tup n r (finFunctionFinEquiv f).val h = f := by
  unfold tup
  simp only [Fin.eta, Equiv.symm_apply_apply]

lemma card_V (r : ℕ) : Fintype.card (V (Et r) (Bt r)) = 12 * (r + 1) ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  ring

/-- a pair mask with its size bound -/
lemma mk_mask' {α : Type} (n : ℕ) (eqv : α ≃ Fin n) (Aα : α → α → Prop)
    (hs : ∀ p q, Aα p q ↔ Aα q p) (hl : ∀ p, ¬ Aα p p) :
    ∃ m, m < 2 ^ (n * (n - 1) / 2) ∧
      ∀ x y : Fin n, (adj m x.val y.val = true ↔ Aα (eqv.symm x) (eqv.symm y)) := by
  classical
  let Bm : ℕ → ℕ → Bool := fun u v =>
    if h : u < n ∧ v < n then decide (Aα (eqv.symm ⟨u, h.1⟩) (eqv.symm ⟨v, h.2⟩)) else false
  have Bs : ∀ u v, Bm u v = Bm v u := by
    intro u v
    by_cases h : u < n ∧ v < n
    · have h' : v < n ∧ u < n := ⟨h.2, h.1⟩
      simp only [Bm, dif_pos h, dif_pos h']
      exact decide_eq_decide.2 (hs _ _)
    · have h' : ¬ (v < n ∧ u < n) := fun k => h ⟨k.2, k.1⟩
      simp only [Bm, dif_neg h, dif_neg h']
  have Bl : ∀ u, Bm u u = false := by
    intro u
    by_cases h : u < n ∧ u < n
    · simp only [Bm, dif_pos h]
      exact decide_eq_false (hl _)
    · simp only [Bm, dif_neg h]
  obtain ⟨m, hm, hadj⟩ := exists_mask n Bm Bs Bl
  refine ⟨m, hm, fun x y => ?_⟩
  rw [hadj _ _ x.isLt y.isLt]
  have h : x.val < n ∧ y.val < n := ⟨x.isLt, y.isLt⟩
  simp only [Bm, dif_pos h, Fin.eta, decide_eq_true_eq]

/-- the torus pair at width r, as a relation on functions, with the number of vertices 12 (r+1)^2 written out -/
lemma core (r : ℕ) (hr : 1 ≤ r) :
    ∃ (m m' : ℕ) (R : (Fin r → Fin (12 * (r + 1) ^ 2)) → (Fin r → Fin (12 * (r + 1) ^ 2)) → Prop),
      m < 2 ^ (12 * (r + 1) ^ 2 * (12 * (r + 1) ^ 2 - 1) / 2) ∧
      m' < 2 ^ (12 * (r + 1) ^ 2 * (12 * (r + 1) ^ 2 - 1) / 2) ∧
      (∀ f g, R f g → ∀ i j, adj m (f i) (f j) = adj m' (g i) (g j)) ∧
      (∀ f g, R f g → ∀ i j, (f i = f j ↔ g i = g j)) ∧
      (∀ f g, R f g → ∀ k z, ∃ z', R (Function.update f k z) (Function.update g k z')) ∧
      (∀ f g, R f g → ∀ k z', ∃ z, R (Function.update f k z) (Function.update g k z')) ∧
      (∃ f g, R f g) ∧
      threeCol (12 * (r + 1) ^ 2) m = true ∧ threeCol (12 * (r + 1) ^ 2) m' = false := by
  classical
  let I := It r
  let v0 : Bt r := (0, 0)
  obtain ⟨n, hn⟩ : ∃ n, n = 12 * (r + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hn]
  let eqv : V (Et r) (Bt r) ≃ Fin n := Fintype.equivFinOfCardEq ((card_V r).trans hn.symm)
  obtain ⟨m, hm, hA⟩ := mk_mask' n eqv (A I (fun _ => false)) (A_symm I _) (A_irrefl I _)
  obtain ⟨m', hm', hA'⟩ := mk_mask' n eqv (A I (fun v => decide (v = v0))) (A_symm I _) (A_irrefl I _)
  have col : threeCol n m = true := by
    rw [threeCol_iff]
    refine ⟨fun x => col0 (eqv.symm x), fun x y h => ?_⟩
    exact col0_proper I _ _ ((hA x y).1 h)
  have nocol : threeCol n m' = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [threeCol_iff] at h
    obtain ⟨χ, hχ⟩ := h
    have hχ' : ∀ p q, A I (fun v => decide (v = v0)) p q → χ (eqv p) ≠ χ (eqv q) := by
      intro p q h
      apply hχ
      rw [hA', eqv.symm_apply_apply, eqv.symm_apply_apply]
      exact h
    exact no_bits r v0 _ (gadget I _ (fun p => χ (eqv p)) hχ')
  let R : (Fin r → Fin n) → (Fin r → Fin n) → Prop := fun f g =>
    ∃ (w : Bt r) (F : Et r → Bool),
      (∀ v, dF I F v = (decide (v = v0) ^^ decide (v = w))) ∧
      (∀ i, g i = eqv (φ I F (eqv.symm (f i)))) ∧
      Inv r w (fun i => cop r (eqv.symm (f i)))
  have hE : ∀ f g, R f g → ∀ i j, adj m (f i) (f j) = adj m' (g i) (g j) := by
    rintro f g ⟨w, F, hF, hg, hb⟩ i j
    rw [Bool.eq_iff_iff, hA, hA', hg i, hg j, eqv.symm_apply_apply, eqv.symm_apply_apply]
    rw [← A_phi I (fun _ => false) F]
    apply A_charge I _ _ w
    · intro v hv
      simp [hF, hv]
    · rw [base_phi]
      intro hh
      exact Inv_ne r w _ hb i (base_cop r _ w hh)
  have hQ : ∀ f g, R f g → ∀ i j, (f i = f j ↔ g i = g j) := by
    rintro f g ⟨w, F, _, hg, _⟩ i j
    rw [hg i, hg j]
    constructor
    · intro h; rw [h]
    · intro h
      have h1 := congrArg (φ I F) (eqv.injective h)
      rw [phi_phi, phi_phi] at h1
      exact eqv.symm.injective h1
  have step : ∀ f g, R f g → ∀ (k : Fin r) (u : Bt r), ∃ F' : Et r → Bool,
      ∀ a b : Fin n, cop r (eqv.symm a) = u → b = eqv (φ I F' (eqv.symm a)) →
        R (Function.update f k a) (Function.update g k b) := by
    rintro f g ⟨w, F, hF, hg, hb⟩ k u
    obtain ⟨w', F', h1, h2, h3⟩ := move r v0 w F hF _ hb
      (Function.update (fun i => cop r (eqv.symm (f i))) k u)
    refine ⟨F', fun a b ha hbb => ⟨w', F', h1, ?_, ?_⟩⟩
    · intro i
      by_cases hi : i = k
      · subst hi; simp only [Function.update_self]; exact hbb
      · simp only [Function.update_of_ne hi]
        rw [h3 _ ⟨i, rfl⟩]; exact hg i
    · have e : (fun i => cop r (eqv.symm (Function.update f k a i)))
          = Function.update (fun i => cop r (eqv.symm (f i))) k u := by
        funext i
        by_cases hi : i = k
        · subst hi; simp only [Function.update_self]; exact ha
        · simp only [Function.update_of_ne hi]
      rw [e]; exact h2
  have hforth : ∀ f g, R f g → ∀ k z, ∃ z', R (Function.update f k z) (Function.update g k z') := by
    intro f g h k z
    obtain ⟨F', hs⟩ := step f g h k (cop r (eqv.symm z))
    exact ⟨_, hs z _ rfl rfl⟩
  have hback : ∀ f g, R f g → ∀ k z', ∃ z, R (Function.update f k z) (Function.update g k z') := by
    intro f g h k z'
    obtain ⟨F', hs⟩ := step f g h k (cop r (eqv.symm z'))
    refine ⟨eqv (φ I F' (eqv.symm z')), hs _ _ ?_ ?_⟩
    · rw [eqv.symm_apply_apply, cop_phi]
    · rw [eqv.symm_apply_apply, phi_phi, eqv.apply_symm_apply]
  refine ⟨m, m', R, hm, hm', hE, hQ, hforth, hback, ?_, col, nocol⟩
  obtain ⟨x, hx⟩ := free_val r (fun _ => (0 : ZMod (r + 1)))
  have hx0 : (0 : ZMod (r + 1)) ≠ x := hx ⟨0, hr⟩
  let p0 : V (Et r) (Bt r) := .inl (((x, 0), false), false)
  refine ⟨fun _ => eqv p0, fun _ => eqv p0, v0, fun _ => false, ?_, ?_, ?_⟩
  · intro v
    simp [dF]
  · intro i
    rw [eqv.symm_apply_apply, phi_zero]
  · refine Or.inl (fun a => ?_)
    show (cop r (eqv.symm (eqv p0))).1 ≠ (0 : ZMod (r + 1))
    rw [eqv.symm_apply_apply]
    exact fun hh => hx0 hh.symm

/-- from functions to tuple codes -/
lemma Z_form (n r m m' : ℕ) (R : (Fin r → Fin n) → (Fin r → Fin n) → Prop)
    (hE : ∀ f g, R f g → ∀ i j, adj m (f i) (f j) = adj m' (g i) (g j))
    (hQ : ∀ f g, R f g → ∀ i j, (f i = f j ↔ g i = g j))
    (hforth : ∀ f g, R f g → ∀ k z, ∃ z', R (Function.update f k z) (Function.update g k z'))
    (hback : ∀ f g, R f g → ∀ k z', ∃ z, R (Function.update f k z) (Function.update g k z'))
    (hne : ∃ f g, R f g) :
    ∃ Z : ℕ → ℕ → Prop,
      (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r) ∧
      (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        ((dig n s a = dig n s b ↔ dig n t a = dig n t b) ∧
         adj m (dig n s a) (dig n s b) = adj m' (dig n t a) (dig n t b))) ∧
      (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n ∧ Z (setDig n s a v) (setDig n t a w)) ∧
      (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧ Z (setDig n s a v) (setDig n t a w)) ∧
      (∃ s t : ℕ, Z s t) := by
  let Z : ℕ → ℕ → Prop := fun s t => ∃ (hs : s < n ^ r) (ht : t < n ^ r), R (tup n r s hs) (tup n r t ht)
  have Zof : ∀ f g, R f g → Z (finFunctionFinEquiv f).val (finFunctionFinEquiv g).val := by
    intro f g h
    refine ⟨(finFunctionFinEquiv f).isLt, (finFunctionFinEquiv g).isLt, ?_⟩
    rw [tup_fe, tup_fe]; exact h
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s t ⟨hs, ht, _⟩
    exact ⟨hs, ht⟩
  · rintro s t ⟨hs, ht, h⟩ a b ha har hb hbr
    have ha' : a - 1 < r := by omega
    have hb' : b - 1 < r := by omega
    rw [dig_tup n r s hs a ha', dig_tup n r s hs b hb', dig_tup n r t ht a ha', dig_tup n r t ht b hb']
    refine ⟨?_, hE _ _ h _ _⟩
    rw [Fin.val_inj, Fin.val_inj]
    exact hQ _ _ h _ _
  · rintro s t ⟨hs, ht, h⟩ a v ha har hv
    have ha' : a - 1 < r := by omega
    obtain ⟨z', hz'⟩ := hforth _ _ h ⟨a - 1, ha'⟩ ⟨v, hv⟩
    refine ⟨z'.val, z'.isLt, ?_⟩
    have e1 := setDig_tup n r s hs a ha' ⟨v, hv⟩
    have e2 := setDig_tup n r t ht a ha' z'
    simp only at e1
    rw [e1, e2]
    exact Zof _ _ hz'
  · rintro s t ⟨hs, ht, h⟩ a w ha har hw
    have ha' : a - 1 < r := by omega
    obtain ⟨z, hz⟩ := hback _ _ h ⟨a - 1, ha'⟩ ⟨w, hw⟩
    refine ⟨z.val, z.isLt, ?_⟩
    have e1 := setDig_tup n r s hs a ha' z
    have e2 := setDig_tup n r t ht a ha' ⟨w, hw⟩
    simp only at e2
    rw [e1, e2]
    exact Zof _ _ hz
  · obtain ⟨f, g, h⟩ := hne
    exact ⟨_, _, Zof f g h⟩

/-- a relation with forth moves that is nonempty is total on the left -/
lemma tot (n r : ℕ) (R : (Fin r → Fin n) → (Fin r → Fin n) → Prop)
    (hforth : ∀ f g, R f g → ∀ k z, ∃ z', R (Function.update f k z) (Function.update g k z'))
    (f0 g0 : Fin r → Fin n) (h0 : R f0 g0) (f : Fin r → Fin n) : ∃ g, R f g := by
  classical
  have upd : ∀ (S : Finset (Fin r)) (k : Fin r),
      (fun i => if i ∈ insert k S then f i else f0 i)
        = Function.update (fun i => if i ∈ S then f i else f0 i) k (f k) := by
    intro S k
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi, hi]
  have : ∀ S : Finset (Fin r), ∃ g, R (fun i => if i ∈ S then f i else f0 i) g := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨g0, by simpa using h0⟩
    | insert k S _ ih =>
      obtain ⟨g, hg⟩ := ih
-- github.com/jkivilin/pequalnp-related-findings · template-rules/lean/needs_not_and_order.lean · wm__gh_jkivilin_c7a04c3b_19
      obtain ⟨z', hz⟩ := hforth _ _ hg k (f k)
      rw [← upd] at hz
      exact ⟨_, hz⟩
  simpa using this Finset.univ

private theorem wm__gh_jkivilin_c7a04c3b_19 : True := trivial

theorem pair (r : ℕ) (hr : 1 ≤ r) : ∃ n m m' : ℕ, 1 ≤ n ∧ threeCol n m = true ∧ threeCol n m' = false ∧
    ∀ rules : List Rule, WellFormed r false rules = true → answer n r m rules = answer n r m' rules := by
  obtain ⟨m, m', R, hm, hm', hE, hQ, hforth, hback, ⟨f0, g0, h0⟩, col, nocol⟩ := core r hr
  refine ⟨12 * (r + 1) ^ 2, m, m', Nat.mul_pos (by norm_num) (Nat.pow_pos (Nat.succ_pos r)), col, nocol, fun rules hwf => ?_⟩
  have hgood : ∀ rl ∈ rules, good r rl := by
    unfold WellFormed at hwf
    rw [Bool.and_eq_true] at hwf
    exact wf_good r _ _ rules hwf.2
  exact answer_eq _ r m m' R hE hQ hforth hback (tot _ r R hforth f0 g0 h0)
    (tot _ r (fun g f => R f g) (fun g f h => hback f g h) g0 f0 h0) rules hgood

theorem wf_unordered (r d : ℕ) (rules : List Rule) : ∀ j : ℕ, (∀ a b : ℕ, Rule.lt a b ∉ rules) →
    wfAux r d true j rules = true → wfAux r d false j rules = true := by
  induction rules with
  | nil => intro j _ _; rfl
  | cons rl rest ih =>
    intro j hno h
    unfold wfAux at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih _ (fun a b hab => hno a b (List.mem_cons_of_mem _ hab)) h.2⟩
    cases rl with
    | lt a b => exact absurd List.mem_cons_self (hno a b)
    | _ => exact h.1

end PEqualNP.NeedsOrder

theorem needs_not_and_order : ∀ (r : ℕ) (T : List PEqualNP.UniformTemplate.Rule), 1 ≤ r → PEqualNP.UniformTemplate.WellFormed r true T = true → ((∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, PEqualNP.UniformTemplate.answer n r m T = PEqualNP.UniformTemplate.threeCol n m) ∨ (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, PEqualNP.UniformTemplate.answer n r m T = !PEqualNP.UniformTemplate.threeCol n m)) → (∃ i : ℕ, PEqualNP.UniformTemplate.Rule.not i ∈ T) ∧ ∃ a b : ℕ, PEqualNP.UniformTemplate.Rule.lt a b ∈ T := by
  intro r T hr hw h
  constructor
  · rcases h with h | h
    · obtain ⟨rl, hm, i, rfl⟩ := MustNegate.template_must_negate' r T (fun n hn m => h n hn m)
      exact ⟨i, hm⟩
    · obtain ⟨rl, hm, i, rfl⟩ := MustNegate.template_must_negate r T hw (fun n hn m => h n hn m)
      exact ⟨i, hm⟩
  · by_contra hno
    have hno' : ∀ a b : ℕ, PEqualNP.UniformTemplate.Rule.lt a b ∉ T := fun a b hab => hno ⟨a, b, hab⟩
    obtain ⟨n, m, m', hn, h1, h2, hs⟩ := PEqualNP.NeedsOrder.pair r hr
    have hwf : PEqualNP.UniformTemplate.WellFormed r false T = true := by
      unfold PEqualNP.UniformTemplate.WellFormed at hw ⊢
      rw [Bool.and_eq_true] at hw ⊢
      exact ⟨hw.1, PEqualNP.NeedsOrder.wf_unordered r _ T 0 hno' hw.2⟩
    have e := hs T hwf
    rcases h with h | h
    · rw [h n hn m, h n hn m', h1, h2] at e
      cases e
    · rw [h n hn m, h n hn m', h1, h2] at e
      cases e

namespace LegalMask

open PEqualNP.UniformTemplate

theorem half_succ (h : ℕ) : (h + 1) * h / 2 = h * (h - 1) / 2 + h := by
  cases h with
  | zero => rfl
  | succ h =>
    have : (h + 1 + 1) * (h + 1) = (h + 1) * h + (h + 1) * 2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
    simp

theorem half_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem pairIdx_lt {n u v : ℕ} (hu : u < n) (hv : v < n) (h : u ≠ v) : pairIdx u v < n * (n - 1) / 2 := by
  show max u v * (max u v - 1) / 2 + min u v < _
  have h1 : min u v < max u v := by omega
  have h2 : max u v + 1 ≤ n := by omega
  have h3 := half_mono h2
  rw [Nat.add_sub_cancel, half_succ] at h3
  omega

theorem adj_mod {n m u v : ℕ} (hu : u < n) (hv : v < n) : adj (m % 2 ^ (n * (n - 1) / 2)) u v = adj m u v := by
  unfold adj
  by_cases h : u = v
  · subst h; simp
  · rw [Nat.testBit_mod_two_pow, decide_eq_true (pairIdx_lt hu hv h), Bool.true_and]

theorem dig_lt {n : ℕ} (hn : 1 ≤ n) (t a : ℕ) : dig n t a < n := Nat.mod_lt _ hn

theorem evalRule_mod {n : ℕ} (hn : 1 ≤ n) (r m : ℕ) (prv cur : List ℕ) (rl : Rule) :
    evalRule n r (m % 2 ^ (n * (n - 1) / 2)) prv cur rl = evalRule n r m prv cur rl := by
  cases rl with
  | E a b =>
    have e : (fun t => adj (m % 2 ^ (n * (n - 1) / 2)) (dig n t a) (dig n t b)) = fun t => adj m (dig n t a) (dig n t b) := by
      funext t
      exact adj_mod (dig_lt hn t a) (dig_lt hn t b)
    show maskOf (n ^ r) _ = maskOf (n ^ r) _
    rw [e]
  | _ => rfl

theorem round_mod {n : ℕ} (hn : 1 ≤ n) (r m : ℕ) (rules : List Rule) (prv : List ℕ) :
    PEqualNP.UniformTemplate.round n r (m % 2 ^ (n * (n - 1) / 2)) rules prv = PEqualNP.UniformTemplate.round n r m rules prv := by
  have e : (fun (cur : List ℕ) rl => cur ++ [evalRule n r (m % 2 ^ (n * (n - 1) / 2)) prv cur rl]) = fun cur rl => cur ++ [evalRule n r m prv cur rl] := by
    funext cur rl
    rw [evalRule_mod hn]
  show rules.foldl _ [] = rules.foldl _ []
  rw [e]

theorem iter_mod {n : ℕ} (hn : 1 ≤ n) (r m : ℕ) (rules : List Rule) (k : ℕ) : ∀ s,
    iter n r (m % 2 ^ (n * (n - 1) / 2)) rules k s = iter n r m rules k s := by
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; unfold iter; rw [round_mod hn, ih]

theorem answer_mod {n : ℕ} (hn : 1 ≤ n) (r m : ℕ) (rules : List Rule) :
    answer n r (m % 2 ^ (n * (n - 1) / 2)) rules = answer n r m rules := by
  unfold answer
  rw [iter_mod hn]

theorem threeCol_mod {n : ℕ} (m : ℕ) :
    threeCol n (m % 2 ^ (n * (n - 1) / 2)) = threeCol n m := by
  rw [Bool.eq_iff_iff, MustNegate.threeCol_iff, MustNegate.threeCol_iff]
  constructor
  · rintro ⟨χ, h⟩
    exact ⟨χ, fun u v huv => h u v (by rw [adj_mod u.isLt v.isLt]; exact huv)⟩
  · rintro ⟨χ, h⟩
    exact ⟨χ, fun u v huv => h u v (by rw [adj_mod u.isLt v.isLt] at huv; exact huv)⟩

theorem legal (n m : ℕ) : m % 2 ^ (n * (n - 1) / 2) < 2 ^ (n * (n - 1) / 2) := Nat.mod_lt _ (by positivity)

end LegalMask

/-- The same when the list is only known to be right on the masks `m < 2 ^ (n * (n - 1) / 2)`. -/
theorem needs_not_and_order_legal : ∀ (r : ℕ) (T : List PEqualNP.UniformTemplate.Rule), 1 ≤ r → PEqualNP.UniformTemplate.WellFormed r true T = true → ((∀ n m : ℕ, 1 ≤ n → m < 2 ^ (n * (n - 1) / 2) → PEqualNP.UniformTemplate.answer n r m T = PEqualNP.UniformTemplate.threeCol n m) ∨ (∀ n m : ℕ, 1 ≤ n → m < 2 ^ (n * (n - 1) / 2) → PEqualNP.UniformTemplate.answer n r m T = !PEqualNP.UniformTemplate.threeCol n m)) → (∃ i : ℕ, PEqualNP.UniformTemplate.Rule.not i ∈ T) ∧ ∃ a b : ℕ, PEqualNP.UniformTemplate.Rule.lt a b ∈ T := by
  intro r T hr hw h
  refine needs_not_and_order r T hr hw (h.imp ?_ ?_)
  · intro h n hn m
    have e := h n _ hn (LegalMask.legal n m)
    rw [LegalMask.answer_mod hn, LegalMask.threeCol_mod] at e
    exact e
  · intro h n hn m
    have e := h n _ hn (LegalMask.legal n m)
    rw [LegalMask.answer_mod hn, LegalMask.threeCol_mod] at e
    exact e

/-- The NOT half for the complement alone. -/
theorem needs_not_legal : ∀ (r : ℕ) (T : List PEqualNP.UniformTemplate.Rule), 1 ≤ r → PEqualNP.UniformTemplate.WellFormed r true T = true → (∀ n m : ℕ, 1 ≤ n → m < 2 ^ (n * (n - 1) / 2) → PEqualNP.UniformTemplate.answer n r m T = !PEqualNP.UniformTemplate.threeCol n m) → ∃ i : ℕ, PEqualNP.UniformTemplate.Rule.not i ∈ T := by
  intro r T _ hw h
  obtain ⟨rl, hm, i, rfl⟩ := MustNegate.template_must_negate r T hw (fun n hn m => by
    have e := h n _ hn (LegalMask.legal n m)
    rw [LegalMask.answer_mod hn, LegalMask.threeCol_mod] at e
    exact e)
  exact ⟨i, hm⟩

#print axioms needs_not_and_order
#print axioms needs_not_and_order_legal
#print axioms needs_not_legal

-- End of template-rules/lean/needs_not_and_order.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_c7a04c3b
