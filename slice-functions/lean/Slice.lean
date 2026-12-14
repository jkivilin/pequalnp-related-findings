import Mathlib

/-
  slice-functions/lean/Slice.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_c3e1319c.
-/

/-!
The circuit definitions that follow are those of the pequalnp.com project
(github.com/open-goat/pequalnp-proofs, Apache 2.0).
-/

namespace PEqualNP.CircuitLowerBounds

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

end PEqualNP.CircuitLowerBounds

namespace PEqualNP.MetaComplexity

/-- The circuit uses only AND, OR and NOT gates, each reading at most two wires. This is the
condition `PEqualNP.CircuitLowerBounds.SIZE` puts on its circuits. An AND gate reading no wire
is the constant `true` and an OR gate reading no wire is the constant `false`. -/
def FanInTwo (C : PEqualNP.CircuitLowerBounds.Circuit) : Prop :=
  ∀ g ∈ C.gates,
    g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    g.inputs.length ≤ 2

/-- The Boolean function `f` on `n` inputs has a circuit with at most `s` gates: some circuit
of AND, OR and NOT gates of fan-in at most two, with at most `s` gates, outputs `f x` on every
input `x`. Inputs are not counted. As in `PEqualNP.CircuitLowerBounds`, an output wire that
does not exist reads `false`, so the constant `false` has size zero. -/
def HasCircuitSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    FanInTwo C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x

end PEqualNP.MetaComplexity

/-!
# Slice functions: NOT gates do not matter (Berkowitz)

A circuit with NOT gates on `n` inputs becomes, for every `k`, a circuit of AND and OR gates of at most
twice the size plus `14 n ^ 3` gates that agrees with it on the inputs of weight `k`, is false below and
true above. Every wire gets a positive and a negative copy; on weight `k` the negation of an input is the
threshold `at least k of the other inputs`.

The first part is a kit for building circuits without wire numbers.
-/

namespace SliceFn

open PEqualNP.CircuitLowerBounds

/-- Only AND and OR gates, of fan-in at most two, as in Defs/MetaComplexityLgpMono.lean. -/
def Monotone2 (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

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
-- github.com/jkivilin/pequalnp-related-findings · slice-functions/lean/Slice.lean · wm__gh_jkivilin_c3e1319c_1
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

private theorem wm__gh_jkivilin_c3e1319c_1 : True := trivial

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

theorem Avail.monotone2 (h : Avail {GateOp.and, GateOp.or} n s S) {f : Fn n} (hf : f ∈ S) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨C, h1, h2, _, _, h5⟩ := h.circuit hf
  exact ⟨C, h2, h1, h5⟩

theorem Avail.hasCircuitSize (h : Avail {GateOp.and, GateOp.or, GateOp.not} n s S) {f : Fn n} (hf : f ∈ S) :
    PEqualNP.MetaComplexity.HasCircuitSize n f s := by
  obtain ⟨C, h1, h2, _, _, h5⟩ := h.circuit hf
  exact ⟨C, h2, h1, h5⟩




open PEqualNP.CircuitLowerBounds

section slice

variable {n : ℕ}

/-- The monotone basis. -/
abbrev Bm : Set GateOp := {GateOp.and, GateOp.or}

/-- The inputs other than `i`, as functions. -/
def oth (i : Fin n) : List (Fn n) := ((List.finRange n).filter (fun t => t ≠ i)).map fun t => fun x => x t

theorem count_oth (i : Fin n) (x : Fin n → Bool) :
    count (oth i) x + (if x i = true then 1 else 0) = count (ins n) x := by
  unfold count oth ins
  rw [List.countP_map, List.countP_map]
  rw [List.countP_eq_countP_filter_add (List.finRange n) _ (fun t => decide (t ≠ i))]
  congr 1
  have h1 : (List.finRange n).filter (fun a => !decide (a ≠ i)) = [i] := by
    have h2 : (List.finRange n).filter (fun a => !decide (a ≠ i)) = (List.finRange n).filter (fun a => a == i) := by
      apply List.filter_congr
      intro a _
      by_cases h : a = i <;> simp [h]
    rw [h2, List.filter_beq, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i)]
    rfl
  rw [h1]
  simp [List.countP_cons]

/-- The function has a positive and a negative copy in `S`, correct on the inputs of weight `k`. -/
def Dual (k : ℕ) (S : Set (Fn n)) (f : Fn n) : Prop :=
  ∃ P ∈ S, ∃ Q ∈ S, ∀ x, count (ins n) x = k → P x = f x ∧ Q x = !f x

theorem Dual.mono {k : ℕ} {S S' : Set (Fn n)} {f : Fn n} (h : Dual k S f) (hS : S ⊆ S') : Dual k S' f := by
  obtain ⟨P, hP, Q, hQ, hx⟩ := h
  exact ⟨P, hS hP, Q, hS hQ, hx⟩

/-- One gate of the circuit: at most two monotone gates. -/
theorem dual_step {k s : ℕ} {S : Set (Fn n)} (h : Avail Bm n s S) (hT : (fun _ => true) ∈ S)
    (hF : (fun _ => false) ∈ S) (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (l : List (Fn n)) (hl : l.length ≤ 2) (hd : ∀ f ∈ l, Dual k S f) :
    ∃ S' : Set (Fn n), S ⊆ S' ∧ Avail Bm n (s + 2) S' ∧ Dual k S' (fun x => op.eval (l.map fun f => f x)) := by
  have triv_true : Dual k S (fun _ : Fin n → Bool => true) := ⟨_, hT, _, hF, fun x _ => ⟨rfl, rfl⟩⟩
  have keep : ∀ f : Fn n, Dual k S f → ∃ S' : Set (Fn n), S ⊆ S' ∧ Avail Bm n (s + 2) S' ∧ Dual k S' f :=
    fun f hf => ⟨S, subset_rfl, h.weaken (by omega) subset_rfl, hf⟩
  rcases hop with rfl | rfl | rfl
  · -- AND
    match l, hl, hd with
    | [], _, _ =>
      have e : (fun x : Fin n → Bool => GateOp.and.eval (([] : List (Fn n)).map fun f => f x)) = fun _ => true := by
        funext x; simp [GateOp.eval]
      rw [e]; exact keep _ triv_true
    | [a], _, hd =>
      have e : (fun x : Fin n → Bool => GateOp.and.eval ([a].map fun f => f x)) = a := by
        funext x; simp [GateOp.eval]
      rw [e]; exact keep _ (hd a (by simp))
    | [a, b], _, hd =>
      obtain ⟨Pa, hPa, Qa, hQa, ha⟩ := hd a (by simp)
      obtain ⟨Pb, hPb, Qb, hQb, hb⟩ := hd b (by simp)
      have h1 := h.and (by simp) hPa hPb
      have h2 := h1.or (by simp) (Set.mem_insert_of_mem _ hQa) (Set.mem_insert_of_mem _ hQb)
      refine ⟨_, fun y hy => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy), h2,
        _, Set.mem_insert_of_mem _ (Set.mem_insert _ _), _, Set.mem_insert _ _, fun x hx => ?_⟩
      obtain ⟨a1, a2⟩ := ha x hx
      obtain ⟨b1, b2⟩ := hb x hx
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
      rw [a1, a2, b1, b2]
      cases a x <;> cases b x <;> simp
    | _ :: _ :: _ :: _, hl, _ => simp at hl
  · -- OR
    match l, hl, hd with
    | [], _, _ =>
      have e : (fun x : Fin n → Bool => GateOp.or.eval (([] : List (Fn n)).map fun f => f x)) = fun _ => false := by
        funext x; simp [GateOp.eval]
      rw [e]; exact keep _ ⟨_, hF, _, hT, fun x _ => ⟨rfl, rfl⟩⟩
    | [a], _, hd =>
      have e : (fun x : Fin n → Bool => GateOp.or.eval ([a].map fun f => f x)) = a := by
        funext x; simp [GateOp.eval]
      rw [e]; exact keep _ (hd a (by simp))
    | [a, b], _, hd =>
      obtain ⟨Pa, hPa, Qa, hQa, ha⟩ := hd a (by simp)
      obtain ⟨Pb, hPb, Qb, hQb, hb⟩ := hd b (by simp)
      have h1 := h.or (by simp) hPa hPb
      have h2 := h1.and (by simp) (Set.mem_insert_of_mem _ hQa) (Set.mem_insert_of_mem _ hQb)
      refine ⟨_, fun y hy => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy), h2,
        _, Set.mem_insert_of_mem _ (Set.mem_insert _ _), _, Set.mem_insert _ _, fun x hx => ?_⟩
      obtain ⟨a1, a2⟩ := ha x hx
      obtain ⟨b1, b2⟩ := hb x hx
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
      rw [a1, a2, b1, b2]
      cases a x <;> cases b x <;> simp
    | _ :: _ :: _ :: _, hl, _ => simp at hl
  · -- NOT
    match l, hl, hd with
    | [], _, _ =>
      have e : (fun x : Fin n → Bool => GateOp.not.eval (([] : List (Fn n)).map fun f => f x)) = fun _ => true := by
        funext x; simp [GateOp.eval]
      rw [e]; exact keep _ triv_true
    | a :: t, _, hd =>
      obtain ⟨Pa, hPa, Qa, hQa, ha⟩ := hd a (by simp)
      have e : (fun x : Fin n → Bool => GateOp.not.eval ((a :: t).map fun f => f x)) = fun x => !a x := by
        funext x; simp [GateOp.eval]
      rw [e]
      refine keep _ ⟨Qa, hQa, Pa, hPa, fun x hx => ?_⟩
      obtain ⟨a1, a2⟩ := ha x hx
      rw [a1, a2]; simp

/-- The value of a wire as a function of the input. -/
def wf (gs : List Gate) (j : ℕ) : Fn n := fun x => (run gs (List.ofFn x)).getD j false

/-- All gates of the circuit: two monotone gates each. -/
theorem dual_all {k s : ℕ} {S : Set (Fn n)} (h : Avail Bm n s S) (hT : (fun _ => true) ∈ S)
    (hF : (fun _ => false) ∈ S) (h0 : ∀ j, Dual k S (wf ([] : List Gate) j)) (gs : List Gate) :
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    ∃ S' : Set (Fn n), S ⊆ S' ∧ Avail Bm n (s + 2 * gs.length) S' ∧ ∀ j, Dual k S' (wf gs j) := by
  induction gs using List.reverseRecOn with
  | nil => intro _; exact ⟨S, subset_rfl, by simpa using h, h0⟩
  | append_singleton gs g ih =>
    intro hg
    obtain ⟨S1, hS1, h1, hd1⟩ := ih (fun g' hg' => hg g' (by simp [hg']))
    obtain ⟨hop, hlen⟩ := hg g (by simp)
    obtain ⟨S2, hS2, h2, hd2⟩ := dual_step h1 (hS1 hT) (hS1 hF) g.op hop (g.inputs.map fun i => wf gs i)
      (by simpa using hlen) (by
        intro f hf
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hf
        exact hd1 i)
    refine ⟨S2, fun y hy => hS2 (hS1 hy), h2.weaken (by simp; omega) subset_rfl, fun j => ?_⟩
    rcases Nat.lt_trichotomy j (n + gs.length) with hj | hj | hj
    · have e : wf (n := n) (gs ++ [g]) j = wf gs j := by
        funext x
        unfold wf
        rw [run_snoc, List.getD_append _ _ _ _ (by rw [run_length]; simpa using hj)]
      rw [e]; exact (hd1 j).mono hS2
    · have e : wf (n := n) (gs ++ [g]) j =
          fun x => g.op.eval ((g.inputs.map fun i => wf (n := n) gs i).map fun f => f x) := by
        funext x
        unfold wf
        rw [run_snoc, List.getD_append_right _ _ _ _ (by rw [run_length]; simp [hj])]
        simp [run_length, hj, List.map_map, wf, Function.comp_def]
      rw [e]; exact hd2
    · have e : wf (n := n) (gs ++ [g]) j = fun _ => false := by
        funext x
        unfold wf
        rw [List.getD_eq_default]
        rw [run_length]; simp; omega
      rw [e]
      exact ⟨_, hS2 (hS1 hF), _, hS2 (hS1 hT), fun x _ => ⟨rfl, rfl⟩⟩

end slice



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section main

variable {n : ℕ}

/-- The number of true inputs. -/
def wt (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

theorem neg_thr (k : ℕ) (i : Fin n) (x : Fin n → Bool) (hx : count (ins n) x = k) :
    decide (k ≤ count (oth i) x) = !x i := by
  have := count_oth i x
  cases hxi : x i <;> simp [hxi] at this ⊢ <;> omega

/-- The inputs, the constants, and for every input the threshold that replaces its negation. -/
theorem base_avail (k : ℕ) : ∀ m ≤ n, ∃ S : Set (Fn n), Avail Bm n (2 + m * (2 + n * (2 * k))) S ∧
    (∀ i : Fin n, (fun x : Fin n → Bool => x i) ∈ S) ∧ (fun _ => true) ∈ S ∧ (fun _ => false) ∈ S ∧
    ∀ i : Fin n, i.val < m → (fun x => decide (k ≤ count (oth i) x)) ∈ S := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨_, (((Avail.inputs Bm n).true (by simp)).false (by simp)).weaken (by omega) subset_rfl, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert _ _
    · intro i hi
      exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro hm
    obtain ⟨S1, h1, hin, hT, hF, hN⟩ := ih (by omega)
    have h2 := h1.thr (by simp) (by simp) (oth ⟨m, by omega⟩) (by
      intro f hf
      unfold oth at hf
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hf
      exact hin t) k
    have hlen : (oth (⟨m, by omega⟩ : Fin n)).length ≤ n := by
      unfold oth
      rw [List.length_map]
      exact le_trans (List.length_filter_le _ _) (by simp)
    refine ⟨_, h2.weaken ?_ subset_rfl, fun i => Or.inl (hin i), Or.inl hT, Or.inl hF, ?_⟩
    · have := Nat.mul_le_mul_right (2 * k) hlen
      nlinarith
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact Or.inl (hN i h)
      · have : i = ⟨m, by omega⟩ := Fin.ext h
        rw [this]
        exact Or.inr ⟨k, le_rfl, rfl⟩

-- github.com/jkivilin/pequalnp-related-findings · slice-functions/lean/Slice.lean · wm__gh_jkivilin_c3e1319c_2
/-- **Slices.** A circuit with NOT gates becomes, for every `k`, a monotone circuit of at most twice the
size plus `14 n ^ 3` gates that agrees with it on weight `k`, is false below and true above. -/
theorem slice_mono (n k : ℕ) (C : Circuit) (hC : FanInTwo C) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ 2 * C.size + 14 * n ^ 3 ∧ ∀ x : Fin n → Bool,
      M.eval (List.ofFn x) = if wt x < k then false else if k < wt x then true else C.eval (List.ofFn x) := by
  have hwt : ∀ x : Fin n → Bool, wt x ≤ n := fun x => by
    unfold wt
    exact le_trans (Finset.card_le_univ _) (by simp)
  by_cases hkn : n < k
  · refine ⟨⟨[], n⟩, fun g hg => by simp at hg, by simp [Circuit.size], fun x => ?_⟩
    rw [if_pos (lt_of_le_of_lt (hwt x) hkn)]
    simp [Circuit.eval, Circuit.wires]
  by_cases hn0 : n = 0
  · subst hn0
    have hk0 : k = 0 := by omega
    subst hk0
    have hx : ∀ x : Fin 0 → Bool, wt x = 0 := fun x => by have := hwt x; omega
    by_cases hv : C.eval [] = true
    · have hsz : 1 ≤ C.size := by
        by_contra h
        have : C.gates = [] := List.length_eq_zero_iff.1 (by unfold Circuit.size at h; omega)
        simp [Circuit.eval, Circuit.wires, this] at hv
      refine ⟨⟨[⟨GateOp.and, []⟩], 0⟩, fun g hg => by simp at hg; subst hg; simp, ?_, fun x => ?_⟩
      · show 1 ≤ 2 * C.size + 14 * 0 ^ 3
        omega
      · have hxe : List.ofFn x = [] := by simp
        rw [hx x, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), hxe, hv]
        rfl
    · refine ⟨⟨[], 0⟩, fun g hg => by simp at hg, by simp [Circuit.size], fun x => ?_⟩
      have hxe : List.ofFn x = [] := by simp
      have hv' : C.eval [] = false := by simpa using hv
      rw [hx x, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), hxe, hv']
      rfl
  · have hn1 : 1 ≤ n := by omega
    have hk : k ≤ n := by omega
    obtain ⟨S0, h0, hin, hT, hF, hN⟩ := base_avail (n := n) k n le_rfl
    have h1 := h0.thr (by simp) (by simp) (ins n) (by
      intro f hf
      unfold ins at hf
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hf
      exact hin t) (k + 1)
    have hd0 : ∀ j, Dual k (S0 ∪ {f | ∃ j ≤ k + 1, f = fun x => decide (j ≤ count (ins n) x)})
        (wf ([] : List Gate) j) := by
      intro j
      by_cases hj : j < n
      · have e : wf (n := n) ([] : List Gate) j = fun x => x ⟨j, hj⟩ := by
          funext x
          simp [wf, run, List.getD_eq_getElem?_getD, hj]
        rw [e]
        exact ⟨_, Or.inl (hin _), _, Or.inl (hN ⟨j, hj⟩ hj), fun x hx => ⟨rfl, neg_thr k _ x hx⟩⟩
      · have e : wf (n := n) ([] : List Gate) j = fun _ => false := by
          funext x
          simp [wf, run, List.getD_eq_getElem?_getD, hj]
        rw [e]
        exact ⟨_, Or.inl hF, _, Or.inl hT, fun x _ => ⟨rfl, rfl⟩⟩
    obtain ⟨S2, hS2, h2, hd2⟩ := dual_all h1 (Or.inl hT) (Or.inl hF) hd0 C.gates hC
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hd2 C.output
    have hTk : (fun x : Fin n → Bool => decide (k ≤ count (ins n) x)) ∈ S2 :=
      hS2 (Or.inr ⟨k, by omega, rfl⟩)
    have hTk1 : (fun x : Fin n → Bool => decide (k + 1 ≤ count (ins n) x)) ∈ S2 :=
      hS2 (Or.inr ⟨k + 1, le_rfl, rfl⟩)
    have g1 := h2.or (by simp) hP hTk1
    have g2 := g1.and (by simp) (Set.mem_insert_of_mem _ hTk) (Set.mem_insert _ _)
    obtain ⟨M, hM1, hM2, hM3⟩ := g2.monotone2 (Set.mem_insert _ _)
    refine ⟨M, hM1, le_trans hM2 ?_, fun x => ?_⟩
    · have hl : (ins n).length = n := by simp [ins]
      rw [hl]
      show 2 + n * (2 + n * (2 * k)) + 2 + n * (2 * (k + 1)) + 2 * C.gates.length + 1 + 1 ≤
        2 * C.gates.length + 14 * n ^ 3
      have h3 : n * (n * k) ≤ n ^ 3 := by
        calc n * (n * k) ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
          _ = n ^ 3 := by ring
      have h4 : n * k ≤ n ^ 3 := by
        calc n * k ≤ n * (n * n) := Nat.mul_le_mul_left _ (le_trans hk (Nat.le_mul_of_pos_left _ hn1))
          _ = n ^ 3 := by ring
      have h5 : n ≤ n ^ 3 := by
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_pos hn1 hn1)
          _ = n ^ 3 := by ring
      nlinarith
    · rw [hM3]
      have hc : count (ins n) x = wt x := count_ins x
      rw [hc]
      by_cases h1' : wt x < k
      · rw [if_pos h1']
        simp [h1']
      · rw [if_neg h1']
        by_cases h2' : k < wt x
        · rw [if_pos h2']
          have : k ≤ wt x := by omega
          simp [this, h2']
        · rw [if_neg h2']
          have hw : wt x = k := by omega
          have := (hPQ x (by rw [hc, hw])).1
          rw [this, hw]
          simp
          rfl

/-- A `k`-slice function with a circuit of size `s` has a monotone circuit of size `2 s + 14 n ^ 3`. -/
theorem slice_circuit (n k s : ℕ) (f : (Fin n → Bool) → Bool) (hlo : ∀ x, wt x < k → f x = false)
    (hhi : ∀ x, k < wt x → f x = true) (h : HasCircuitSize n f s) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ 2 * s + 14 * n ^ 3 ∧ ∀ x : Fin n → Bool, M.eval (List.ofFn x) = f x := by
  obtain ⟨C, hC, hs, hf⟩ := h
  obtain ⟨M, h1, h2, h3⟩ := slice_mono n k C hC
  refine ⟨M, h1, by omega, fun x => ?_⟩
  rw [h3]
  by_cases h1' : wt x < k
  · rw [if_pos h1', hlo x h1']
  · rw [if_neg h1']
    by_cases h2' : k < wt x
    · rw [if_pos h2', hhi x h2']
    · rw [if_neg h2', hf]

/-- The bridge: a monotone lower bound for a slice function is a lower bound for circuits with NOT gates. -/
theorem slice_lower (n k s : ℕ) (f : (Fin n → Bool) → Bool) (hlo : ∀ x, wt x < k → f x = false)
    (hhi : ∀ x, k < wt x → f x = true)
    (hmono : ∀ M : Circuit, Monotone2 M → (∀ x : Fin n → Bool, M.eval (List.ofFn x) = f x) →
      2 * s + 14 * n ^ 3 < M.size) : ¬ HasCircuitSize n f s := by
  intro h
  obtain ⟨M, h1, h2, h3⟩ := slice_circuit n k s f hlo hhi h
  have := hmono M h1 h3
  omega

end main


end SliceFn

/-- `slice_mono` with the definitions written out. -/
theorem slice_mono_inline : ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo C → ∃ M : PEqualNP.CircuitLowerBounds.Circuit, (∀ g ∈ M.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ g.inputs.length ≤ 2) ∧ M.size ≤ 2 * C.size + 14 * n ^ 3 ∧ ∀ x : Fin n → Bool, M.eval (List.ofFn x) = if (Finset.univ.filter fun i => x i = true).card < k then false else if k < (Finset.univ.filter fun i => x i = true).card then true else C.eval (List.ofFn x) := by
  intro n k C hC
  exact SliceFn.slice_mono n k C hC

#print axioms slice_mono_inline
#print axioms SliceFn.slice_circuit
#print axioms SliceFn.slice_lower

-- End of slice-functions/lean/Slice.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_c3e1319c
