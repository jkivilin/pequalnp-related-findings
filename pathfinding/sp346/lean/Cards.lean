import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import PEqualNP.Defs.BinaryCircuit

/-
  pathfinding/sp346/lean/Cards.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_75f70874.
-/

/-!
# Statements of the proposed cards C3, C4, C6, and one proved instance of C3

C1 and C2 are proved in `SP346.lean`. Proved here: `mod3_fanin3_n5` (count = r mod 3 on five inputs
with five gates of fan-in 3; every binary circuit for it needs at least 2n - 3 = 7 gates, hub row
d121a3174e7f), `g1st_le_11`, `g1st_one_stable` and `maj3_le_4`.
-/

namespace SP346Cards

open PEqualNP.MetaComplexity

/-! ## C3: circuits whose gates are arbitrary tables of fan-in at most `l` -/

structure LGate where
  inputs : List ℕ
  fn : List Bool → Bool

structure LCircuit where
  gates : List LGate
  output : ℕ

def LCircuit.eval (C : LCircuit) (x : List Bool) : Bool :=
  (C.gates.foldl (fun w g => w ++ [g.fn (g.inputs.map fun i => w.getD i false)]) x).getD
    C.output false

def HasLocalSize (l n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : LCircuit, (∀ g ∈ C.gates, g.inputs.length ≤ l) ∧ C.gates.length ≤ s ∧
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x

def C3_mod3 : Prop :=
  ∀ n r : ℕ, 4 ≤ n → r < 3 →
    HasLocalSize 3 n (fun x => decide ((List.ofFn x).count true % 3 = r)) (2 * n - 5)

def C3_parity : Prop :=
  ∀ n : ℕ, 2 ≤ n → HasLocalSize 3 n (fun x => decide ((List.ofFn x).count true % 2 = 1)) (n / 2)

/-- The count mod 3 carried by a 2-bit state (bits 0 and 1 of the list) plus the remaining bits. -/
def stateCount (l : List Bool) : ℕ :=
  (l.getD 0 false).toNat + 2 * (l.getD 1 false).toNat + ((l.drop 2).count true)

/-- Five gates of fan-in 3 for count = r mod 3 on five inputs: two gates hold the count of
x0 x1 x2 mod 3, two more add x3, the last adds x4 and compares with r. -/
def mod3Chain5 (r : ℕ) : LCircuit :=
  { gates := [
      { inputs := [0, 1, 2], fn := fun l => decide ((l.count true % 3) % 2 = 1) },
      { inputs := [0, 1, 2], fn := fun l => decide ((l.count true % 3) / 2 = 1) },
      { inputs := [5, 6, 3], fn := fun l => decide ((stateCount l % 3) % 2 = 1) },
      { inputs := [5, 6, 3], fn := fun l => decide ((stateCount l % 3) / 2 = 1) },
      { inputs := [7, 8, 4], fn := fun l => decide (stateCount l % 3 = r) }],
    output := 9 }

theorem mod3_fanin3_n5 (r : ℕ) (hr : r < 3) :
    HasLocalSize 3 5 (fun x => decide ((List.ofFn x).count true % 3 = r)) 5 := by
  refine ⟨mod3Chain5 r, ?_, le_refl _, ?_⟩
  · intro g hg
    simp only [mod3Chain5, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    all_goals decide

/-! ## C4: the MAJ3 gadget with constant 4 -/

def C4_gadget : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (p : Fin (n * 3)) (ρ : (Fin (n * 3) → Bool) → Bool) (s : ℕ),
    let h : (Fin (n * 3) → Bool) → Bool := fun x => f fun i =>
      let a := x (finProdFinEquiv (i, 0))
      let b := x (finProdFinEquiv (i, 1))
      let c := x (finProdFinEquiv (i, 2))
      (a && b) || (a && c) || (b && c)
    HasBinarySize (n * 3) (fun x => h (Function.update x p (ρ x))) s →
      HasBinarySize (n * 3) h (s + 4)

def C4_maj3_not3 : Prop :=
  ¬ HasBinarySize 3 (fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) 3

/-! ## C5: GHKK's g1st (Lemma 4) and the 4-gate MAJ3 -/

/-- g1st from GHKK's appendix; row t has x_i = bit i of t. -/
def g1stTable : List Bool :=
  [false, false, false, false, false, false, true, true, false, true, false, true, true, true, true, false,
   false, true, true, true, false, true, true, false, false, true, true, false, true, false, false, false]

def g1st (x : Fin 5 → Bool) : Bool :=
  g1stTable.getD ((List.ofFn x).foldr (fun b acc => b.toNat + 2 * acc) 0) false

/-- GHKK's 11-gate circuit for g1st (their appendix script), wires 5..15. -/
def g1stCircuit : BinaryCircuit :=
  { gates := [
      ⟨xor, 1, 2⟩, ⟨xor, 2, 3⟩, ⟨xor, 0, 2⟩, ⟨xor, 1, 4⟩, ⟨or, 6, 8⟩, ⟨or, 3, 4⟩,
      ⟨and, 3, 8⟩, ⟨fun a b => a && !b, 5, 11⟩, ⟨fun a b => !a && b, 7, 10⟩,
      ⟨fun a b => a && !b, 9, 13⟩, ⟨xor, 12, 14⟩],
    output := 15 }

theorem g1st_le_11 : HasBinarySize 5 g1st 11 :=
  ⟨g1stCircuit, le_refl _, by decide⟩

/-- The 1-stability GHKK use (their appendix): for all distinct i, j some setting of the other
three inputs turns g1st into x_i. -/
theorem g1st_one_stable : ∀ i j : Fin 5, i ≠ j → ∃ z : Fin 5 → Bool, ∀ x : Fin 5 → Bool,
    (∀ k, k ≠ i → k ≠ j → x k = z k) → g1st x = x i := by
  decide

theorem maj3_le_4 :
    HasBinarySize 3 (fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) 4 :=
  ⟨{ gates := [⟨xor, 0, 1⟩, ⟨xor, 1, 2⟩, ⟨and, 3, 4⟩, ⟨xor, 5, 1⟩], output := 6 }, le_refl _,
    by decide⟩

/-! ## C6: exact trivalent bit networks over `ZMod 2` -/

structure BitNet where
  /-- Vertex tables, arity at most 3. -/
  verts : List (Σ k : Fin 4, (Fin k → Bool) → ZMod 2)
  /-- Internal wires, each pairing two (vertex, slot) positions. -/
  wires : List ((ℕ × ℕ) × (ℕ × ℕ))
  /-- Exterior (vertex, slot) positions, in input order. -/
  ext : List (ℕ × ℕ)

def BitNet.WellFormed (T : BitNet) : Prop :=
  let slots := (T.wires.flatMap fun w => [w.1, w.2]) ++ T.ext
  slots.Nodup ∧ ∀ v j : ℕ, (v, j) ∈ slots ↔ ∃ h : v < T.verts.length, j < (T.verts.get ⟨v, h⟩).1.val

def BitNet.volume (T : BitNet) : ℕ := T.verts.length + T.wires.length + T.ext.length

/-- The bit on a slot: its internal wire's value, else its exterior input, else `false`. -/
def BitNet.slotVal (T : BitNet) {N : ℕ} (a : Fin T.wires.length → Bool) (x : Fin N → Bool)
    (slot : ℕ × ℕ) : Bool :=
  match T.wires.findIdx? (fun w => w.1 = slot ∨ w.2 = slot) with
  | some i => if h : i < T.wires.length then a ⟨i, h⟩ else false
  | none =>
    match T.ext.findIdx? (· = slot) with
    | some i => if h : i < N then x ⟨i, h⟩ else false
    | none => false

def BitNet.contract (T : BitNet) {N : ℕ} (x : Fin N → Bool) : ZMod 2 :=
  ∑ a : Fin T.wires.length → Bool, ∏ v : Fin T.verts.length,
    (T.verts.get v).2 (fun j => T.slotVal a x (v.val, j.val))

def C6_circuit_to_network : Prop :=
  ∀ (N s : ℕ) (f : (Fin N → Bool) → Bool), HasBinarySize N f s →
    ∃ T : BitNet, T.WellFormed ∧ T.ext.length = N ∧ T.volume ≤ 16 * (s + N + 1) ∧
      ∀ x : Fin N → Bool, T.contract x = if f x then 1 else 0

end SP346Cards

-- End of pathfinding/sp346/lean/Cards.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_75f70874
