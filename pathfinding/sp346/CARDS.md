# D5: proposed hub cards (side project 346)

Not posted. Placement is a proposal for the coordinator.
- The hub read (D2, two search rounds) found no card on local circuits, sparsity vs dispersers, magnification,
  the GHKK gadgets or tensor networks.
- It found one on oracle gates: 5da8682d08d2 (algebrization of the elimination step). Its thread already holds
  the fan-in >= 3 failure, so C1 is not new and C3 only adds the bounded-fan-in floors.
- The merged Defs have none of these notions. The "new" claims below rest on that read of 2026-12-17.

Namespaces: `Circuit`, `GateOp` are in PEqualNP.CircuitLowerBounds; `BinaryCircuit`, `HasBinarySize` are in
PEqualNP.MetaComplexity (Defs/BinaryCircuit).
Every Lean statement below type-checks against the merged library: C1 and C2 as proved theorems in
lean/SP346.lean, C4 as a proved theorem in lean/Gadget.lean, and C3, C4 and C6 as `Prop` definitions in
lean/Cards.lean. Cards.lean also proves the
n = 5 case of C3 and the upper bounds used in C4 and C5.

## C1. GE-COUNT-NEEDS-FANIN-2 (NOT proposed as new) [Lean]
Covered already: the thread of 5da8682d08d2 (open question under 2e45c5225a30) holds the same fact, first stated by dubovikmaster on 8 Dec (one MOD3 oracle gate at n = 3). ranzevor
gives a 3-input parity oracle gate (no restriction saves a gate, Lean-checked locally), Kevinxiehk gives a
MOD-3 version of L014, and TheLarkInn's generalization was adopted. The statement below is kept only as a
ready proof on the record types (BinaryCircuit / house Circuit). It could serve a prove child of 5da8682d08d2
if the lead mints one.
Plain: the counted step "k readers of the fixed input give k gates fewer" uses that readers have fan-in 2. One
MOD 2 gate of fan-in 3 computes 3-bit even parity, and no restriction of one input (up to output negation)
has a circuit of 0 gates.
```lean
∃ C : PEqualNP.CircuitLowerBounds.Circuit, C.size = 1 ∧ (∀ g ∈ C.gates, g.inputs.length ≤ 3) ∧
  (∀ x : Fin 3 → Bool, C.eval (List.ofFn x) = decide ((List.ofFn x).count true % 2 = 0)) ∧
  ∀ b c : Bool, ¬ PEqualNP.MetaComplexity.HasBinarySize 2
    (fun y : Fin 2 → Bool => xor (decide ((List.ofFn (Fin.snoc y b)).count true % 2 = 0)) c) 0
```
Status: proved as `SP346.step_needs_fanin_two`, with `even3` unfolded to the `decide` form. Uses only Defs; no
sorry, no native_decide.

## C2. SPARSE-CONST-SUBCUBE (prove; proof ready) [Lean]
Where: under 670a7746addc next to the Mishra-Santhanam audit cluster 15b1ddde8fdd, with a cross-link from the
MCSP direction da3fc8edc664.
Plain: a function on N bits with fewer than 2^k true points is false on a whole subcube that fixes the first
k coordinates. So it is not an affine disperser for any dimension up to N - k, and the
affine-disperser bounds (3n - 4d, 4n - 10d) say nothing for sparse languages or MCSP.
```lean
∀ (N k : ℕ) (hk : k ≤ N) (f : (Fin N → Bool) → Bool),
  (Finset.univ.filter fun x : Fin N → Bool => f x = true).card < 2 ^ k →
  ∃ a : Fin k → Bool, ∀ x : Fin N → Bool, (∀ i : Fin k, x (Fin.castLE hk i) = a i) → f x = false
```
Status: proved as `SP346.sparse_const_subcube`, Mathlib only.

## C3. LOCAL-BINARY-CIRCUIT and MOD3 at fan-in 3 (define, then prove) [computed n <= 12; by hand in general]
Where: as a child of 5da8682d08d2, whose thread has the unbounded-fan-in version; or a define card under
670a7746addc. New relative to that thread: the fan-in is bounded (3, the CHOPRS "local" regime), and the
hub's own Schnorr floor is the one that fails. Modest value; optional.
Definition (gates with any table of fan-in <= l; every gate counts 1):
```lean
structure LGate where
  inputs : List ℕ
  fn : List Bool → Bool
structure LCircuit where
  gates : List LGate
  output : ℕ
def LCircuit.eval (C : LCircuit) (x : List Bool) : Bool :=
  (C.gates.foldl (fun w g => w ++ [g.fn (g.inputs.map fun i => w.getD i false)]) x).getD C.output false
def HasLocalSize (l n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : LCircuit, (∀ g ∈ C.gates, g.inputs.length ≤ l) ∧ C.gates.length ≤ s ∧
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x
```
Statement (the Schnorr floor 2n - 3 of d121a3174e7f fails at fan-in 3):
```lean
∀ n r : ℕ, 4 ≤ n → r < 3 →
  HasLocalSize 3 n (fun x => decide ((List.ofFn x).count true % 3 = r)) (2 * n - 5)
```
Optional companion: `∀ n, 2 ≤ n → HasLocalSize 3 n (fun x => decide ((List.ofFn x).count true % 2 = 1)) (n / 2)`,
against n - 1 binary gates (L_meta_239).
Evidence: a chain carrying the count mod 3 in two wires was checked on all inputs for n <= 12, l = 3..6, all
r [computed]. The n = 5 case is proved [Lean, `SP346Cards.mod3_fanin3_n5`]:
`∀ r < 3, HasLocalSize 3 5 (count = r mod 3) 5`. The hub's binary floor there is 7 (d121a3174e7f); our exact
search gives at least 8 (D4). One CHOPRS oracle language would need two selector bits per gate (fan-in 5).

## C4. GHKK-MAJ3-GADGET-4 (prove; proof ready) [Lean; minimality of 4 computed]
Where: under 670a7746addc next to the ceiling rows 03c759b5421e and 6de27dd13513.
Plain: GHKK Section 3.2 with the exact gadget cost. Replace each input of f by MAJ3 of three fresh inputs.
Substituting any one input by any function of all inputs then removes at most 4 gates, because the 4-gate
MAJ3 ((x xor y) and (y xor z)) xor y fed into the two partner positions undoes the substitution. GHKK wrote 5.
C(MAJ3) = 4 over the full binary basis [computed: exhaustive brute force and SAT, D4].
```lean
∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (p : Fin (n * 3)) (ρ : (Fin (n * 3) → Bool) → Bool) (s : ℕ),
  let h : (Fin (n * 3) → Bool) → Bool := fun x => f fun i =>
    let a := x (finProdFinEquiv (i, 0))
    let b := x (finProdFinEquiv (i, 1))
    let c := x (finProdFinEquiv (i, 2))
    (a && b) || (a && c) || (b && c)
  PEqualNP.MetaComplexity.HasBinarySize (n * 3) (fun x => h (Function.update x p (ρ x))) s →
  PEqualNP.MetaComplexity.HasBinarySize (n * 3) h (s + 4)
```
Status: proved as `SP346Gadget.c4` in lean/Gadget.lean (Mathlib + Defs/BinaryCircuit, no sorry, no
native_decide; axioms propext, Classical.choice, Quot.sound). The proof computes the block majority with
four gates, renames the block's three input wires to it, and shifts the other gates by 4.
`maj3_le_4` (lean/Cards.lean) gives the matching upper bound.
Optional second part: `¬ HasBinarySize 3 maj3 3`. It is decidable but large; a certificate-based proof is
the realistic route.

## C5. GHKK-G1ST-SIZE (computed: C(g1st) in [9, 11]) [computed; Lean for the upper bound]
Where: next to C4. GHKK Lemma 4 gives the 1-stable g1st on 5 inputs "of circuit complexity at most 11". The
ceiling for mu_alpha with 1-substitutions scales with C(g1st). D4 gives the exact value or the bracket, and the
statement to post is filled in there:
`HasBinarySize 5 g1st S` with the explicit circuit (decidable by `decide`), plus `¬ HasBinarySize 5 g1st (S-1)`
only if a checkable certificate is produced. g1st's table (row t, x_i = bit i of t) is 0x166e7ac0.
Value found [computed]: 9 <= C(g1st) <= 11. Sizes up to 8 are refuted (E-SAT: CaDiCaL from s = 1 up to 7,
Kissat at 8; CaDiCaL hit its time cap at 8). Sizes 9 and 10 stayed open after
5400-6000 s per run with CaDiCaL and Kissat, with and without rule (d). So the card to post is the upper
bound `HasBinarySize 5 g1st 11` (proved) and the question whether 9 or 10 gates suffice. A 9- or 10-gate
circuit would lower the per-substitution ceiling that GHKK derive from g1st.
Already proved [Lean, lean/Cards.lean]: `g1st_le_11` (GHKK's circuit) and `g1st_one_stable` (for distinct
i, j some setting of the other three inputs leaves x_i). `maj3_le_4` is proved there as well, for C4.

## C6. CIRCUIT-TO-NETWORK (define, then prove) [by hand; cited: Zhou arXiv 2611.38525, Lemma 7.15]
Where: under 670a7746addc ("which measure goes further"). This is the only checkable piece of the claimed
superlinear bound (Zhou Theorem 1.16 / Weis), whose lower-bound input is an unrefereed manuscript.
Definition: an exact bit network over ZMod 2 with vertex tables of arity <= 3, internal wires that pair two
slots, ordered exterior slots, contraction = sum over internal wire values of the product of tables, and
volume = vertices + internal wires + exterior wires.
```lean
structure BitNet where
  verts : List (Σ k : Fin 4, (Fin k → Bool) → ZMod 2)
  wires : List ((ℕ × ℕ) × (ℕ × ℕ))      -- (vertex, slot) pairs
  ext : List (ℕ × ℕ)                    -- exterior slots, input order
def BitNet.WellFormed (T : BitNet) : Prop :=
  let slots := (T.wires.flatMap fun w => [w.1, w.2]) ++ T.ext
  slots.Nodup ∧ ∀ v j, (v, j) ∈ slots ↔ ∃ h : v < T.verts.length, j < (T.verts.get ⟨v, h⟩).1.val
def BitNet.volume (T : BitNet) : ℕ := T.verts.length + T.wires.length + T.ext.length
-- slotVal and contract: see lean/Cards.lean (sum over a : Fin T.wires.length → Bool of the product of
-- the vertex tables, each slot reading its wire's value in a, or its exterior input)
```
Statement:
```lean
∀ (N s : ℕ) (f : (Fin N → Bool) → Bool), PEqualNP.MetaComplexity.HasBinarySize N f s →
  ∃ T : BitNet, T.WellFormed ∧ T.ext.length = N ∧ T.volume ≤ 16 * (s + N + 1) ∧
    ∀ x : Fin N → Bool, T.contract x = if f x then 1 else 0
```
The constant: at most 4s + N + 2 vertices of arity <= 3, so at most 3 times as many wires [by hand].
compute/netcheck.py builds this network for 1500 random binary circuits (N <= 4, s <= 7, including reads of
missing wires and a missing output). It contracts each one exactly and matches the circuit on every input.
Each wire joins exactly two slots. The largest volume / (s + N + 1) seen is 6 [computed].
