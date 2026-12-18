# Side project 359: notes

THIS IS A FORMAL REDUCTION CONDITIONAL ON AN UNVERIFIED IMPORTED BOUND, NOT A LOWER BOUND.
The imported bound is display (49) of Zhou, arXiv 2611.38525v3 (p. 143), which Zhou attributes to an
OpenAI manuscript ([Ope26d] "The matrix multiplication exponent is nine fourths", Theorem 2.2). Zhou
credits the circuit consequence (Theorem 7.17) to Weis ([Wei26]). In Lean, (49) is the
hypothesis `Hyp49`. It is never an axiom. Nothing in this project says whether (49) is true. The
wording throughout is "if (49) holds".

Paper text: side-project347_workdir/papers/arxiv_2611.38525.txt, lines 8224-8360. The text
extraction drops exponents: "2w words" means 2^w words, and "Nw = 2w2w" means N_w = 2w * 2^w.

Lean files (in lean/):
- Network.lean: D1-D4, T1, T2, renaming of exterior legs, non-vacuity, sanity theorems.
- Distinct.lean: D5-D7, layout independence, T3, T4.
- Parity.lean: T5, both directions.
- Axioms.lean: `#print axioms` and `#print` of the definitions.
- Sanity.lean: `#eval` brute-force checks.
- SP359All.lean: the first four concatenated, so a reviewer can compile it with a plain `lake env lean`.

## Definitions next to the paper

### D1, D2: Definition 7.13 (exact trivalent bit network)

Paper:

> Fix a finite field K. A bit network consists of finitely many vertices v, each carrying a table
> A_v : {0,1}^{u_v} -> K for a nonnegative integer arity u_v. An internal wire pairs two distinct
> argument positions, with each position in at most one pair; each remaining position gives one
> exterior wire. The exterior positions have a fixed order. Loops, parallel wires and disconnected
> networks are allowed.
>
> For fixed values of the exterior bits, assign a common internal bit value to the two positions
> of each paired wire, multiply all local table entries, and sum over the internal bit assignments.
> The resulting array is the tensor represented exactly by the network.
>
> The network is trivalent if u_v <= 3 at every vertex. [...] let vol_K(T) be the minimum of the sum
> of the numbers of vertices, internal wires and exterior wires over all trivalent bit networks
> representing T exactly (with value +inf if there is no such network).

Lean (Network.lean):

```lean
structure Vtx (K L : Type) where
  arity : ℕ
  table : (Fin arity → Bool) → K
  label : Fin arity → L
structure Net (K E : Type) where
  W : ℕ
  verts : List (Vtx K (E ⊕ Fin W))
Net.WF        := (∀ e, labels.count (inl e) = 1) ∧ (∀ i, labels.count (inr i) = 2)
Net.Trivalent := ∀ v ∈ verts, v.arity ≤ 3
Net.value x   := ∑ σ : Fin W → Bool, (verts.map (fun v => v.eval (Sum.elim x σ))).prod
Net.volume    := verts.length + W + Fintype.card E
```

Here `v.eval a = v.table (fun j => a (v.label j))`, and `labels` is the list of all position labels
(vertex by vertex, position by position).

Why this is the paper's notion. A position is a pair (vertex index in the list, j < arity). The
label says where position j of vertex v goes: either to exterior wire `e : E` or to internal wire
`i : Fin W`.

- Under `WF`, every internal label occurs at exactly two positions. Those two positions are
  distinct, because they are two different entries of the label list. That is the paper's pairing
  of two distinct positions.
- Every exterior label `e` occurs at exactly one position. So the exterior positions are in
  bijection with E. For E = Fin N, that bijection is the paper's fixed order of exterior positions.
- Conversely, take a paper network. Number its internal wires 0..W-1 and its exterior positions
  0..N-1, and label each position accordingly. This gives a `WF` net with the same vertex count,
  wire count and N. So the two notions correspond with volume preserved.
- Loops are allowed: both ends of an internal wire may sit on the same vertex.
- Parallel wires are allowed: two internal wires may join the same two vertices.
- Disconnected networks are allowed: nothing requires connectivity.
- Arity-0 vertices are allowed. Their table is a scalar.
- `value` is the paper's contraction. All positions labelled `inr i` read the common bit `σ i`.
  Exterior positions read `x`. The table entries are multiplied and the result is summed over all σ.
- `volume` = vertices + internal wires + exterior wires.
- The paper fixes a finite field K. The Lean definitions take any type K, and T1 holds over every
  commutative semiring. D3, D4 and everything downstream use K = ZMod 2 = F_2.

Renaming exterior legs (`Net.mapExt`, `VolLE.perm`) preserves WF, trivalence and volume. It turns
the value at x into the value at x ∘ π. So vol_F2 is invariant under permuting input bits. This is
what makes the bit layout of D_w immaterial (see D5).

### D3: Definition 7.14 (truth tensor), entry by entry

Paper: T_f = sum_x f(x) e_{x_1} ⊗ ... ⊗ e_{x_N}, "the values of f are interpreted as 0, 1 in K. Thus
T_f is the array of values of f".

Lean: `Represents net f := ∀ x, net.value x = if f x = true then 1 else 0` (over ZMod 2). The entry of
T_f at x is f(x) ∈ {0,1}; the network's entry at x is `net.value x`.

### D4: vol_F2(T_f) <= v

`VolLE f v := ∃ net : Net (ZMod 2) (Fin N), net.WF ∧ net.Trivalent ∧ Represents net f ∧ net.volume ≤ v`.

"vol_F2(T_f) > r", with the minimum over an empty set being +inf, is `∀ v, VolLE f v → r < v`.
This avoids an infimum.

### D5: list distinctness

Paper (before (49)): "For an integer w >= 1, let D_w be the indicator that a list of 2^w words, each
of length 2w bits, has no repeated word, and put N_w = 2w 2^w."

Lean (Distinct.lean):

```lean
def Nw (w : ℕ) : ℕ := 2 * w * 2 ^ w
def word (w) (x : Fin (Nw w) → Bool) (j : Fin (2 ^ w)) : Fin (2 * w) → Bool :=
  fun b => x ⟨2 * w * j + b, _⟩
def D (w) (x) : Bool := decide (Function.Injective (word w x))
```

Layout choice. The paper does not fix the order of the N_w bits. Here word j occupies bits
2w*j .. 2w*j + 2w - 1, in order. The choice does not matter:

- `DL w L` is list distinctness in any layout `L : Fin (2^w) × Fin (2w) ≃ Fin N_w`.
- `volLE_layout` proves `VolLE (DL w L) v ↔ VolLE (D w) v`.
- `hyp49At_layout` proves that (49) in any layout family is the same statement as `Hyp49At`.

So `Hyp49` is "(49) in this layout" and also "(49) in every layout".

Sanity checks:
- `D_one` (by `decide`): D_1 on 4 bits is `!((x0 == x2) && (x1 == x3))`, i.e. true iff the two 2-bit
  words differ.
- `D_one_not_const`: D_1 is not constant.

### D6: the padded language (proof of Theorem 7.17)

Paper: "To extend the family to all input lengths N >= N_1, choose the largest w with N_w <= N and
ignore the remaining bits. [...] Fixing the ignored input bits to zero converts any circuit for the
new length back to a circuit for D_w with no increase in size [...] For the finitely many smaller
lengths define the language arbitrarily."

Lean:

```lean
def wOf (N : ℕ) : ℕ := Nat.findGreatest (fun w => Nw w ≤ N) N
def PaddedLD : Language Bool := {x | D (wOf x.length) (fun i => x.getD i false) = true}
```

The case N < N_1 = 4. Here wOf N = 0, and D_0 is distinctness of a single empty word, which is
true. So every string of length 0..3 is in the language (`short_mem_PaddedLD`). This is the
paper's "define arbitrarily", made explicit. It does not affect any theorem, which only looks at
lengths N >= N_{w0}.

Lemmas about wOf:
- `wOf_spec`: N_{wOf N} <= N.
- `wOf_max`: N < N_{wOf N + 1}.
- `wOf_Nw`: wOf N_w = w.
- `wOf_mono`: wOf is monotone.
- `le_four_Nw_wOf`: N <= 4 N_{wOf N} when wOf N >= 1 (the paper's N_w = Θ(N)).

### D7: (49)

Paper, verbatim apart from the exponents the extraction drops:

> For an integer w >= 1, let D_w be the indicator that a list of 2^w words, each of length 2w bits,
> has no repeated word, and put N_w = 2w 2^w. Over the binary field there is a constant η > 0 such
> that for every sufficiently large w,
>
>     vol_F2(T_{D_w}) > N_w w^η.        (49)

Lean:

```lean
def Hyp49At (η : ℝ) (w0 : ℕ) : Prop :=
  0 < η ∧ ∀ w : ℕ, w0 ≤ w → ∀ v : ℕ, VolLE (D w) v → (Nw w : ℝ) * (w : ℝ) ^ η < v
def Hyp49 : Prop := ∃ η : ℝ, ∃ w0 : ℕ, Hyp49At η w0
```

Direction and strictness:
- "vol > X" means every network has volume > X. That is `VolLE (D w) v → X < v`. Strict, as in (49).
- "there is η > 0": `∃ η, 0 < η ∧ ...`.
- "for every sufficiently large w": `∃ w0, ∀ w ≥ w0`.
- `w^η` is `Real.rpow`. For w >= 1 it agrees with the usual power.
- `hyp49At_iff_floor` proves the plan's form is the same statement: `Hyp49At η w0 ↔ 0 < η ∧ ∀ w ≥ w0,
  ¬ VolLE (D w) ⌊N_w w^η⌋`.

Weaker-looking form:

```lean
def Hyp49Lin : Prop := ∀ c : ℕ, ∃ w0, ∀ w ≥ w0, ∀ v, VolLE (D w) v → c * Nw w < v
```

`hyp49Lin_of_hyp49 : Hyp49 → Hyp49Lin`. This uses w^η -> ∞. `main_of_lin` proves the main
conclusion from `Hyp49Lin` alone.

Non-vacuity. Neither Hyp49 nor Hyp49Lin is trivially provable:
- The quantifier `∀ v, VolLE (D w) v → ...` is not over an empty set. `volLE_D` gives
  `VolLE (D w) (45 * 2^N_w + 2 N_w + 4)` for every w. The proof goes through the hub's Shannon
  construction and T1.
- `volLE_every` gives the same for every Boolean function.

Neither is refuted by a counting slip through an empty type:
- `VolLE.card_le` and `volLE_D_ge` show that every network for D_w has volume >= N_w (its exterior
  wires).
- `D_one_not_const` shows D_1 is not constant.
- `twoTerms_zmod2` and `twoTerms_nat` check that the sum is really taken in K: two equal terms give
  0 in ZMod 2 and 2 in ℕ.
- For W = 0 the sum has exactly one term (`Fintype.sum_unique`, used in `value_init`), not zero.

The project proves nothing about whether (49) holds.

## T1: Lemma 7.15 on the hub type

Paper:

> Let f : {0,1}^N -> {0,1} have a Boolean circuit of size s with arbitrary gates of fan-in at most
> two and unrestricted fan-out. Then over every finite field K, its truth tensor satisfies
> vol_K(T_f) = O(s + N).

The paper's proof uses gate tables 1{c = g(a,b)}, equality trees at sources and a (0,1) pin.

Lean:

```lean
theorem lemma_7_15 {K : Type} [CommSemiring K] (C : Circuit) (n : ℕ)
    (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ net : Net K (Fin n), net.WF ∧ net.Trivalent ∧
      (∀ x, net.value x = if C.eval (List.ofFn x) = true then 1 else 0) ∧
      net.volume ≤ 9 * C.size + 2 * n + 4
```

Corollaries:
- `volLE_of_circuit` is the F_2 form of the 9s + 2n + 4 bound.
- `volLE_of_circuit'` gives 10s + 3n + 5, the constant of side project 357.
- `volLE_of_fanInTwo` covers the hub's `FanInTwo`.
- T2 is `no_small_circuit`.

### Construction and invariant

The construction is a chain, not a tree. Each wire keeps one "open" exterior leg. Every use of the
wire consumes that leg through an equality vertex (arity 3). The vertex gives one copy leg and one
new open leg. Steps:

1. `init n`: one (1,1) table per input (arity 1). Its leg is the input's open leg.
2. For gate j (`gateStep`): for each of the two input slots, `slot` does one of two things:
   - if the slot reads an existing wire (index < n + j), it consumes that wire's open leg (`consume`);
   - otherwise it adds a constant-false source (table (1,0), `constSrc`).

   Then `gate2` joins the two slot legs and a new output leg with the arity-3 table
   1{t2 = op.eval([t0, t1].take k)}, where k = number of inputs (0, 1 or 2). The output leg is the
   new wire's open leg.
3. `outNet`: if the output index exists, consume its open leg and pin the copy with (0,1).
   Otherwise attach the scalar 0 (`zeroOut`).
4. `closeAll`: close the s gate wires' open legs with (1,1) tables. The n input legs stay exterior.

The invariant (`value_stage` + `consB_iff`): the network after j gates has exterior legs for wires
0..n+j-1. Its value at y is 1 iff y is the wire assignment that the hub computes from the inputs.
In Lean: `List.ofFn y = wiresFrom (gates.take j) inputs`. Otherwise the value is 0.

Every vertex has arity <= 3, whatever the fan-in. Correctness needs each gate to read at most two
wires.

Hub conventions handled:
- Missing wires read false (constant-false source).
- An output index out of range gives value 0, matching `getD output false`.
- Repeated inputs: two consumptions of the same wire.
- 0- or 1-input gates: `take k`, so AND [] = true and NOT reads its first input.
- Dead gates: their open leg is closed by (1,1).
- Any `GateOp`, including MOD m and MAJ.

No hub convention makes T1 false.

### Count

`size_stage`: after j gates, n + 3j vertices and W <= 4j. `outNet` adds at most 2 vertices and 2
wires. `closeAll` adds s vertices and s wires. Total:

vertices <= n + 4s + 2, W <= 5s + 2, exterior = n, so volume <= 9s + 2n + 4.

Brute-force evaluation of the literal sum (Sanity.lean, logs/Sanity.log) matched `Circuit.eval` on
every input in these cases:
- AND;
- OR on one input;
- a missing wire;
- NOT;
- AND [];
- OR [];
- a dead gate plus MOD 2;
- output out of range;
- output = input wire.

## T3: padding, and how the size is kept

`padMap M N s i := if i < M then i else if i < N then M + s else i - (N - M)`.

`padCircuit C M N` has the same gates, each input list mapped by `padMap`, and the output mapped by
`padMap`. Run on M bits, the effect is:
- inputs i < M stay;
- inputs M <= i < N go to index M + s, which does not exist while the s gates run, so it reads
  false: these are the ignored bits fixed to 0;
- gate wire N + g becomes M + g.

No gate is added or removed:
- `padCircuit_size`: same size;
- `padCircuit_fanIn`: same inputs per gate;
- `padCircuit_ops`: same operations, so `SIZE`'s AND/OR/NOT restriction is kept.

`padCircuit_eval` proves `(padCircuit C M N).eval x = C.eval (x ++ replicate (N - M) false)` for
|x| = M. The proof is an invariant over `wiresFrom`.

`padding`: if C decides PaddedLD at length N and w = wOf N, then the padded circuit computes D_w on
N_w bits and has the same size.

## T4

- `main (h49 : Hyp49) (c : ℕ) : PaddedLD ∉ SIZE (fun n => c * n)`.
- `main_of_lin`: the same from `Hyp49Lin`. It uses one length N = N_w and the constant 9c + 3.
- `main_all_lengths`: from `Hyp49`, for every c there is N0 such that every fan-in-2 circuit
  deciding PaddedLD at any length N >= N0 has more than c*N gates. It uses the constant 36c + 3 and
  N <= 4 N_w.
- `main_quant`: from `Hyp49At η w0`, at every N with wOf N >= w0, every circuit (any `GateOp`, at
  most two inputs per gate) deciding PaddedLD has N_w w^η < 9 s + 2 N_w + 4 and N_w w^η < 10 s + 3N + 5.
- `main_quant'`: for N >= N_{w0}, s > (N_w w^η - 3N - 5)/10, the plan's form.

No linear-size predicate exists in the hub (grep: none). `SIZE (fun n => c * n)` for every c is
used directly.

## T5: parity circuits (Parity.lean)

- `parityOf C n r x := decide (Odd #{y : Fin r → Bool | C.eval (ofFn (Fin.append x y))})`.
- `volLE_parity` (circuit to network): T1's network on n + r inputs with the r witness legs closed
  by (1,1) gives `VolLE (parityOf C n r) (9 s + 2n + 3r + 4)`.
- `parity_of_volLE` (network to circuit): from `VolLE f v` there is a circuit with r <= v witness
  bits and at most 37 v + 1 AND/OR/NOT gates of fan-in <= 2 with f = parityOf C n r.
  - The witness bits are the internal wires.
  - Each vertex's "table entry = 1" indicator has at most 3 inputs. It is built by the hub's
    Shannon construction (<= 36 gates), relocated to read the vertex's wires.
  - One AND per vertex accumulates the indicators, plus one constant-true gate.
  - Over F_2 the product of entries is 1 iff all are 1 (`prod_zmod2`). The sum over σ is the parity
    of the number of satisfying σ.
- `parity_bound_of_hyp49`: under `Hyp49At η w0`, for w >= w0, every parity circuit for D_w with r
  witness bits and fan-in <= 2 has N_w w^η < 9 s + 2 N_w + 3 r + 4.

## Library and board (start of the run)

- Library grep for TensorNetwork, BitNetwork, trivalent, network, contraction, tensor, hyperedge
  found nothing usable. The hits are unrelated: a TrivalentTree section in an Outside pcx file, and
  hyperedge in Defs/NewLowMerge.
- Distinctness hits are only in Outside V_meta files.
- No linear-SIZE predicate.
- Reused: `PEqualNP.MetaComplexity.Helpers.Shannon` (wiresFrom lemmas, `shannon`).
- Board `ogx board --search network|volume|distinct --all`: no related task.

## Compile commands

From ~/sources/pequalnp/pequalnp-proofs/lean, with W = side-project359_workdir/lean:

```
fate run --mem 10G --name sp359 -- nice lake env lean -R $W -o $W/build/Network.olean -i $W/build/Network.ilean $W/Network.lean
fate run --mem 10G --name sp359 -- nice lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$W/build\" lean -R $W -o $W/build/Distinct.olean -i $W/build/Distinct.ilean $W/Distinct.lean"
(same for Parity.lean, then Axioms.lean and Sanity.lean without -o)
fate run --mem 10G --name sp359 -- nice lake env lean $W/SP359All.lean     # single file, no local imports
```

Logs are in logs/*.log, each with the command, a UTC timestamp, the exit code and seconds.
