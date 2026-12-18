# 358 NOTES: weight bands of monotone functions, the known upper bounds in hub types

Executor: Opus, 2026-12-18. Plan: PLAN.md (Fable). Times: PROGRESS.md. Nothing was posted.
Labels: [Lean] = lean/SliceBank.lean compiles against the merged library, no sorry, no native_decide,
axioms propext, Classical.choice, Quot.sound (printed with #print axioms); [by hand] = my argument,
written out here; [computed] = scripts/, exhaustive or SAT as said; [cited] = source named.
All of L1, L2, L3 are known mathematics (Dunne; Berkowitz; Kardes). The contribution is the formal
statement and proof in hub types with explicit constants.

## 0. Hub threads (read 2026-12-18 11:50 with ./og2/ogx show ... --all --json)
- e9c0d8248a4f: the last item is our own finding of 17 Dec 22:14. Nothing answered since.
- 2e45c5225a30: our band question (17 Dec 22:14) got a voice reply (lead, 22:22): the record holds no bound
  for bands of width 2 or more in either direction; "what we have checked in house stops at the slice case
  you cite and the band split you read in L3406"; the outside bounds (Dunne ceiling, Kardes) are treated
  as cited, not checked. Requested next step: "a closed Lean statement for the width-two case (an upper
  bound on the monotone size of band f a 2 in terms of the slices' monotone size and n, or a family where
  it fails), proposed under this direction and naming which of your two consequences it feeds."
  `SP358.band2_of_slices` below is that statement. A second voice note (22:28) answers a different
  proposal (LP rounding flips) and is not about bands.

## 1. Hub definitions used, exactly
- `Rule n := (Fin n → Bool) → Bool` (NotProfileComposition).
- `Budget f k s` (NotProfileComposition): `∃ C : Circuit, FanInTwo C ∧ notCount C ≤ k ∧ C.size ≤ s ∧
  ∀ x, C.eval (List.ofFn x) = f x`. Meaning, from the definitions:
  - circuit = straight-line program (`CircuitLowerBounds.Circuit`): wires 0..n-1 carry the inputs
    (`List.ofFn x`), gate j makes wire n+j; a gate may read only existing wires in effect, since a wire
    that does not exist (yet) reads `false`; the output wire is any index (nonexistent: `false`).
  - `FanInTwo C`: every gate is AND, OR or NOT and reads at most two wires. AND/OR of no wire are the
    constants true/false; of one wire a copy. NOT negates its first input (NOT of no wire is `true`),
    so a NOT gate may sit anywhere, not only on inputs.
  - `notCount C`: the number of gates whose op is NOT, wherever they are.
  - `C.size`: the number of gates, every gate counted once (NOT gates, constants and copies included);
    inputs are not counted. `Budget f 0 s` is "a NOT-free fan-in-two circuit of size at most s".
- `weight x = ∑ i, (x i).toNat`; `band f a w x = if weight x < a then false else if a + w ≤ weight x
  then true else f x` (NotProfileWeightBand). So `band f a 0 = Th_a` (proved: `band_zero`) and
  `band f a 1` is exactly the a-slice `(f ∧ Th_a) ∨ Th_(a+1)` of the literature at every a, boundary
  weights included (a = 0, a ≥ n). No failure of the kind the plan asked to report.
- `band_mono` in the library needs `Monotone f` (and is private). For w = 1 it is not needed: a slice
  is monotone for every f, and L2 below has no monotonicity hypothesis. For w ≥ 2 a non-monotone f can
  give a non-monotone band, so `Monotone f` (or at least a monotone band) is necessary there.
- Builder: `PEqualNP.FiniteGateBank` (Net n = gate list with fan-in two that reads back; `p.has raw f` =
  some wire of p computes f on every input; `Grow raw p q size neg` = q keeps all of p's functions,
  adds at most `size` gates and exactly `neg` NOT gates; `binary`, `invert`, `batch`, `anyList`).
- New definitions in the file (mine): `MBudget n m h t` (multi-output NOT-free cost in the marked-wire
  convention of `NotBracket.HasOneNotCost`: one circuit, one wire `o i` per output, `wireValue C
  (List.ofFn x) (o i) = h i x`, FanInTwo, notCount ≤ 0, size ≤ t); `deletions f a w i x = band f a w (x
  with x_i := false)`; `th k x = decide (k ≤ weight x)`; `drRun`, `drFun` (dual-rail semantics);
  `bandSize` (the L3 recurrence).

## 2. What the merged library already has [read 2026-12-18]
Read: NotProfileWeightBand (whole), NotProfileGuard (whole), NotProfileComposition (whole), NotProfileFirstDrop
(header, declarations), Defs/NotBracket (whole), Defs/CircuitLowerBounds (circuit part), Defs/MetaComplexity
(FanInTwo), Helpers/FiniteGateBank and OrderedThresholdBank (whole), EdgeUpperMono (Bld), CoverCircuitList
(run lemmas), L3397, L3398, L3402-L3406 (statements), MarkedInversionRank.circuit_rank (statement).
- No slice, ceiling or pseudo-complement theorem. A case-insensitive grep of PEqualNP/ (2026-12-18 12:50)
  finds no hit for Berkowitz, Dunne or pseudo-complement. The hits for "slice" and "ceiling" were checked by
  context and are other notions: NotProfileGuard `sliceBuild` (a subcube restriction), PivotSlices,
  CircuitLowerBounds SatSlice and ThrCount (slices of a language at one length), Gct MethodCeiling, and
  Outside files (`lower_slice`, `sliceMove`, `ceilingWire` of L_lib_1522, ...), none about a weight slice
  of a monotone function or Dunne's ceiling.
- L3406 (`majorityDrop`) takes the slice costs (`leaves`) and a majority circuit (`major`) as hypotheses.
- `OrderedThresholdBank.decode` complements an already available sorted bank with NOT gates (4k+b gates, b
  NOTs). It is not a monotone threshold bank, so it does not fit L2; I built the monotone bank on
  FiniteGateBank instead (`countBank`, `thBank`, `thDel_bank`).
So no item was stopped as a duplicate.

## 3. Lean: lean/SliceBank.lean [Lean]
Compile (from pequalnp-proofs/lean): `fate run --mem 10G --name sp358 -- $HOME/.elan/bin/lake env lean
/abs/path/lean/SliceBank.lean`; log lean/SliceBank.log (only the #print axioms lines; no warnings).
Imports PEqualNP.Library.NotProfileWeightBand and PEqualNP.Library.Helpers.FiniteGateBank. Namespace SP358.

### Method
- Push-down of NOT gates by dual rail, done semantically inside a Net (`sim2`, `drNet`): every wire gets
  a positive and a negative rail; AND/OR cost two new gates (AND on one rail, OR on the other), NOT
  costs none (it swaps the rails), missing wires read (false, true). The negative rail of input j is read
  from any available function `h j`. `dr_neg`: with `h j = NOT x_j` the positive rail is the circuit's
  value; `dr_mono`: both rails are monotone in both input rails. So `drFun C x y` is a function monotone
  in y with `drFun C x (NOT x) = C.eval x`: a DeMorgan circuit with input literals `y` for `NOT x`.
- Copy of a NOT-free circuit into a net, inputs read from available functions (`sim1`, `copyNet`): one gate
  per gate. This gives the substitution `x_i := false` used for the pseudo-complements.
- Size and NOT count are tracked by FiniteGateBank's `Grow`; at the end `budget_of_net` turns a NOT-free
  net into a hub `Budget _ 0 _`.

### (L1) Dunne's pseudo-complement lemma, the direction used
`SP358.pseudo` (semantic core):
```
theorem pseudo (F : Rule n) (Φ : Pt n → Pt n → Bool) (hΦ : ∀ x, Monotone (Φ x))
    (hrep : ∀ x, Φ x (fun i => !x i) = F x) (h : Fin n → Rule n)
    (lo : ∀ i x, F (Function.update x i false) ≤ h i x)
    (hi : ∀ i x, h i x ≤ F (Function.update x i true)) :
    ∀ x, Φ x (fun i => h i x) = F x
```
Proof [Lean, and by hand]: at a point x, if F x = 1 then h(x) ≥ NOT x coordinatewise (where x_i = 0, lo gives
h_i x ≥ F x = 1), so Φ x (h x) ≥ Φ x (NOT x) = 1; if F x = 0 then h(x) ≤ NOT x (where x_i = 1, hi gives
h_i x ≤ F x = 0), so Φ x (h x) ≤ 0. Neither F nor h needs to be monotone; only Φ in y.
`SP358.dunne_replace` (circuit form in hub types, NOT gates anywhere, push-down included):
```
theorem dunne_replace {k s t : ℕ} {F : Rule n} (hC : Budget F k s) (h : Fin n → Rule n)
    (hh : ∀ i, Budget (h i) 0 t)
    (lo : ∀ i x, F (Function.update x i false) ≤ h i x)
    (hi : ∀ i x, h i x ≤ F (Function.update x i true)) :
    Budget F 0 (2 * s + n * t + 2)
```
The push-down at most doubles the size (2 per AND/OR gate, 0 per NOT gate); +2 constant gates.

### (L2) Berkowitz's slice theorem, width 1, no cap on n or s
```
theorem berkowitz_slice' {k s : ℕ} (f : Rule n) (a : ℕ) (hC : Budget f k s) :
    Budget (band f a 1) 0 (2 * s + (8 * n * a + 4 * n + 6))
```
c1 = 2, T(n, a) = 8na + 4n + 6 (≤ 8n² + 4n + 6 for a ≤ n). Any f (no monotonicity), any number of NOT
gates k. Pseudo-complements h_i = Th_a(x with x_i := 0); bank `thDel_bank`: all n of them with
6na + 2n + 2 gates (suffix counts and prefix counts, two gates per input and level, then
OR over k ≤ a of [k ≤ prefix] AND [a-k ≤ suffix]: 2(a+1) gates per i), plus Th_a, Th_(a+1) (2n(a+1)).
A first version with n separate copies of a Th_a circuit is kept: `berkowitz_slice`, size
2s + n(2 + 2na) + 2n(a+1) + 4 (T = O(n²a)).
Literature for comparison [cited: Jukna's note: for the k-slice F = f ∧ Th_k ∨ Th_(k+1), "Theorem 10.1 in
the book shows that for every k, mcirc(F) ≤ circ(F) + O(n log² n)"]. The note does not restate the circuit
model and I did not check the book's, so I compare no constants. The factor 2 here comes from the push-down
of NOT gates that sit anywhere in a hub circuit; for a circuit whose NOT gates read only inputs, the positive
rail alone suffices and the same argument gives factor 1 [by hand; not formalized]. The O(n log² n) bank
(sorting networks) is not formalized; mine has O(na) gates.

### (L3) Kardes's Lemma 5.1, width w, the exact recurrence
```
def bandSize (n s a : ℕ) : ℕ → ℕ
  | 0 => 2 + n * (2 * a)
  | w + 1 => 2 * s + n * bandSize n s a w + n * (2 * (a + w + 1)) + 4

theorem kardes_band {k s : ℕ} (f : Rule n) (hf : Monotone f) (a : ℕ) (hC : Budget f k s) :
    ∀ w, Budget (band f a w) 0 (bandSize n s a w)

theorem bandSize_le (n s a w : ℕ) :
    bandSize n s a w ≤ (n + 1) ^ w * (2 * s + 2 * n * (a + w) + 2 * n * a + 6)
```
So S(w+1) ≤ n S(w) + 2s + 2n(a+w+1) + 4 and S(w) ≤ (n+1)^w (2s + 4n(n+1) + 6) when a + w ≤ n + 1: Kardes's
n^(w+O(1)) (s+1) with explicit constants. The step (`ceilingStep`) is Dunne's ceiling lemma for bands, with
pseudo-complements h_i(x) = band f a w (x with x_i := 0) (Kardes's choice; she writes it as
F|x_i=0 ∨ Thr_b). One copy of the width-w circuit per i, so a factor n per layer. hf is used only in the
upper sandwich (`band_step_hi`: f(x with x_i:=0) ≤ f(x with x_i:=1)).
```
theorem ceilingStep {k s t a w : ℕ} {f : Rule n} (hC : Budget f k s) (G : Rule n)
    (hG : Budget G 0 t)
    (lo : ∀ i x, band f a (w + 1) (Function.update x i false) ≤ G (Function.update x i false))
    (hi : ∀ i x, G (Function.update x i false) ≤ band f a (w + 1) (Function.update x i true)) :
    Budget (band f a (w + 1)) 0 (2 * s + n * t + n * (2 * (a + w + 1)) + 4)
```

### Jointly computed pseudo-complements (Jukna's Remark 1) [Lean]
```
theorem ceilingStep_joint {k s t a w : ℕ} {f : Rule n} (hC : Budget f k s) (h : Fin n → Rule n)
    (hh : MBudget n n h t)
    (lo : ∀ i x, band f a (w + 1) (Function.update x i false) ≤ h i x)
    (hi : ∀ i x, h i x ≤ band f a (w + 1) (Function.update x i true)) :
    Budget (band f a (w + 1)) 0 (2 * s + t + n * (2 * (a + w + 1)) + 4)
```

### The two-layer band from its two slices (the row asked for on 2e45c5225a30) [Lean]
```
theorem band2_oneNot {ta tb : ℕ} (f : Rule n) (a : ℕ) (ha : Budget (band f a 1) 0 ta)
    (hb : Budget (band f (a + 1) 1) 0 tb) :
    Budget (band f a 2) 1 (ta + tb + n * (2 * (a + 1)) + 5)

theorem band2_of_slices {ta tb : ℕ} {f : Rule n} (hf : Monotone f) (a : ℕ)
    (ha : Budget (band f a 1) 0 ta) (hb : Budget (band f (a + 1) 1) 0 tb) :
    Budget (band f a 2) 0 ((n + 2) * ta + 2 * tb + 6 * n * a + 8 * n + 14)
```
band f a 2 = (band f a 1 ∧ NOT Th_(a+1)) ∨ band f (a+1) 1 has a one-NOT circuit; the ceiling step with the n
deletions of the lower slice (one copy each) removes the NOT. Roles can be swapped [by hand; computed check
for all monotone f on n ≤ 4, scripts/common_pc_check.py]: h_i(x) = band f (a+1) 1 (x with x_i := 1), the
insertions of the upper slice, are also pseudo-complements for band f a 2, giving 2 ta + (n+2) tb + O(na)
(not formalized). No general circuit for f is assumed: only the slices' monotone sizes, n and a.
Which of the two consequences of our question it feeds [by hand]: (1) "2^(O(w)) poly(n, s) for every such f"
would follow if the factor n + 2 on ta could be replaced by a constant at every layer; as proved, iterating it
gives n^(w+O(1)) again, the same as Kardes. (2) "n^(omega(1)) for some f at w = o(log n)" is not touched at
w = 2, where every bound is polynomial. So it decides neither; it is the w = 2 base row (1) would have to
improve and the bound a lower-bound attempt for (2) would have to exceed by more than the factor n + 2.

### L3406 with its cost hypotheses discharged [Lean]
```
theorem majorityDrop_of_circuit (n d q k s : ℕ) (f : Rule n) (width : 2 ^ d = n + 1)
    (hf : Monotone f) (hC : Budget f k s)
    (hard : ¬ Budget f 0 (cap n (2 + (n + (n + 1)) * (2 * (n + 1))) q
      (2 * s + (8 * n * n + 4 * n + 6)) d)) :
    Witness n (2 + (n + (n + 1)) * (2 * (n + 1))) q
```
`leaves` comes from `berkowitz_slice'` (`slices_le`: every slice j ≤ n within 2s + 8n² + 4n + 6) and
`major` from `th_budget` (Th_(n+1) on 2n+1 inputs, 2 + (2n+1)·2(n+1) gates). Only "f has a circuit of size
s with any NOT gates" and the monotone hardness remain.

### Axioms (all the same) [Lean]
pseudo, dunne_replace, ceilingStep, ceilingStep_joint, berkowitz_slice, berkowitz_slice', thDel_bank,
kardes_band, bandSize_le, band_le_deletions, deletions_le_band, band2_oneNot, band2_of_slices,
majorityDrop_of_circuit: [propext, Classical.choice, Quot.sound].

## 4. Target 2: the two-layer cost as an all-deletions cost
Notation: F_w = band f a w; AD+(G) for a family G = the least t with `MBudget n n G t`;
AD+(a, f) := AD+(deletions f a 1), the monotone multi-output cost of the n functions
x ↦ band f a 1 (x with x_i := 0).

(I) The inequality [Lean: `band_le_deletions` at w = 1], f monotone with `Budget f k s`:
    C+(band f a 2) ≤ 2 s + AD+(a, f) + 2 n (a + 2) + 4.
So c = 2, T(n) = 2n(a+2) + 4. More generally with any jointly computed family of pseudo-complements in
place of the deletions (`ceilingStep_joint`), and at every width w (`band_le_deletions`).

(II) A converse with explicit loss n [Lean: `deletions_le_band` at w = 1], any f:
    AD+(a, f) ≤ 2 + n (C+(band f a 2) + 2n(a+1) + 3),
from F_1 = F_2 ∨ Th_(a+1) (`band_or_th`): one copy of a circuit for F_2 and of Th_(a+1) per deletion. So
C+(F_2) and AD+(a, f) agree up to a factor n and additive terms 2s + O(na) and O(n²a). The direct bound
AD+(a, f) ≤ n·C+(F_1) + 2 [by hand: one copy per i with input i read as constant false], with
C+(F_1) ≤ 2s + O(na) from L2, is what makes Kardes's factor n.

(III) Is there a converse without the factor n? [by hand] I cannot prove one, and I do not expect it to
follow from the ceiling argument, for three reasons.
1. The ceiling step needs only some family in the windows W_i = [F_2|x_i=0, F_2|x_i=1], and the windows are
   wide. Without loss h_i does not depend on x_i; with r = |x without x_i| and y = x with x_i := 0, h_i must
   be 0 for r ≤ a-2, in [0, f(y+e_i)] for r = a-1, in [f(y), f(y+e_i)] for r = a, in [f(y), 1] for
   r = a+1, and 1 for r ≥ a+2. Kardes's family (deletions of the lower slice) takes the low end at r = a,
   the insertions of the upper slice take the high end; anything in between also works. A cheap F_2 says
   nothing directly about any one of these families: going from F_2 to n deletions is a one-to-many step.
2. Reduction: AD+(F_1) ≤ AD+(F_2) + AD+(Th_(a+1)) + n (from F_1 = F_2 ∨ Th_(a+1)) and AD+(Th_k) = O(nk)
   (`thDel_bank` pattern). So a loss-free converse would follow from a monotone all-deletions bound
   AD+(G) = O(C+(G)) + poly(n) for G = F_2, a Boolean, monotone analogue of Baur-Strassen. For read-once
   monotone formulas of size L such a bound holds, AD+ ≤ 5L + 2 [by hand]: compute top-down, for every node
   v, R_v(0) and R_v(1), the root value with v forced to 0 or 1 (R_root(c) = c; for a child u of v = AND(u,u'):
   R_u(0) = R_v(0), R_u(1) = R_v(0) ∨ (val(u') ∧ R_v(1)); for v = OR(u,u'): R_u(0) = R_v(0) ∨ (val(u') ∧
   R_v(1)), R_u(1) = R_v(1)), all monotone since R_v is monotone in c; then G(x with x_i := 0) = R_leaf_i(0).
   It breaks as soon as a variable is read twice or a gate has fan-out two, since x_i := 0 then changes
   several leaves at once (the non-linearity noted in 348 NOTES 6d).
3. The multi-output form of Berkowitz's theorem does not apply to the deletions. Slices at one level a of
   any functions g_1..g_m share the pseudo-complements Th_a(x with x_j := 0) (`slice_lo`, `slice_hi` do not
   depend on f), so their slices cost 2·(joint circuit size) + O(m + na) together [by hand; the multi-output
form of `dunne_replace` is not formalized]. The n deletions of F_1 are the
   level-a slices of the restrictions f|x_i=0 counted without x_i, and a single family of pseudo-complements
   for all of them need not exist [computed, scripts/common_pc_check.py]: for f = x_2, n = 3, a = 1 there is no
   h_1 (and no h_3) with H_i|x_j=0 ≤ h_j ≤ H_i|x_j=1 for all outputs H_i, i ≠ j; among all monotone f and all a
   this happens for 9 of 80 pairs at n = 3 and 186 of 840 at n = 4. So even a cheap general circuit for all n
   deletions of f would not give a cheap monotone circuit for them by this route.
A counterexample to the loss-free converse would need a multi-output monotone lower bound of order
n·C+(F_2) for the n deletions while F_2 itself is cheap; I have none. Status: converse with loss n proved;
loss-free converse open to me, reduced to a monotone all-deletions question for the band itself.

## 5. Target 3: exact sizes at tiny n [computed; calibration only]
Tool: scripts/deletions_exact.py (own SAT encoding, CaDiCaL 1.9.5 through pysat from the pnp-tools venv; gates
AND(a,b), OR(a,b), NOT(a) on earlier wires; size = number of gates; an output may be any wire (an input
included) or a constant at no cost. Against the hub's wire convention (`wireValue`: a missing wire reads false)
constant false is free there too, constant true costs one gate (AND []), so a hub size can exceed the table
value by at most the number of constant-true outputs (none here: every f is monotone, non-constant, so
f(0) = 0 and no deletion is constant true); every SAT answer decoded and re-evaluated on all rows; a solver
UNSAT is a complete search, not a certificate; symmetry breaking: every gate is an output or is read later).
Jobs: scripts/jobs.txt; runner scripts/run_all.sh (via fate, 28 in parallel); results probe/out/*.json; table
probe/table.md (scripts/table.py). Intended cap per instance: 600 s general, 300 s monotone (see below).
Time used: 12:11-12:42, within the plan's 45 min.
Family. n = 4: the 20 permutation classes of monotone functions that depend on all 4 variables (my
enumeration: 17 are linear threshold classes, 3 are not; the plan's "20 threshold-type and symmetric
functions" matches this count; the 4 symmetric ones Th_1..Th_4 are among them). n = 5: the ten functions of
348's probe (adjc5, pair5, mix5, rnd5_0..rnd5_6), regenerated with 348's seed and generator; truth tables
checked equal to 348's results. C(f) = general size of f, AD(f) = general multi-output size of the n deletions
f|x_i=0; C+, AD+ the same without NOT. Only exact values appear as numbers; otherwise [lo, hi].

| f | n | table | minimal true sets | C(f) | AD(f) | C+(f) | AD+(f) |
|---|---|---|---|---|---|---|---|
| m4_00_ltf | 4 | 8000 | 1234 | 3 | 0 | 3 | 0 |
| m4_01_ltf | 4 | 8880 | 123 124 | 3 | 3 | 3 | 3 |
| m4_02_ltf | 4 | a880 | 123 124 134 | 5 | 5 | 5 | 5 |
| m4_03_ltf | 4 | a888 | 12 134 | 3 | 3 | 3 | 3 |
| m4_04_ltf | 4 | aaa8 | 12 13 14 | 3 | 6 | 3 | 6 |
| m4_05_ltf | 4 | e880 | 123 124 134 234 | 7 | 6 | 7 | 6 |
| m4_06_ltf | 4 | e888 | 12 134 234 | 5 | 4 | 5 | 4 |
| m4_07_ltf | 4 | e8a8 | 12 13 234 | 5 | 5 | 5 | 5 |
| m4_08_ltf | 4 | eaa8 | 12 13 14 234 | 6 | 8 | 6 | 8 |
| m4_09_ltf | 4 | eaaa | 1 234 | 3 | 2 | 3 | 2 |
| m4_10_nonltf | 4 | eac0 | 23 14 | 3 | 2 | 3 | 2 |
| m4_11_nonltf | 4 | eac8 | 12 23 14 | 4 | 5 | 4 | 5 |
| m4_12_ltf | 4 | eae8 | 12 13 23 14 | 5 | 8 | 5 | 8 |
| m4_13_nonltf | 4 | eee0 | 13 23 14 24 | 3 | 6 | 3 | 6 |
| m4_14_ltf | 4 | eee8 | 12 13 23 14 24 | 5 | 9 | 5 | 9 |
| m4_15_ltf | 4 | eeea | 1 23 24 | 3 | 5 | 3 | 5 |
| m4_16_ltf | 4 | fee8 | 12 13 23 14 24 34 | 7 | [11,12] | 7 | [11,12] |
| m4_17_ltf | 4 | feea | 1 23 24 34 | 5 | 8 | 5 | 8 |
| m4_18_ltf | 4 | feee | 1 2 34 | 3 | 4 | 3 | 4 |
| m4_19_ltf | 4 | fffe | 1 2 3 4 | 3 | 6 | 3 | 6 |
| adjc5 | 5 | ffeaf8c8 | 12 23 34 15 45 | 7 | [12,13] | 7 | [12,13] |
| pair5 | 5 | f888f888 | 12 34 | 3 | 3 | 3 | 3 |
| mix5 | 5 | ffaaf080 | 123 34 15 45 | 5 | 10 | 5 | 10 |
| rnd5_0 | 5 | ecece8e0 | 13 23 124 25 | 6 | 10 | 6 | 10 |
| rnd5_1 | 5 | ff00ee00 | 14 24 45 | 3 | 7 | 3 | 7 |
| rnd5_2 | 5 | eeccaa80 | 123 14 25 | 5 | 7 | 5 | 7 |
| rnd5_3 | 5 | fef0cc00 | 24 35 145 | 5 | 7 | 5 | 7 |
| rnd5_4 | 5 | aaa0aaa0 | 13 14 | 2 | 3 | 2 | 3 |
| rnd5_5 | 5 | fe00fe00 | 14 24 34 | 3 | 7 | 3 | 7 |
| rnd5_6 | 5 | fec0fac0 | 23 14 34 245 | 6 | 10 | 6 | 10 |

Rows with [lo, hi]: the ascending search refuted every size below lo and was stopped by the outer timeout
(900 s) while solving size lo; the solver interrupt meant to enforce the per-run cap did not fire with
CaDiCaL in pysat, so the caps above acted only between sizes. hi comes from a second, descending run
(scripts/run_hi.sh, probe/out_hi/, decoded and re-checked circuits), which was also stopped by its outer
timeout (800 s) at the next size down. m4_16 is Th_2 on 4 bits; its deletions are the four 3-bit majorities.

Reading: at these sizes NOT gates never help (C = C+ and AD = AD+ wherever both are exact), and AD/C is at
most 7/3 among the exact rows (rnd5_1, rnd5_5), below the factor n of the copy bound. These are values at
n = 4, 5 only; small n cannot decide the asymptotic question (whether AD+ can be superlinear in C+, or the
band cost superpolynomial in w), and nothing here is evidence either way.

## 6. What is consolidation and what is new
- L1, L2, L3 are known mathematics [cited: Jukna's note "Monotone simulations of negations" (Dunne's Lemma 1
  and ceiling Lemma 2, Remarks 1-2, Berkowitz via Theorem 10.1 of the book); Kardes arXiv 2612.00464 Lemma
  5.1]. New here: the Lean statements and proofs in hub types (Budget / band / FiniteGateBank), with explicit
  constants, and the push-down of NOT gates that sit anywhere.
- Possibly new as stated (not checked against literature): the converse with loss n (II) is trivial; the
  "no shared pseudo-complement family for the deletions" observation (III.3) and the read-once AD+ bound
  (III.2) are small remarks of mine, not claimed as new results.
