# Side project 359: done

THIS IS A FORMAL REDUCTION CONDITIONAL ON AN UNVERIFIED IMPORTED BOUND, NOT A LOWER BOUND.

The hypothesis is display (49) of Zhou, arXiv 2611.38525v3, p. 143. Zhou attributes it to the OpenAI
manuscript "The matrix multiplication exponent is nine fourths", Theorem 2.2. The circuit consequence
(Zhou's Theorem 7.17) is credited there to Weis. Nobody here has checked (49). Every statement below
reads "if (49) holds".

## Status

- T1-T4 and the optional T5 are fully proved.
- No `sorry`, no `native_decide`, no `axiom` declarations.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for all 30 audited theorems
  (logs/Axioms.log, and logs/SP359All.log for the single-file build).
- Every file compiles with no errors and no warnings.

## Final statement

```lean
-- Distinct.lean
def Nw (w : ℕ) : ℕ := 2 * w * 2 ^ w
def word (w : ℕ) (x : Fin (Nw w) → Bool) (j : Fin (2 ^ w)) : Fin (2 * w) → Bool :=
  fun b => x ⟨2 * w * j + b, _⟩
def D (w : ℕ) (x : Fin (Nw w) → Bool) : Bool := decide (Function.Injective (word w x))
def wOf (N : ℕ) : ℕ := Nat.findGreatest (fun w => Nw w ≤ N) N
def PaddedLD : Language Bool := {x | D (wOf x.length) (fun i => x.getD i false) = true}

def Hyp49At (η : ℝ) (w0 : ℕ) : Prop :=
  0 < η ∧ ∀ w : ℕ, w0 ≤ w → ∀ v : ℕ, VolLE (D w) v → (Nw w : ℝ) * (w : ℝ) ^ η < v
def Hyp49 : Prop := ∃ η : ℝ, ∃ w0 : ℕ, Hyp49At η w0

theorem main (h49 : Hyp49) (c : ℕ) : PaddedLD ∉ SIZE (fun n => c * n)
```

`SIZE` is the hub's `PEqualNP.CircuitLowerBounds.SIZE`: AND/OR/NOT gates, at most two inputs each,
size at most s n, deciding L at every length n. Hyp49 is an explicit argument of `main`, not an
axiom or a section variable. `#check @SP359.main` prints:

```
SP359.main : SP359.Hyp49 → ∀ (c : ℕ), SP359.PaddedLD ∉ PEqualNP.CircuitLowerBounds.SIZE fun n => c * n
```

## Hyp49 next to (49)

Zhou p. 143:

> For an integer w ≥ 1, let D_w be the indicator that a list of 2^w words, each of length 2w bits,
> has no repeated word, and put N_w = 2w 2^w. Over the binary field there is a constant η > 0 such
> that for every sufficiently large w,
>
>     vol_F2(T_{D_w}) > N_w w^η.        (49)

Lean: `Hyp49 := ∃ η w0, 0 < η ∧ ∀ w ≥ w0, ∀ v, VolLE (D w) v → N_w * w^η < v`.

- `VolLE f v` says there is an exact trivalent F_2 network for T_f of volume ≤ v.
- So "every network has volume > N_w w^η" is vol_F2(T_{D_w}) > N_w w^η: strict, the same direction,
  with +∞ for no network.
- `hyp49At_iff_floor` shows it equals the plan's form `¬ VolLE (D w) ⌊N_w w^η⌋`.

Layout. The paper leaves the bit order open. Here word j sits at bits 2w·j .. 2w·j+2w−1. Hyp49 is
"(49) in this layout". `volLE_layout` and `hyp49At_layout` prove that every layout gives the same
statement, because volume is invariant under permuting inputs (`VolLE.perm`).

## Proved theorems

### T1: Lemma 7.15 on the hub type

Network.lean, `lemma_7_15`:

```lean
theorem lemma_7_15 {K : Type} [CommSemiring K] (C : Circuit) (n : ℕ)
    (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ net : Net K (Fin n), net.WF ∧ net.Trivalent ∧
      (∀ x, net.value x = if C.eval (List.ofFn x) = true then 1 else 0) ∧
      net.volume ≤ 9 * C.size + 2 * n + 4
```

- It holds for any `GateOp` and all hub conventions: missing wires read false, the output may be
  out of range, inputs may repeat, gates may have 0 or 1 inputs, gates may be dead. No
  counterexample under hub conventions.
- `volLE_of_circuit'` gives the 357 constant, 10s+3n+5.
- `volLE_of_fanInTwo` gives the bound for hub `FanInTwo` circuits.

### T2

```lean
theorem no_small_circuit {n} (f) (v) (hv : ¬ VolLE f v) (C) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hf : ∀ x, C.eval (List.ofFn x) = f x) : v < 9 * C.size + 2 * n + 4 ∧ v < 10 * C.size + 3 * n + 5
```

### T3: padding

```lean
theorem padding (N) (C : Circuit) (hC : C.Decides PaddedLD N) (w) (hw : wOf N = w) :
    (padCircuit C (Nw w) N).size = C.size ∧
      ∀ y : Fin (Nw w) → Bool, (padCircuit C (Nw w) N).eval (List.ofFn y) = D w y
```

- The size is kept exactly. The padded circuit has the same gates and operations. Only wire
  indices change, through `padMap`.
- An ignored input is sent to an index that does not exist while the gates run, so it reads false.
- The number of inputs per gate is unchanged (`padCircuit_fanIn`, `padCircuit_ops`).

### T4

```lean
theorem main (h49 : Hyp49) (c : ℕ) : PaddedLD ∉ SIZE (fun n => c * n)
theorem main_of_lin (h : Hyp49Lin) (c : ℕ) : PaddedLD ∉ SIZE (fun n => c * n)
theorem hyp49Lin_of_hyp49 (h : Hyp49) : Hyp49Lin
  -- Hyp49Lin := ∀ c, ∃ w0, ∀ w ≥ w0, ∀ v, VolLE (D w) v → c * Nw w < v
theorem main_all_lengths (h49 : Hyp49) (c : ℕ) : ∃ N0, ∀ N ≥ N0, ∀ C : Circuit,
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) → C.Decides PaddedLD N → c * N < C.size
theorem main_quant (η w0) (h49 : Hyp49At η w0) (N) (hN : w0 ≤ wOf N) (C)
    (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (hdec : C.Decides PaddedLD N) :
    Nw (wOf N) * (wOf N) ^ η < 9 * C.size + 2 * Nw (wOf N) + 4 ∧
      Nw (wOf N) * (wOf N) ^ η < 10 * C.size + 3 * N + 5
theorem main_quant' (η w0) (h49 : Hyp49At η w0) (N) (hN : Nw w0 ≤ N) (C) (hC) (hdec) :
    (Nw (wOf N) * (wOf N) ^ η - 3 * N - 5) / 10 < C.size
```

The `main_quant` statements are over ℝ.

### D6: lengths below N_1 = 4

wOf N = 0 there, and D_0 is true, so every string is in the language (`short_mem_PaddedLD`). This is
the paper's "define arbitrarily", made explicit.

### T5 (Parity.lean)

```lean
def parityOf (C : Circuit) (n r : ℕ) (x : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter (fun y : Fin r → Bool => C.eval (List.ofFn (Fin.append x y)) = true)).card)
theorem volLE_parity (C) (n r) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    VolLE (parityOf C n r) (9 * C.size + 2 * n + 3 * r + 4)
theorem parity_of_volLE {n} (f) (v) (h : VolLE f v) : ∃ (C : Circuit) (r : ℕ),
    (∀ g ∈ C.gates, g.op ∈ {and, or, not} ∧ g.inputs.length ≤ 2) ∧ r ≤ v ∧ C.size ≤ 37 * v + 1 ∧
    ∀ x, f x = parityOf C n r x
theorem parity_bound_of_hyp49 (η w0) (h49 : Hyp49At η w0) (w) (hw : w0 ≤ w) (C) (r) (hC)
    (hD : ∀ x, D w x = parityOf C (Nw w) r x) : Nw w * w ^ η < 9 * C.size + 2 * Nw w + 3 * r + 4
```

### Checks

- `andCircuit_net`: T1's network for a one-gate AND is AND on all four inputs.
- `twoTerms_zmod2` and `twoTerms_nat`: one internal wire, two nonzero terms. The value is 0 in ZMod 2
  and 2 in ℕ.
- `D_one`, by `decide`: D_1 is true iff the two 2-bit words differ. `D_one_not_const` also holds.
- Non-vacuity:
  - `volLE_D`: VolLE (D w) (45·2^{N_w} + 2N_w + 4).
  - `volLE_every`: every function has a network.
  - `volLE_D_ge`: volume ≥ N_w, from the exterior count.
  - So Hyp49 is not vacuous in form, and no empty type makes it trivial.
- Brute-force `#eval` of the literal network sum (Sanity.lean, logs/Sanity.log) matches
  `Circuit.eval` in 9 cases. They cover the hub conventions.

## What the reviewer must check

1. `Net`, `Net.WF`, `Net.Trivalent`, `Net.value`, `Net.volume` and `Represents` against Zhou
   Definitions 7.13 and 7.14. The argument is in NOTES.md, section D1-D2: positions, pairing, the
   exterior order, loops, parallel wires, disconnected networks, arity 0.
2. `Hyp49` against the quoted (49): η > 0, "sufficiently large w", strict ">", N_w = 2w·2^w, 2^w
   words of 2w bits, over F_2. Also that D_w is "no repeated word" (`Function.Injective` of `word`).
3. That `PaddedLD` is the language of Theorem 7.17's proof: largest w with N_w ≤ N, the first N_w
   bits, the rest ignored.
4. That `main` mentions `Hyp49` as an explicit hypothesis. There is no axiom (logs/Axioms.log).
5. That the conclusion uses the hub's own `SIZE` from `PEqualNP.Defs.CircuitLowerBounds`. Nothing is
   redefined; the files import the hub modules read-only.
6. That (49) itself is imported and unverified. Nothing here supports it.

## Files and hashes

All files are in /home/jussi/sources/pequalnp/side-project359_workdir/.

| file | sha256 |
|---|---|
| lean/Network.lean | c249f129d5214121687ae994ce864eee624d2105c4b90384d43b55f61cc17c0b |
| lean/Distinct.lean | 7e6a3e285b07fd6821e6b09ef4888d361e3161c257b653f54548e6d85160a969 |
| lean/Parity.lean | 57aca9d862e1901c952ebdec264d783dbc252273feeed85263ce3192846f2879 |
| lean/Axioms.lean | a0d91802d4290ef71d5cacbca84ec2fe73e283166b0a670f0b6cf1bf314b8c82 |
| lean/Sanity.lean | b01c975c388e14f7bd2ade01905f1d6e1148353b0c3d6e791d7f04e54b7abd42 |
| lean/SP359All.lean | 519f0b0eae4b20d9e9919966c1f6b61d0a5a102d55533a272bbe81c45d5ad9a8 |

- Compile logs: logs/{Network,Distinct,Parity,Axioms,Sanity,SP359All}.log. Each records the command,
  the UTC time, exit 0 and the seconds.
- Hashes: logs/sha256.txt.
- Single-file version: lean/SP359All.lean. It concatenates the first four files and compiles with a
  plain `lake env lean` from pequalnp-proofs/lean.
- Other files: NOTES.md, texts/note.txt (1508 bytes, ASCII), PROGRESS.md.

Toolchain: Lean v4.36.0 with the Mathlib of pequalnp-proofs/lean. Imports: Mathlib,
PEqualNP.Defs.CircuitLowerBounds, PEqualNP.Defs.MetaComplexity and
PEqualNP.MetaComplexity.Helpers.Shannon.

## Measured time

- Start: 2026-12-18T12:25:30Z (14:25 local).
- End: 2026-12-18T13:10:00Z.
- Wall time: about 45 minutes, from executor start to this file. It includes reading, the T1
  construction, T2-T5, checks and documents. One context compaction happened in between.

## Archive note (coordinator, 2026-12-18)
- Archived: lean/SP359All.lean (the single-file version, watermarked, recompiled exit 0; sha256 in lean/SHA256SUMS). The split files (Network, Distinct, Parity, Axioms, Sanity) stay in the workdir; SP359All contains all of them.
- Not posted: no hub card asks for it, and a conditional result on an unverified outside claim is easy to misread as a lower bound.
