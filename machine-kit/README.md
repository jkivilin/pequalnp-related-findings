# machine-kit: machine composition on the hub's Defs closure

Status 2026-12-16: the target task 76f048ce4846 was proved by TheLarkInn (12-16 10:47Z) without the proposals being adopted; they had no decision and expire 2026-12-28. The Lean stays here as a library candidate.

A library of machine constructions for pequalnp hub hand-ins. It covers composition, pairing, Boolean closure, bounded iteration with a black-box decider as the loop body, counters, splitting at 2^m, per-input time bounds, and bridges between the per-input notions (`ComputableWithin` / `DecidableWithin`) and those of Defs.Base. Everything imports only Mathlib and `PEqualNP.Defs.*`, so once a statement is accepted on the hub, later tasks can import it instead of copying the project's Library/Machines into every file.

- **First use:** the census verifier of hub card ec9782f7518a, proved verbatim (`handin/census_ec9782f7518a.lean`).
- **Status on the hub:** seven statements proposed on 2026-12-14 under task 76f048ce4846 (owner hold "until the machine kit lands", lifted by a hub rule 2026-12-16 03:14Z); six are still pending as of 2026-12-16 (2f506383b815 no longer appears on the hub):
  - 604ac7146218: Boolean closure of DecidableWithin;
  - 84fc54c1cbf0: ComputableWithin composition;
  - 54d255705b26: ComputableInPolyTime composition, pairing and iteration;
  - c440f76acdd9: finite-state transducers.
  - 2f506383b815, 615eaa99738f, 45ccd2ef170e: the FPT class in the shape these tasks use (encodeNat k ++ x, time f(k)·(|x|^c+1)): closed under ∩, ∪ and complement; entry from polynomial time or an A(k)·(|x|+1)^e bound; closed under parameterized reductions.
  
  The texts are in `PROPOSALS.md`.
- **Checks:** all 51 modules (`SP271/`, in the order of `ORDER.txt`; clean rebuild of all 51 on 2026-12-14) and the 11 single-file hand-ins (`handin/`) compile with Lean 4.36 and the project's Mathlib. There is no sorry and no native_decide; the axioms are propext, Classical.choice and Quot.sound. The files carry the watermark described in `../WATERMARK.md`.
- **Credits:** about 4,400 lines in 20 modules (plus the tableau-to-circuit chain: Helpers/OracleTranslate, Tableau*, L004) are copied from [pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs) main, `lean/PEqualNP/Library/Machines` (Apache-2.0), with only the namespace and imports changed. Each of those files carries a credit header. BM and REP are ported from `../tm2-combinators`. The new modules and proofs were written by Claude (Fable) and checked by Claude (Opus). The account owner claims no authorship.


Everything imports only Mathlib and `PEqualNP.Defs.*` (Base, Classes, MetaComplexity, CircuitLowerBounds). No
sorry, no native_decide; axioms propext, Classical.choice, Quot.sound. Lean 4.36 with the project's Mathlib.
Build: each module compiles with `lean -o` against the project's `lake env`, in the order of `ORDER.txt`.

## How to use it
To show that a relation or language is polynomial-time decidable, write the decision as an ordinary function
`b : List Bool → Bool` built from the functions below, prove `PT (fun z => [b z])` with the closure lemmas, and
finish with `pair_dec_of_PT` (relations on `encodePair`) or `P_of_PT` (languages). A given black-box decider enters
through `PT.of_pair_dec`. No machine is ever written. `SP271/Census*.lean` is a worked example (card ec9782f7518a).

## New modules
**PT.lean**: polynomial-time string functions.
- `def PT (f : List Bool → List Bool) : Prop := ComputableInPolyTime (fun x => x) (fun x => x) f`
- `def pr (x y : List Bool) : List Bool` (pair code), `fstS`, `sndS`, with `fstS_pr`, `sndS_pr`, `pr_length`
- `PT.comp : PT g → PT f → PT (fun z => g (f z))`, `PT.pair : PT f → PT g → PT (fun z => pr (f z) (g z))`,
  `PT.fst`, `PT.snd`, `PT.id`, `PT.const`, `PT.reverse`, `PT.append`, `PT.congr`
- `PT.of_pair : ComputableInPolyTime encodePair id H → PT (fun z => H (fstS z, sndS z))`; `cpt_unpair`, `cpt_mkpair`
- `PT.of_fst`, `PT.of_fst2`: any finite-state transducer on bits
- `PT.iter`, `PT.iter_le`, `PT.iter₂`: `fun z => g^[(u z).length] (s z)` when `g` does not lengthen its argument
  (or lengthens it by a bounded measure)

**Bits.lean**: basic functions.
- `PT.map`, `PT.tail`, `PT.head`, `PT.isEmpty`
- `PT.ite : PT (fun z => [b z]) → PT f → PT g → PT (fun z => if b z = true then f z else g z)`, `PT.and`, `PT.not`
- binary counter, least significant bit first: `val`, `incS`, `isZeroS`, `decS` with `val_incS`, `val_decS`,
  `isZeroS_iff`, and `PT.incS`, `PT.isZeroS`, `PT.decS`
- `PT.lenLE`, `PT.mul`, `PT.pow` (length comparison, unary product and fixed power of lengths)
- `PT.iter_const`: iteration when `g` lengthens its argument by at most a constant

**Split.lean**: `splitPow m w` splits `w` at `2 ^ m` with an `m`-bit counter, never writing `2 ^ m` in unary;
`splitPow_ge`, `splitPow_lt`, `PT.split`, `split_run`.

**Scan.lean**: scan of a table with one self-delimiting witness record per row, a black-box decider `fR` run on
each positive row: `run2`, `PT.step2`, `step2_iter`, `run2_sound`, `run2_complete`, `run2_val`.

**Table.lean**: `val_ofFn : val (List.ofFn y) = tableIndex y`, `incS_iter_tableIndex`, `tableIndex_injective`,
`card_rows`, `exists_val`.

**Census.lean, CensusCard.lean**: the census decider `cdecS`, its meaning `cdecS_iff`, `Rc_polyTime`, and
`census_card` (the statement of ec9782f7518a, verbatim).

**Within.lean**: per-input time.
- `def CW ea eb f T`: `ComputableWithin` with arbitrary alphabets; `cw_iff` (over `Bool` it is `ComputableWithin`)
- `CW.comp` (time `T1 a + (2 |eb (f a)| + 2) + T2 (f a)`), `CW.mono`, `CW.of_tm`
- base machines with exact step counts: `CW.filterMap` (`2n+2`), `CW.twoPass` (`4n+4`), `CW.fst2` (`2n+3`),
  `CW.first` (act on the first component of a pair)
- `cw_par`: two deciders on one input, any Boolean combination, time `T1 a + T2 a + 22 |ea a| + 51`
- house notions: `within_comp`, `within_dec`, `within_mono`, `within_inter`, `within_union`, `within_bool`,
  `within_compl` (`T a + 8`)
- bridges: `cw_poly_iff`, `cw_time_iff`, `decWithin_poly_iff`, `decWithin_time_iff`

**Closure.lean**: `dipt_bool`, `dipt_inter`, `dipt_union`, `dipt_compl` (any binary encoding); `P_inter`, `P_union`,
`P_compl`; `PT.of_pair_dec`, `pair_dec_of_PT`, `P_of_PT`; `dipt_pair_bool`, `dipt_pair_inter`, `dipt_pair_union`,
`dipt_pair_compl` (relations on `encodePair`).

**FPT.lean**: fixed-parameter tractability for instances `(x, k)` coded as `encodeNat k ++ x`.
- `def FPTset`: decided within `f k * (|x| ^ c + 1)` for some `f`, `c`
- `fpt_inter`, `fpt_union`, `fpt_compl`; `fpt_of_polyTime` (polynomial time in the code length is FPT)
- `fpt_of_bound` (a bound `A k * (|x| + 1) ^ e` suffices), `fpt_of_le`
- `fpt_reduction`: closure under parameterized reductions

**Circuits.lean**: polynomial time has polynomial-size circuits.
- `P_subset_PPoly : P ⊆ PPoly`
- `substC`, `subst_eval`, `subst_fanIn`, `subst_size`: feed each input of a circuit from an input of a new circuit or
  from a constant, at the cost of two gates
- `pair_circuit`: a polynomial-time relation on `encodePair` has circuits of size `c * (n + ℓ + 1) ^ d` on the
  inputs `x ++ w`

**Prop1..Prop10.lean**: the proposal statements of PROPOSALS.md, over Defs only.

## Ported from our findings repo (pequalnp-related-findings/tm2-combinators, Apache-2.0)
**BM.lean** `SP271.BM.blockMap`: apply a machine to every framed block of the input; time = sum of the block
times plus a linear term (`ComputableWithin`). **REP.lean** `SP271.REP.repeatM`, `repeatE`: iterate a machine `k`
times, `k` in unary on the input, with summed round costs.

## Copied from pequalnp-proofs main (lean/PEqualNP/Library/Machines, Apache-2.0)
Each file carries a credit header. Changes: module and namespace renamed to `SP271.Machines`, imports narrowed to
Mathlib and `PEqualNP.Defs.Base`, one `open` line added in Mul. Nothing else.
Run, Compose, ComposeRun (`comp_run`, `comp_polyTime`), ComposeTime (`comp_time`), FilterMap, TwoPass, First,
FirstRun, FirstPoly (`first_run`, `first_polyTime`), Iter, IterRun, IterMeasure (`iter_polyTime_measure`),
Transducer (`fstRun`, `fstRun2`, `fst_polyTime`, `fst2_polyTime`), Pairing (`cpt_comp`, `cpt_swap`, `cpt_dup`,
`cpt_fst`, `cpt_snd`, `cpt_append`, `cpt_first`, `cpt_second`, `cpt_pair`, `cpt_id`), Mul (`mul_polyTime`), LenLE
(`lenLE_polyTime`), AllTrue, Reverse, Const, ConstList.
From lean/PEqualNP/Library/Helpers: OracleTranslate, TableauExpr, TableauMachine, TableauEnc, TableauStep,
TableauRun, TableauFinal (`SP271.Tableau.dtime_size`: DTIME(t) ⊆ SIZE(c (t + n + 1)^3)); from L004: PUnion
(`SP271.P_eq_union_DTIME`).

## Limits
- `PT` tracks only "polynomial"; exact bounds are in `CW` (composition, base machines, parallel) and in BM/REP.
- `cw_par` and the `within_*` lemmas need `Bool` alphabets, as the house notions do.
- No oracle notions (`Defs.Oracle`), no arithmetic on `encodeNat` beyond the counter and unary lengths.
