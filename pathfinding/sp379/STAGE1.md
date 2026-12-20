# SP379 stage 1 (lane B): experiments on small truth tables. Result: mostly negative

Start 2026-12-20 09:44:06 UTC, end 2026-12-20 10:39:04 UTC (times from date). Planner and executor: Fable. Written by an AI model;
not reviewed yet. Small n says nothing asymptotic; nothing here bears on any frontier.

## Outcome in three lines
1. Exact circuit sizes of MCSP on 8-bit and 16-bit truth tables are out of reach of exact
   SAT synthesis as I can run it: almost every call at the first interesting size hit its
   cap. What exists is a table of weak proven lower bounds and loose upper bounds.
2. The lower-bound methods used here cannot distinguish ANY of the non-parity functions
   from one another: every non-parity row gets the same bound in each model.
3. The one visible difference is in a constructive upper bound (decision diagrams), for
   the one threshold whose weight matches the single random sample. Upper bounds only.

## Setup (one deviation from PLAN-stage1.md, decided before any run)
One encoder (tools/lut.py): gates are arbitrary functions of bounded fan-in, each gate
counts 1. So the ordinary model and the inner measure are the full binary basis B2 (fan-in
2, any function; projections and constants 0), not AND/OR/NOT. Models for the N-input
function: B2; fan-in 3; fan-in 4; "B2 + q x l" = B2 plus at most q gates of fan-in l. Each
SAT call runs in a child process killed at the cap (this cap does work). Self-test on
known values: tools/selftest.out, ALL OK (parity, majority, mixed model, row-on-demand).
MCSP_3[s]: the 8-input function "the 3-input function with this truth table has B2 size
<= s". Inner sizes [computed]: 0: 5 tables, 1: 33, 2: 114, 3: 80, 4: 24.
MCSP_4[s] (probe): inner measure is the 376 library (AND/OR/NOT, NOT counted, constants
2); for s <= 9 it is fully determined although 15 classes of that library are open.

## N = 8 [computed, out/b1.jsonl; cap 600 s per call, machine oversubscribed]
"k" = exact (UNSAT at k - 1, circuit re-evaluated on all 256 rows); ">= k" = proven lower
bound, the next call hit the cap.
| function (ones) | B2 | fan-in 3 | fan-in 4 | B2+1x3 | B2+1x4 | B2+2x4 |
|---|---|---|---|---|---|---|
| MCSP_3[0] (5) | >= 8 | >= 5 | 4 | >= 7 | >= 6 | >= 5 |
| MCSP_3[1] (38) | >= 8 | >= 5 | >= 4 | >= 7 | >= 6 | >= 5 |
| MCSP_3[2] (152) | >= 8 | >= 5 | >= 4 | >= 7 | >= 6 | >= 5 |
| MCSP_3[3] (232) | >= 8 | >= 5 | >= 4 | >= 7 | >= 6 | >= 5 |
| parity of 8 bits (128) | 7 | 4 | 3 | 6 | 5 | 3 |
| random, 152 ones | >= 8 | >= 5 | >= 4 | >= 7 | >= 6 | >= 5 |
The entries 8, 7 and 6 in the columns B2, B2+1x3 and B2+1x4 come from a read-once test
added after the review (tools/readonce.py, tools/readonce.out, [computed]): with 8
relevant inputs, a circuit of exactly 7 fan-in-2 gates, or 6 gates with one of fan-in 3,
or 5 gates with one of fan-in 4, is a tree in which every input and gate is read once,
and none of the five non-parity functions is such a tree (parity is; a majority-xor
control needs the fan-in-3 gate). The SAT batch alone had given 7, 6, 5 (6 for MCSP_3[1]
in the last of these, by an UNSAT call that agrees with the test).
All functions depend on all 8 inputs, so the input-count bounds are 7, 4, 3 (pure models)
and 6, 5, 3 (mixed). The proven lower bounds exceed them by at most 2, and they are the
same for every non-parity function, so they separate nothing. Parity meets them
exactly: for parity an oracle gate of fan-in l saves exactly l - 2 ordinary gates, the
346 picture. For MCSP and the random control the true values are unknown.
Upper bounds [computed]: SAT with spare gates found one circuit only: MCSP_3[2] with 9
gates of fan-in 4 (out/probe_ub.log; the circuit itself, re-synthesised in 99 s and
re-evaluated, is stored in out/ub9_circuit.log; B2 with 16 or 24 gates, fan-in 3 with 8 or 12, mixed
with 12 all hit a 240 s cap). Decision diagrams over 300 variable orders
(out/dd_upper.json, which now also stores the best variable orders; fan-in 3 / B2): MCSP_3[0] 21 / 29, [1] 37 / 82, [2] 36 / 96, [3]
24 / 51, parity 7 / 21, random control 56 / 148. For parity the true values are 4 / 7, so
these bounds are loose by a factor of about 2 to 3 there.
So for the middle threshold: 5 <= fan-in-3 size <= 36, 4 <= fan-in-4 size <= 9,
8 <= B2 size <= 96. Decision diagrams are loose (2 to 3 times even on parity); better
upper bounds would need heuristic search (our GPU searcher), a possible later lane. What an oracle gate saves on MCSP cannot be read off from ranges this
wide.

## N = 16 probe [computed, out/b2.log; cap 900 s, rows added on demand]
MCSP_4[8] (23,436 ones, depends on all 16 inputs): fan-in 4, 5, 6: the first call (5, 4, 3
gates, the input-count bound) hit the cap each time; nothing proven beyond that bound.
Parity of 16 bits: fan-in 5: 4 gates exact (39 s), fan-in 6: 3 gates exact (613 s), fan-in
4: cap at 5 gates. N = 32, 64 not attempted: nothing here suggests the method scales.

## What this says for the bridge project [by hand]
- Lane B as "exact data at the boundary" does not work at these sizes with exact SAT. It
  could be continued only with a different kind of tool (heuristic search for upper
  bounds, e.g. the GPU searcher; no method for matching lower bounds is in sight), and
  then it would produce upper bounds only.
- The decision-diagram upper bound for MCSP_3[2] (36 at fan-in 3) is below that of the one
  random function of the same weight (56). This compares upper bounds only, against a
  single sample, and only s = 2 has that weight; it suggests, and does not show, that
  MCSP_3[2] is more structured. For s >= 1 the function is invariant under the 48 input
  permutations and negations of the inner function and under complementing the table
  (B2 size is). For s = 0 only under the 6 input permutations: x_i has size 0 but its
  negation has size 1, so MCSP_3[0] is the set {00, FF, AA, CC, F0}.
- My recommendation: close lane B here, with this file as its record, and spend the
  remaining stages on lanes C (statements that compile) and A (threshold table and one
  sharpening attempt).

## Files
PLAN-stage1.md, PROGRESS.md, STAGE1.md; tools/lut.py, selftest.py (+ .out), b1.py, b2.py,
probe_ub.py, dd_upper.py; out/b1.jsonl, b1.log, b1_probe.*, probe_ub.log, dd_upper.json,
b2.jsonl, b2.log.

## Limits
- Caps were measured while 22 other workers (376 tail) held the machine. Contention is
  not the limit, the encoding is: under the same load the reviewer's encoding
  (non-degenerate gates plus a colex gate order) proved MCSP_3[2], B2, 7 gates UNSAT in
  39 s and hit a 300 s cap at 8 gates (reported to me; not my run). A stronger encoding
  buys about one gate; the wall is the gap to the upper bounds. Solver trusted; no proofs.
- The mixed model lets a narrow gate read any two wires and a wide gate any l wires; the
  magnification proofs put oracle gates in particular places, which is not modelled.
- Inner measures differ between N = 8 (B2) and N = 16 (AND/OR/NOT with NOT counted).

## After the review (Opus high)
The reviewer reproduced the inner sizes, the ones-counts, all stored circuits, the 9-gate
circuit and all 12 decision-diagram bounds, and confirmed closing lane B. Changes made:
three lower-bound columns raised by the read-once test (new tool, with controls); the
"does not separate MCSP from random" sentence replaced by what the data supports; the
symmetry claim restricted to s >= 1; the structure remark limited to s = 2, one sample,
upper bounds only; the 9-gate circuit and the best variable orders stored; the self-test
extended by an UNSAT case for the q limit (parity of 7 bits, 4 gates, q = 1 UNSAT, q = 2
SAT; tools/selftest.out ALL OK); the "free machine" sentence replaced.
