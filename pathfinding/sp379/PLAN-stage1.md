# SP379 stage 1 plan: experiments at the boundary (lane B), small truth tables

Written 2026-12-19 23:07:02 UTC by Fable (planner; executor by the budget rule). Starts after 376 is merged and
checked. Expected: data only. Small n says nothing asymptotic; every output will say so.

## What can and cannot be exact (stated before any run)
MCSP_n[s] is the function on N = 2^n bits: "the truth table has a circuit of size <= s".
Its own complexity is that of an N-input function.
- N = 4 (n = 2): a 4-input function; its exact AND/OR/NOT size is a lookup in the 376 library.
- N = 8 (n = 3): an 8-input function, 256 rows. Exact SAT synthesis is realistic only while
  the answer stays small (376: 4 inputs, 12 gates took minutes to hours). I expect exact
  values only for the extreme s (near constant functions) and for oracle-gate circuits;
  elsewhere bounds: SAT upper bounds, UNSAT lower bounds as far as they finish.
- N = 16 (n = 4): 65,536 rows. Exact AND/OR/NOT sizes are out of reach by any method I
  know. Feasible, perhaps: circuits of FEW arbitrary gates of fan-in l (the oracle model),
  by counterexample-guided SAT (rows added on demand). To be probed, not promised.
- N = 32, 64: only if the N = 16 probe shows a method that scales; I do not expect it.
So "exact sizes of MCSP[s] at 16, 32, 64 bits" in the ordinary basis is not obtainable; the
plan measures what is.

## Definitions fixed for the stage
- Inner measure (defines MCSP): AND/OR/NOT, fan-in 2, NOT counted, the 376 library for
  n = 4; a 3-input library by the same tool for n = 3 (256 tables, seconds); n = 2 by hand
  check against the library. Variant: full binary basis sizes if cheap (not in stage 1
  unless the first results ask for it).
- Outer models, for the N-input function MCSP_n[s]:
  M0 AND/OR/NOT circuits (376 encoding, NI = N);
  M_l circuits whose gates are arbitrary functions of fan-in at most l, each gate counted
     once ("oracle gates", any function, different gates may differ; CHOPRS use one oracle
     language, which at fixed n is the same thing up to selector bits, as in 346 D3);
  M_{2+l} AND/OR/NOT circuits plus at most q gates of fan-in l (the mixed model that the
     magnification proofs give), for q = 1, 2.
- "Saving of an oracle of fan-in l" = size in M0 minus size in M_{2+l} (or bounds on it).

## Steps
B1 (N = 8). Tables of MCSP_3[s] for every s between the least and the largest 3-input
   size. For each: exact or bounded size in M0; exact size in M_3 and M_4; M_{2+3}, M_{2+4}
   with q = 1, 2. Also parity_8 and a random 8-input function of the same weight as
   controls, so that "what an oracle saves on MCSP" can be compared with "what it saves on
   anything" (346: parity drops from n - 1 to (n-1)/(l-1)).
B2 (N = 16, probe). MCSP_4[s] from the 376 library for s = 0..12: number of YES tables per
   s (free), then counterexample-guided SAT for M_l, l = 4, 5, 6, with a cap; report what
   finishes. No M0 attempt beyond lower/upper bounds that come for free (e.g. the number of
   variables the function depends on).
B3 Write-up: tables, the controls, and a paragraph on what, if anything, distinguishes
   MCSP from the controls at these sizes.

## Feasibility: measured first
Before the runs, one probe per model on MCSP_3[s] for the middle s, single thread, under
fate; the plan's step list is cut to what the probe supports, and the numbers go into
PROGRESS.md before the batch starts. No estimate is given here.

## Rules
fate run --mem N --name sp379 -- nice ...; exact claims only with UNSAT at size - 1 and a
re-evaluated circuit on all rows; bounds labelled as bounds; solver trusted (no proofs);
self-contained scripts; python3 -I. The cap of 376's tool did not fire (PySAT cannot
interrupt CaDiCaL): here caps are enforced by running each call in a child process that is
killed on timeout.

## Later stages (not planned in detail now)
Stage 2: lane C, Lean statements (frontier D lower bound, threshold, D1_O) in the hub's
definitions style, compile only; they need definitions of GapAND-formulas and oracle
formulas that the hub does not have (to be checked first). Stage 3: lane A, table of
thresholds with citations and one sharpening attempt. A review after each stage.
