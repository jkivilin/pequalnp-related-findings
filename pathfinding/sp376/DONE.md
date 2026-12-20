# SP376 done (interim delivery): the 4-input AND/OR/NOT library

Start 2026-12-19 16:57:13 UTC, this delivery 2026-12-20 07:27:59 UTC (times from date). Planner and executor: Fable.
Status: 3,965 of 3,984 classes exact (plus the two constants); 17 classes open with proven
ranges; the tail keeps running and the file will be upgraded in an addendum.

## What was done
A new exact method: SAT over AND-inverter graphs with a per-node AND/OR choice and a count
of NOT gates (NOTES section 1 has the equivalence lemma, by hand). For each class, totals
S = 1, 2, ... and every split (N nodes, S - N NOTs); exact = every smaller total refuted and
an S-gate circuit found and re-evaluated. All 3,984 classes from scratch.

## Results [computed, tools/merge_check.out: ALL OK]
- Exact classes per size: 0: 1 (the four projections), 1: 3, 2: 8, 3: 24, 4: 57, 5: 92, 6: 257, 7: 376, 8: 669,
  9: 929, 10: 860, 11: 582, 12: 101, 13: 6. Tables: 65,424 exact of 65,536.
- Parity of four inputs: 12 gates. Largest exact size so far 13. The maximum over all
  tables is NOT known yet: at least 13; the 17 open classes have ranges listed in NOTES 4
  (lower 10-12, upper 13-17, loose).
- Cross-check with the old library (another encoding): 13,563 tables agree, 0 differ.
- Laws |C(f) - C(not f)| <= 1 and one-input negation: 0 violations. 613 classes solved by
  two runs: no disagreement. Every circuit (exact, renamed, range) re-evaluated.
- Library: out/lib4.json, all 65,536 tables: {"size": s or null, "lower", "upper", "gates"};
  for open tables "gates" is the upper-bound circuit. Constants: size null with
  "constant": true (outside the library; 2 gates as x AND NOT x).

## Time and the cap, plainly
- Kept exact records: 142.0 core-hours. Per class by size (mean / max seconds): 10: 35 /
  273; 11: 194 / 1,573; 12: 1,459 / 6,641; 13: 35,757 / 42,475. The measured maximum for
  one class is 42,475 s = 11.8 hours of one core, and the open classes have run longer.
- My plan's "about 21 core-hours, under 2 hours" was wrong by a factor of about 7 and
  more; it came from an 8-class sample.
- The 2-hour cap per call does NOT fire in runs A and B: PySAT cannot interrupt CaDiCaL
  (NotImplementedError, probe/solvers.out). It DOES fire in run C (MapleChrono), which
  therefore recorded 7 classes as unknown at total 12; those records are used only as lower
  bounds. "No class hit the cap" in A and B is not evidence about running times.
- Runs: A (12 workers, ascending), B (10, descending, added after 59 min), C (8,
  MapleChrono, middle outward, added at 3,410 classes; stopped at this delivery as pure
  duplication). A and B continue on the 17 open classes; 5 of those are held by both, and
  when a worker finishes it moves on to classes already solved by the other run. I did
  not restart them, because that would discard up to 12 hours of work per class.

## Files
PLAN.md, PROGRESS.md, NOTES.md, DONE.md; tools/lib4aig.py (runs A, B), tools/lib4aig_m.py
(run C), tools/merge_check.py (+ .out), tools/check_lib.py (first checker, superseded by
merge_check.py, not run); out/lib4aig.jsonl, out/lib4aig_b.jsonl, out/lib4aig_c.jsonl,
out/lib4.json; probe/ (encoder probes, solver comparisons).

## Limits
- Solver answers are trusted (no proof logging). The lemma and the symmetry rules are by
  hand and not reviewed yet.
- 17 classes are ranges, not values; their bounds are loose.
- Sizes count NOT gates, fan-in 2, AND/OR/NOT; one optimal circuit per class, not all.
- The 300-table probe cross-check lost its result line; the full comparison replaces it.

## After the review (Opus high: no correctness bug found)
- Scope of the cross-checks stated (NOTES 4b): the old library is another encoding but the
  same solver, 800 classes, sizes up to 11; run C (MapleChrono) is a second solver on 551
  exact classes up to size 12 (30 of size 12), all matching A/B; the reviewer's gate-list
  SAT reproduced sizes 2-8 completely and a sample of 9-10. Every size-13 value, most
  size-12 values and all range lower bounds rest on one encoding, one solver, no proofs.
- Constants are now null with a flag in out/lib4.json and in merge_check.py.
- Plan check 3 (monotone tables need no NOT) dropped as not a valid law; plan check 5
  (gate-list reruns at S - 1 for parity and the six size-13 classes) moved to the addendum.
- NOTES: termination argument for the colex rule added; the sixth size-13 class is 6310.
- lib4aig.py docstring and the plan's "21 core-hours" wording corrected (docstring only;
  the running processes are unaffected).
- Since the interim delivery two classes finished: 59798 (12 gates) and 39655 (13 gates).
  State of out/lib4.json and tools/merge_check.out now: 3,967 exact classes (12: 102,
  13: 7), 15 open (87 tables), ALL OK. The lists in the sections above are the interim
  state.
