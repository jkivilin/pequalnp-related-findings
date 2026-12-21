# SP376 done (interim delivery): the 4-input AND/OR/NOT library

Start 2026-12-19 16:57:13 UTC, this delivery 2026-12-20 07:27:59 UTC (times from date). Planner and executor: Fable.
Status (interim header, 2026-12-20 07:27 UTC): 3,965 of the 3,982 non-constant classes exact
(plus the two constants), 17 open with proven ranges; superseded by the addendum below: all
3,982 exact.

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

## Addendum: the library is complete (2026-12-20 19:02:04 UTC)
Fable (AI model); this addendum is not yet reviewed. Runs A and B were stopped by me after
every class had a size (watcher fired 21:01 local).
- All 3,982 non-constant classes (65,534 tables) now have an EXACT AND/OR/NOT size with NOT
  counted; no open classes, no ranges. [computed] tools/merge_check.py rerun on the three run
  files: ALL OK (exit 0; tools/merge_check.out; the interim output is kept as
  merge_check_interim.out, the interim library as out/lib4_interim.json).
- Maximum size 13, attained by 20 classes (150 tables): 5737, 5739, 5761, 6310, 10646, 10647,
  10654, 26774, 26782, 27031, 27038, 27581, 33128, 34409, 34411, 34537, 38507, 38633, 39655,
  48598. Size 12: 104 classes (1,538 tables), parity among them (12 gates).
- Classes per size 0..13: 1, 3, 8, 24, 57, 92, 257, 376, 669, 929, 860, 582, 104, 20.
- Checks, as before: every circuit re-evaluated with its 24 input renamings; old library 13,563
  tables agree, 0 differ; laws |C(f) - C(not f)| <= 1 and input negation: 0 violations;
  3,096 duplicate records of exact classes agree.
- Cost [measured by the script]: 375.7 core-hours for the kept exact records; slowest class
  34537 at 71,888 s. Size 13 classes average 45,995 s.
- Scope unchanged from the review: the sizes 11-13 rest on ONE encoding and ONE solver
  (CaDiCaL 1.9.5); run C (another solver) covers only classes of size <= 12 it finished.
  Plan check 5 (the reviewer's independent gate-list encoding, tools/gl_review.py, at S - 1
  gates for parity and the 20 size-13 classes, 6 h cap each, 21 processes under fate) was
  started at 2026-12-20 19:02:04 UTC; results in out/check5/. It may not finish within the cap; the outcome will
  be appended here either way.

### Outcome of plan check 5 (2026-12-21 01:02:07 UTC): NO RESULT within the cap
All 21 jobs (parity at 11 gates; the 20 size-13 classes at 12 gates; the reviewer's gate-list
encoding, tools/gl_review.py, CaDiCaL 1.9.5, one process each) ran the full 6 hours and were
stopped by the cap (exit 124 in every out/check5/*.out); none returned SAT or UNSAT. That is
21 x 6 h = 126 process-hours with no information either way. So the scope stands as stated
above ("After the review"): every size-13 value, most size-12 values and the size-11 values
outside the old library rest on one encoding and one solver. Independent encodings: the old
library (gate-list, sizes up to 11, 800 classes) and the reviewer's runs (sizes 2-8 fully, 56
sampled classes of sizes 9-10). Each
output file also carries a harmless Python warning about sys.prefix (the interpreter was
called through a relative path); the jobs did run, as the six-hour run time shows.
A different second check would be needed for the top sizes (another solver on my encoding
with a long cap, or a proof log checked independently); not started.

### Second check by proof logs: parity measured (2026-12-21 01:10:50 UTC); checking NOT done
tools/proof_run.py writes each split's CNF and the DRUP proof CaDiCaL 1.9.5 returns through
PySAT. Parity (table 27030) at total 11, all 11 splits UNSAT [computed, out/proof_parity11.jsonl,
with sha256 of every CNF and proof]: 377.5 s in total, proofs 1.94 GB in total (text DRUP);
the split (9 AND/OR nodes, 2 NOTs) alone took 325.6 s and 1.50 GB, 15.9 million lines.
The proofs are in my scratch directory, unchecked: no checker is installed, and building one
(drat-trim, cake_lpr) is third-party code that waits for the user's yes.
What a checked proof would and would not show: it certifies only that these CNFs are
unsatisfiable. That an unsatisfiable CNF means "no circuit of that size" rests on the encoding
argument (NOTES section 1) and the cross-checks, as before.
Only total 11 was measured; a full certificate for parity also needs totals 1-10.
Scaling [extrapolation, not measured]: the proof grows at about 4.6 MB per solver second on the
largest split (5.1 MB/s overall).
The size-13 classes took 46,000 s on average for all their calls, so about 200 GB of text
proof per class at that rate, and PySAT hands the proof over as an in-memory Python list,
which will not fit. For those classes a standalone solver writing a binary proof to disk
would be needed (again outside code), or a different certificate.

### Parity proofs checked (2026-12-21, coordinator)
drat-trim (github.com/marijnheule/drat-trim at 2e3b2dc0, built in ~/sources/pequalnp/ext/drat-trim;
see pnp-tools APPROACH.md) checked all 11 DRUP proofs of parity (table 27030) at total 11 against
their CNFs, after confirming every CNF and proof sha256 against out/proof_parity11.jsonl: all 11
splits "s VERIFIED" (backward checking; the largest, n9_m2, in 513 s with 4,745,701 of 7,947,460
lemmas in core). Sanity checks first: small valid proofs VERIFIED, a corrupted proof and a SAT
formula NOT VERIFIED. drat-trim is not itself formally verified.
What this certifies: these 11 CNFs are unsatisfiable. That this means "no AND/OR/NOT circuit of
total size exactly 11 computes parity of 4 inputs" rests on the encoding argument (NOTES section 1);
since each split bounds NOTs by at most 11 - N (NOTES section 2), these 11 CNFs already exclude
all totals up to 11 (the 1-10 check below is redundant). The proofs themselves are deleted after this check; their hashes stay in
out/proof_parity11.jsonl.

### Parity totals 1-10 checked (2026-12-21, coordinator)
tools/proof_run.py 27030 T for T = 1..10 (55 splits in all, about 53 s of generation) gave UNSAT on
every split, and drat-trim (same build as above) printed "s VERIFIED" for all 55 DRUP proofs
(out/proof_parity1to10.jsonl with CNF and proof sha256; out/proof_parity1to10_check.txt).
Together with the 11 splits at total 11, every total from 1 to 11 is now covered by checked
UNSAT proofs, so parity of 4 inputs has no AND/OR/NOT circuit of total size at most 11, given
the encoding argument (NOTES section 1); with the size-12 circuit found, its size is 12.
The checker is not formally verified; the proofs are deleted, hashes kept.
