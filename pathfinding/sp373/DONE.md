# SP373 done: check of the eth claim in anthropics/formal-math

Start 2026-12-19 16:02:14 UTC, end 2026-12-19 16:17:34 UTC (PROGRESS.md; times from date). Planner and executor: Fable.
Reading only (user's direct permission, 2026-12-19): nothing built, no Lean server, nothing
from the repository executed. No gap or mismatch was found, so nothing was flagged.

## Answers (NOTES.md; quotes with file and line)
Q1 Stated: paper Theorem 1 (one algorithm, #k-SAT in 2^(O(min{k^2 n loglog n/sqrt(log n),
   km/sqrt(log m)}))), Theorem 2 (for every delta an algorithm, #3-SAT in O(2^(delta n))),
   word RAM, deterministic. Lean: ETHIsFalse = not (0 < s 3) with s_3 an infimum over delta of
   "one machine, one constant c, floor(c 2^(delta n)) steps on Mathlib's multi-stack machines
   with finite alphabets"; MainTheorem = one machine, one constant (audited in 311).
Q2 The repository's MainResults.lean has the same code as the copy audited in 311/312
   [computed]. ETHIsFalse is s_3 = 0 in the standard sense, and refutes the randomized form
   too [by hand]. No vacuity [by hand]: the machine must halt in exactly the halted
   configuration with the answer and all other stacks empty; a non-halting machine, an empty
   input or an infinite work alphabet cannot satisfy it; delta = 0 is impossible.
   Verification rests on: the trusted statement files, Lean's kernel, leanchecker, Comparator
   with nanoda, as claimed by the authors. Our part: static scan [computed]: 1052 files,
   152,420 lines, sorry only at Challenge.lean:13 and :17, no axiom, native_decide, unsafe,
   implemented_by, extern, opaque, csimp, macros, #eval; 5 local notations, 4 attribute lines.
   Kernel acceptance was NOT reproduced by us.
Q3 Key idea and a 14-row step table (NOTES Q3). Followed by hand and found correct:
   Definitions 1-4, Lemma 2, Lemma 1, Proposition 3, the proof of Theorem 2 with its
   arithmetic. Verified by own script (tools/check_identity.py, ALL OK): the eight-square
   identity at 4096 settings, the two factorizations, ranks 8/64, Lemma 2(a) at t = 2 on
   200,000 points, the recurrence for three levels. Cited and not re-proved: the
   Sparsification Lemma. Statements only: Theorems A-D, Corollary 11 (the Main Theorem's
   rate), Appendix C (a proof sketch by the paper's own words). Not read: Appendices F-H.
Q4 Directions: P = NP ==> ETH false; ETH false =/=> P = NP. Proposed status line and the list
   of places (PATHFINDING lines 10 and 221; my memory note check-hypothesis-status, which I
   update myself) are in NOTES Q4, with a PATHFINDING 5c paragraph.

## Files
PLAN.md, PROGRESS.md, NOTES.md, DONE.md, texts/note.txt (1960 bytes, ASCII), paper_eth.txt
(pdftotext of the repository's paper.pdf), tools/scan.py and scan.out, tools/check_identity.py
and check_identity.out. PLAN-gluing-not-run.md is the plan of the project that was not run.
src/ and SOURCE.md are the coordinator's.

## Limits
- One AI reading. "Followed by hand" means I read each line of the printed proofs of sections
  3-6 and re-did the inequalities; it is not a formal check and I may have missed something.
- No build: the claim that Lean's kernel accepts the 152,420 lines is the authors'. A text
  scan cannot establish it and can miss tricks that leave no keyword.
- The Main Theorem's rate (appendices A, B, D) was not followed; Appendix C is a sketch in
  the paper.
- The Sparsification Lemma was taken from the literature as cited.
- The first run of my check script hung on K_l for l up to 12 (integers with astronomically
  many digits); fixed to three levels, with the remaining levels argued by hand.
- pdftotext only; formulas written as I read them.

## Next
374: the vp-vnp folder, same method, own plan.

- After the review: the Q2 reason "an infinite work alphabet" was wrong (Finite Gamma is redundant: push takes sigma -> Gamma with sigma finite), and the script checks of (18) and Lemma 2(a) are not independent evidence. See NOTES section 9.
