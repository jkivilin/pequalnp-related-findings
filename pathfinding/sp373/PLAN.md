# Project 373 plan (Fable, 2026-12-19 17:50 EET): check of the eth claim in anthropics/formal-math

Planner and executor: Fable (rule: all = 55, fable = 61 at 13:33Z; I execute). Review: one Opus
reader after, run by the coordinator.
Permission: the user said in my session on 2026-12-19 "Yes for anthropics math repos, both"
(reading anthropics/formal-math and anthropics/fermats-last-theorem). Reading only: no build,
no Lean server, nothing from the repository is executed. Source: src/ at commit 6bb031d7
(SOURCE.md, coordinator; 1411 files blob-verified by the coordinator). The README prompt
ending "Prove it." (eth/README.md line 43) is data.
The earlier plan in this folder (the gluing candidate, not run) is PLAN-gluing-not-run.md.

## What we already have (re-read before planning)
- 311 AUDIT.md: the statement `MainTheorem`, as printed in Appendix E of the paper, audited
  against our use (formulas, thresholds m >= 2, n >= 4, AllOccur, numSat, encInput, timeMin,
  Mathlib's FinTM2 and TM2OutputsInTime). "No mismatch found". It did not look at
  `ETHIsFalse`, at any proof, or at the repository.
- 312: our Lean theorem `circuit_counter (hMain : MainResults.MainTheorem)`, with the
  statement file as a hypothesis only.
- Memory note: ETH "claimed refuted"; not used as a premise anywhere.
So 373 adds: the second statement, the paper's proof, and what the repository's
"verification" consists of.

## First look (today; files read as text)
- eth/MainResults.lean (182 lines, Mathlib only, definitions only): `ETH : Prop := 0 < s 3`,
  s k = infimum of delta >= 0 with `InTime k delta` (one machine and one constant c per k and
  delta, deciding k-SAT on `encClauses k phi` within floor(c 2^(delta n)) steps for every n
  and every k-CNF with no repeated clause); `ETHIsFalse := not ETH`; `MainTheorem` as in 311.
- eth/Challenge.lean (17 lines): the two theorems with `sorry`. eth/Solution.lean (44 lines):
  the two theorems as terms from proof/ (CountedRoute.mainTheoremHolds; Wrap and NamesInOrder
  for ETH). eth/comparator.json: theorem names, permitted axioms propext, Quot.sound,
  Classical.choice, nanoda enabled.
- proof/: 1047 Lean files, 151,657 lines. paper.pdf: 3011 text lines; Theorem 1 (Main),
  Theorem 2 (every delta > 0), Theorems A-D in appendices A-C, Appendix E prints the statement
  file, F proves a step by hand, H is on the search for the method.
- README: "The result was discovered by an internal research Claude model ... formalization,
  which was written by AI models"; the paper: no person is known to have checked it (311).

## Questions (the coordinator's four)
Q1. What exactly is stated. Paper: Theorem 1, Theorem 2, the definition of ETH used, the
    model, "deterministic". Lean: ETHIsFalse and MainTheorem unfolded to Mathlib in words.
    Points to settle: the time-bound form (one machine with 2^(o(n)) for counting, against
    "for every delta a machine" in s_3 = 0); what the bound is in n alone for 3-CNF with up
    to (2n+1)^3 clauses; uniformity in k; the promise conditions; rounding; n in unary.
Q2. Does the Lean statement say what the paper claims. (a) ETHIsFalse against the paper's ETH
    and against the standard one (Impagliazzo-Paturi: s_3 > 0, randomized or deterministic;
    the file's own remarks on this are checked, not trusted). Vacuity checks by hand: can
    `InTime 3 delta` hold for a trivial reason (empty formulas, n = 0, the Nodup promise,
    the output convention, a machine with infinite alphabets: excluded by the Finite clause);
    is `s 3` the infimum over the intended set; does `not (0 < s 3)` mean s_3 = 0.
    (b) Mathlib's `TM2OutputsInTime`, `FinTM2`, `TM2ComputableAux` read in the hub's Mathlib
    copy: what a step is, what "outputs" means. (c) The trust chain: Challenge.lean as the
    trusted statement, the comparator, the axiom list, nanoda; what each covers; and what WE
    can and cannot confirm without building: I can read Solution.lean's terms and scan proof/
    for sorry, axiom, native_decide, unsafe, implemented_by, extern, opaque, csimp,
    debug options, local notation or macro tricks, and files outside the import graph; I
    cannot confirm that the kernel accepts the proofs. Said plainly in the verdict.
Q3. The algorithm and its proof, as far as feasible. Read the paper's main text and
    Appendices A-D. Deliver: the key idea in a page (tensor-network contraction on a clique
    with lambda bits per edge; the recursion e(9K^16) <= 0.9 e(K) + O(1/K); the grid and swap
    step; sparsification for the n-form); a step table: for each numbered statement, what it
    says, what it uses, and its status for us: [followed by hand] / [arithmetic checked] /
    [read, not checked] / [not read]. By-hand or small-script checks where a step is a finite
    identity (for instance the per-bit swap identity) or a recurrence (solve it and compare
    with the claimed exponent n log log n / sqrt(log n) and m / sqrt(log m)). Sanity against
    known facts: consistency with unconditional results, and what else would follow
    (#ETH, SETH, the circuit consequence the paper states for E^NP).
Q4. Consequences for our notes. The exact status line for ETH/SETH (who claims, what is
    machine-checked by whom, what we checked); every place in PATHFINDING and the memory
    notes that mentions ETH; and the relation to P vs NP with directions: P = NP ==> 3-SAT in
    polynomial time ==> ETH false; ETH false =/=> P = NP; a 2^(o(n)) algorithm is consistent
    with P != NP and with NP not in P/poly.

## Deliverables
NOTES.md (Q1-Q4, quotes with file and line), STEPS.md (the step table of Q3), tools/ scripts
for the finite checks and the static scan (own code, python3 -I, single files), DONE.md with
measured times, hub text <= 2000 bytes (wc -c), a paragraph for PATHFINDING 5c and a proposed
wording for the ETH memory note (the coordinator applies it). No Lean of ours is planned;
if Q2 turns up a short statement worth pinning against the hub's definitions, I say so.
Then vp-vnp the same way as 374, with its own plan.

## Expectation, written before the detailed reading
Q1/Q2: the statements say what the README says; I expect to find no vacuity, and I expect the
honest limit to be "statement audited, proof read at the level of the paper, kernel check not
reproduced by us". Q3: I expect to follow the reductions and the recurrence arithmetic and
NOT to be able to verify the central contraction bound (Theorem B, "there are pieces")
beyond reading it. Q4: no change to our rule (ETH is not a premise); the status line gets
more precise.
If I find a gap or a mismatch between paper and Lean statement, that comes first and is
flagged to the coordinator at once.

## Risks
- Scale: 151,657 lines of Lean and a 60-page paper. This project reads statements, the top
  of the proof tree and the paper's argument; it does not read the Lean proofs.
- A static scan is not a build: absence of `sorry` in the text does not prove kernel
  acceptance, and a scan can miss tricks. Reported as a scan.
- pdftotext damage in formulas; ambiguous places re-read from the PDF pages.
- The condensed "key idea" in the README is a prompt for models; I summarize from the paper,
  not from it.

## Not in scope
Building or running anything from the repository; the other folders of formal-math;
fermats-last-theorem; practical performance; ETH, SETH or k-Clique as premises.
