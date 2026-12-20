# SP376 plan: the 4-input AND/OR/NOT library by SAT over AND-inverter graphs

Written 2026-12-19 17:22:02 UTC by Fable (planner and executor). Feasibility below is measured, not estimated.

## Question
Exact size (fan-in 2, AND/OR/NOT, NOT gates counted) and one optimal circuit for all 65,536
4-input tables (3,984 input-permutation classes). State before: 800 classes in
pnp-tools/out/lib4/lib4.json from satopt's gate-list encoding; paused as too slow.

## Method (exact, with sharing)
Not a closure over tables (not exact, as the coordinator notes). A change of encoding:
an AND/OR/NOT circuit is an AND-inverter graph plus a choice, per node, of building it as an
AND gate (positive value) or as an OR gate (negated value, De Morgan); a wire needed in its
other polarity costs one NOT. Size = N nodes + NOT gates.
Lemma [by hand, in NOTES when done]: min size = min over N of (N + least number of NOTs of
an N-node graph for the table). Both directions: a circuit gives such a graph by merging
each NOT into its wire (a wire and its NOT are the two polarities of one node; double NOTs
are never needed); a graph gives a circuit by the decoder in the tool.
SAT: N nodes, fan-in pairs one-hot, two edge polarity bits, an AND/OR bit per node, "needed
polarity" bits per wire, a counter on NOTs. Symmetry breaking: all nodes used; adjacent
independent nodes in colex order (Knuth's rule; sound by swapping adjacent nodes).
Search: totals S = 1, 2, ...; for each S all splits (N, S - N). S is reported exact only when
every split of every smaller total was refuted and the decoded S-gate circuit re-evaluates
to the table. The solver is trusted (CaDiCaL 1.9.5 through PySAT; no proof logging in the
main run; proof logging for chosen hub rows is a possible follow-up, not in this plan).

## Measured feasibility (probe/, single thread, under fate)
- Three stored size-11 tables (390, 7715, 28950): 79.5 s, 54.2 s, 89.3 s; sizes equal the
  stored 11.
- Eight random classes among the 3,184 open ones (seed 5): sizes 11, 9, 10, 8, 5, 9, 8, 7 in
  79.9, 3.4, 63.1, 1.5, 0.0, 3.3, 0.4, 0.2 s. Mean 19 s. So the open classes are not hard in
  this encoding; at that mean the whole library would be about 21 core-hours (an extrapolation from 8 classes,
  not a measurement; it turned out about 7 times too low), under 2 h on 12
  processes. The tail is unknown: parity (27030) was still running when this was written.
- A variant forbidding nodes equal to an earlier wire or its complement was slower (the
  first table did not finish in 540 s against 79.5 s) and is dropped.
- Cross-check of the probe against 300 stored tables: started, see PROGRESS.

## Run
tools/lib4aig.py (self-contained), all 3,984 classes from scratch (not resumed from the old
file, so that the 800 old classes are an independent cross-check of the new encoding):
fate run --mem 8G --name lib4 -- nice python3 -I tools/lib4aig.py out/lib4aig.jsonl --procs 12
--cap 7200. Launched 2026-12-19 17:22:02 UTC. A class whose call hits the 2 h cap is recorded as unknown with the
split that timed out, and reported, not guessed.

## Checks (planned as tools/check_lib.py; done by tools/merge_check.py, see DONE)
1. Every circuit re-evaluated on 16 rows; gate count equals the size; wires read earlier ones.
2. All 800 old classes: same size as lib4.json (different encoding).
3. Consistency laws over all 65,536 tables: |C(f) - C(not f)| <= 1; negating one input
   changes C by at most 1; C is constant on a permutation class by construction; monotone
   tables need no NOT (size equals the N found with 0 NOTs).
4. Histogram of sizes, the maximum and its classes; parity's value.
5. A second run of the 20 slowest classes with the old gate-list encoding at S - 1 only if
   it finishes within a cap (it may not; then said so).

## Deliverables
out/lib4.json in lib4.py's format for all 65,536 tables (so existing users can load it),
NOTES.md (lemma, encoding, results), DONE.md, hub text (<= 2000 B). The coordinator decides
about replacing pnp-tools/out/lib4/lib4.json; I do not write there.

## Limits stated in advance
Solver trust without proofs; the lemma is by hand; permutation classes only (no negation
symmetry, since NOT is counted); constants left out as in lib4.py.
