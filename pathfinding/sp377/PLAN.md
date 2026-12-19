# SP377 plan (labelled moonshot): is there a lower-bound argument that provably fails with small fan-in oracle gates?

Written 2026-12-19 17:23:09 UTC by Fable (planner; executor by the budget rule). Expected outcome: no proof of
anything new; a map with exact citations and one worked toy. No overclaim.

## Before planning (done)
- PATHFINDING section 1 and 8; 346 D3 (the hub's gate elimination fails as a statement at
  fan-in 3); 370 (uniform magnification); 375 (the 2026 device).
- First look at the source of the barrier, Chen-Hirahara-Oliveira-Pich-Rajgopal-Santhanam,
  ECCC TR19-168 (in hand, side-project346_workdir/papers/tr19-168/t.txt). It already answers
  the literal question with yes, in the authors' words: "we identify one specific lower
  bound related to HM frontier D which is both above the magnification threshold and
  provably non-localizable, cf. Theorem 49" (t.txt 522-523), and Theorem 49 (t.txt ~1862):
  a language in E not in GapAND-Formula[N^(3-eps)] but in O-Formula[N^2] with oracles of
  fan-in N^o(1); also a remark that the n^(1+c^-d) wire bound for parity in TC0_d "cannot be
  extended to circuits containing a certain number of oracles of fan-in n^eps" (514-519).
  So the project is not "find one" but "say exactly what the known ones are, why they do not
  reach a frontier, and what is missing"; the authors pose that as open (t.txt 588-591).

## Questions
Q1 Definitions, quoted: "localizes" / "localization" (CHOPRS Section 1.3, Theorem 47 and the
   HM frontier format: items 1-4), which oracle model (fan-in, number of oracle gates, one
   oracle or many, how gates are counted).
Q2 The map. For each family: does it localize, in which model, with which loss; [cited] from
   CHOPRS or the original paper, else [by hand] with the failing or surviving step named:
   random restrictions and shrinkage (formulas, AC0); Nechiporuk; the approximation method
   (monotone; AC0[p] Razborov-Smolensky); communication and Karchmer-Wigderson games; gate
   elimination (346 D3); polynomial and sign-rank/discrepancy methods; Williams' algorithmic
   method; uniform diagonalization and indirect diagonalization (370); counting; the 2026
   compress-then-diagonalize device (375, both forms).
Q3 The non-localizing ones: CHOPRS Theorem 49 (read the proof: which step uses the absence
   of oracles) and the TC0 parity remark (read the cited statements only as far as in hand;
   fetch Allender-Koucky and Chen-Tell only if the remark cannot be stated exactly without
   them; papers only). For each: what it proves, why it is not at a frontier.
Q4 Gate elimination as a quantitative case [by hand + computed from 346]: with fan-in-l
   oracle gates the parity bound drops from n - 1 to ceil((n-1)/(l-1)) (346), so the bound
   does not survive unchanged but survives with loss l. State precisely whether that counts
   as "localizes" under Q1's definition, and compare with the oracle-circuit upper bounds
   that the magnification theorems give (the thresholds in hand: MMW, CHOPRS frontiers).
Q5 Toy attempt: the simplest self-contained argument where a bound provably holds without
   oracles and provably fails with them, with the non-local step isolated. Candidates: the
   CHOPRS Theorem 49 mechanism in miniature (hard function on log N bits composed so that
   one oracle gate computes it); gate elimination at fan-in 2 against fan-in 3. Lean only if
   the toy is small and exact (346 already has step_needs_fanin_two).
Q6 One page: what a technique must do to reach a magnification threshold. Directions:
   threshold-meeting bound for the frontier problem ==> the separation (one-way); the frontier
   problem has small oracle circuits (cited), so a technique whose bound extends to them
   cannot give it (contrapositive stated); non-localizing is necessary, not sufficient.

## Rules
Papers only; sources in hand first (CHOPRS, MMW, OPS/OS in 346's papers, 329 MAP, 346 D1/D3,
370, 375). Every statement about a paper with file and line. Labels [cited] / [by hand] /
[computed] / [mem]; [mem] items are flagged as not read. ETH-false and VP != VNP never
premises. Hub text <= 2000 B, measured.

## Stop conditions
Negative or "known, with these limits" is the expected end. If the toy gives a clean exact
statement, a Lean file of at most a few hundred lines; otherwise none.
