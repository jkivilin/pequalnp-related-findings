# 356: plan (Fable, 2026-12-18 05:57). Symmetry of information under the oracle reading

Executor: Opus xhigh, 2 h, papers only. Write NOTES.md, PROGRESS.md (times from date), DONE.md, and
texts/note.txt only if there is a result. Post nothing. Labels [cited] / [by hand] / [mem] on every claim.

## My estimate first
A repaired lemma "with constants", checked line by line, in 2 h: below 20 percent. HKLO24 Lemma 36's proof
is three dense pages and both papers give their own versions only as sketches. So the target is smaller:
a SKETCH-LEVEL decision for each of the two proofs, at the level of project 355's rows 1b / 2a:
either a repaired chain of statements with the one new step argued, or the obstruction stated as a precise
mismatch of measures. I put that at about 50 percent for the first target below and 60 percent for a
clean obstruction on the second. Polynomials stay unnamed ("some polynomial").

## Read first (30 min at most)
- side-project355_workdir/NOTES.md, sections 1c and 2b; side-project355_workdir/REVIEW.md.
- HKLO24 (side-project355_workdir/papers/lipics_CCC2024_29/): Lemma 36 and its proof, p. 29:38-29:41,
  especially (34), Claim 40 and (39); and Lemma 38.
- TR26-253 (side-project347_workdir/papers/eccc_TR26-253.txt): Lemmas 3.14-3.16, Claim 3.17 (p. 27-29),
  and the definitions of Gap-MINpKT^O and "Gap-MINpKT^PH in prBPP" (Section 1 / 2; quote them exactly:
  is it "for every O in PH" and is the oracle of the measure adaptive?).
- HLO TR25-203 (side-project354_workdir/papers/eccc_TR25-203/): Lemmas 48-52, p. 36-37.

## What fails, in one line (from 355)
Symmetry of information is proved by a distinguisher that accepts strings of low complexity in the
measure mu that the hypothesis is about (oracle-free K for HLO; pK^{PH} for TR26-253). Under the oracle
reading, the lemma feeding it gives a bound in the measure "mu plus the oracle O", and O's YES side says
nothing about strings that are simple only relative to O.

## Target A (first, most promising): TR26-253 Lemma 3.13 by a level shift
Idea [Fable, by hand, not checked]: there the hypothesis covers the measure pK^{t,O0} for EVERY O0 in PH.
Take the oracle of the reading to be a language O that agrees with Gap-MINpKT^{O0} on its promise AND lies
in PH (the exact problem MINpKT^{O0} is in prAM^{O0} by Lemma 3.3, so some promise-consistent language in
PH should exist; check this, it is the first thing that can fail: a promise problem in prAM need not
contain a consistent language in the same class, but a consistent language in a higher level of PH
suffices). Then a description that queries O is a description with a PH oracle O1 one or two levels up,
and "simple relative to O" is "simple in the measure pK^{O1}", which the hypothesis for O1 again covers,
through a second oracle O' consistent with Gap-MINpKT^{O1}. So the statement to test is a ladder:
  (A1) Lemma 3.16 at level j: for O_j consistent with Gap-MINpKT^{L_j} and in PH,
       pK^{p(t), ||O_j}(z) <= pK^{t, L_j}(z) + log p(t).
  (A2) Lemma 3.15 at level j+1, with the right-hand term pK^{t, L_{j+1}}(x, y) where L_{j+1} can simulate
       O_j: pK^{||O_{j+1}}(y | x) <= pK^{t, L_{j+1}}(x, y) - pK^{||O_{j+1}}(x) + log.
  (A3) Claim 3.17 composed from (A1) and (A2): does the chain close, i.e. is every term on the right
       measured at a level the left side of the previous inequality provides? Track the level of each of
       the four terms in the printed chain on p. 29.
  (A4) What the rest of Lemma 3.14 (Claims 3.18-3.20, Approx-depth) needs from the levels; the induction on
       k already moves through levels of PH, which is encouraging.
Success: (A1)-(A3) stated with levels, the one new step (non-adaptive O-queries simulated inside an
L_{j+1}-oracle program; adaptivity and time overhead named) argued, and the resulting statement written
out: for a tower of promise-consistent oracles O_0, O_1, ..., DistPH is in AvgBPP relative to the tower,
and the circuit form (Gap-MINpKT^PH in prP/poly => DistPH in Avg-P/poly or the correct analogue; say
which notion of average-case non-uniform class is meant and whether this is already immediate from
355 row 2a plus known results: if NP in P/poly follows anyway from Mild-Gap, say what, if anything, the
Gap version adds).
Clean failure: the level at which the ladder does not close, with the inequality that would be needed.

## Target B: HLO Theorems 2-3 (Lemma 52)
Here the measure is nK with no oracle, and MINnKT is in Sigma2^p, so an O-relative description is a
Sigma2-relative one and the hypothesis says nothing about nK^{Sigma2}. Expectation: a clean obstruction.
Test in this order (30 min in total):
  (B1) 355's idea (ii): run HKLO24's Lemma 36 argument directly with pnK in (34) and (39) and the
       coMINnKT heuristic as distinguisher, so that Lemma 51 is not needed. Does Claim 40's use of
       "Item 1 of B" hold for strings that are simple in the nondeterministic sense? If yes, what
       symmetry-of-information statement results (which measures on each side) and does Lemma 52 follow?
  (B2) If (B1) works, the oracle is average-case (an errorless heuristic for MINnKT); state what the
       reading would give and that it stays average-case.
  (B3) If (B1) fails: state the obstruction as "the proof needs a bound in measure X, the reading provides
       measure Y, and Y <= X is not available because ...". No attempt at an oracle separation.

## Not to do
- No line-by-line constants; no new polynomial bookkeeping.
- No claim that a statement is false: an obstruction to these proofs is not a refutation. Say "this
  proof", as 355 did.
- No hub text unless Target A succeeds or both targets end in clean, precisely stated obstructions; in
  the second case one short note (at most 2000 bytes by wc -c, ASCII, "Scope:" first line) is enough.
- Stop a target after 60 minutes (A) or 30 minutes (B) and record the point reached as "inconclusive".

## Outcomes
Success: Target A's ladder closes at sketch level (a new reading: say what it gives and what it does not).
Clean failure: a named level or measure mismatch for A and for B.
Inconclusive: anything else; record the exact step reached and what was not read.
