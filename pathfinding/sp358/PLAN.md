# 358: plan (Fable, 2026-12-18 11:48). Weight bands of monotone functions: the known upper bounds in hub types

Executor: Opus xhigh, about 4 h. Papers only; no third-party code. Lean: no sorry, no native_decide,
standard axioms; compile with
  export PATH="$HOME/.elan/bin:$PATH"; cd ~/sources/pequalnp/pequalnp-proofs/lean; nice lake env lean FILE
(files live in side-project358_workdir/lean/, never in the hub tree). Heavy runs:
fate run --mem 10G --name sp358 -- nice CMD. Python: python3 -I, or the pnp-tools venv for pysat.
Write NOTES.md, PROGRESS.md (times from date), DONE.md. Post nothing.

## Correction to the proposal this project came from
I proposed "is band cost <= max slice cost a theorem; finish the n = 6 data". Re-reading project 348
(side-project348_workdir/DONE.md, "Probe"; NOTES.md 4, 6b, 6d) shows that this is the wrong question:
- the n = 5 data (band <= dearer slice in 30 of 30) was already judged uninformative there: slice cost is
  dominated by the two weight thresholds, and wider bands need cheaper thresholds;
- the real question is the cost of band f a w against the GENERAL circuit size s of f, as a function of
  w: known between 2^(w^(1/2 - o(1))) and n^(w+O(1)) (s+1) (hub question, text in
  side-project348_workdir/texts/2e45c5225a30.txt). Small n cannot decide it.
So no "more n = 6 data" here. The target is what is provable and checkable now.

## Read first
- side-project348_workdir/NOTES.md sections 4, 6b, 6d, 6e and DONE.md; papers/jukna_ceilings.txt there
  (Dunne's Lemma 1, Lemma 2, Remarks 1-2) and Kardes arXiv 2612.00464, Lemma 5.1 with its proof.
- Hub threads, read-only, from ~/sources/pequalnp: ./og2/ogx show e9c0d8248a4f --all --json and
  ./og2/ogx show 2e45c5225a30 --all --json. Note anything answered since 17 Dec.
- Hub library (read-only), pequalnp-proofs/lean/PEqualNP/Library/: NotProfileWeightBand.lean (weight, band,
  band_mono, splitValue, maj, majorityDrop), NotProfileGuard.lean, NotProfileComposition.lean,
  NotProfileFirstDrop.lean (the types Rule n and Budget D k s: find their definitions and say in NOTES
  exactly what "Budget D k s" means: which gates, which fan-in, how NOT gates and size are counted),
  Helpers/OrderedThresholdBank, Helpers/MarkedInversionRank, L3397-L3406. Record which of the statements
  below already exist. If one exists, build on it and do not redo it.

## Target 1 (main): the width-1 and width-w upper bounds in Lean, in hub types
State and prove, using the hub's Rule, band, weight and its circuit-with-NOT-count type:
(L1) Pseudo-complement lemma (Dunne; Jukna's note Lemma 1), the direction needed: if f is monotone and h_i
     satisfies f|x_i=0 <= h_i <= f|x_i=1 pointwise, then replacing the literal NOT x_i by h_i in a
     circuit for f whose NOT gates are all on inputs still computes f. If the hub type has NOT gates
     anywhere, first state the push-down to inputs (size at most doubles) or restrict to input negations
     and say so.
(L2) Width 1 (Berkowitz's slice theorem), with NO size cap on n or s: for every Rule n f with a circuit of
     size s (any number of NOT gates), band f a 1 has a NOT-free circuit of size at most c1*s + T(n),
     where T(n) is the size of the threshold bank used (use OrderedThresholdBank if it fits; otherwise
     take the bank as a hypothesis with its size as a parameter and say so). Give c1 and T explicitly.
     Note band f a 1 does not need f monotone on the slice; check whether the hub's band needs hf.
(L3) Width w (Kardes Lemma 5.1): band f a w has a NOT-free circuit of size at most n^w * (c*s + T(n)) or
     the exact recurrence the proof gives; state the recurrence S(w) <= n*S(w-1) + ... as the theorem
     if the closed form is awkward.
Order: L2 first (it is the statement the hub question cites only from the literature), then L1 as its
tool, then L3. A complete L2 alone is success. Each theorem: exact statement in NOTES.md, axioms printed
with #print axioms, file compiles.
If the hub's circuit type makes L2 too long (more than about 600 lines): prove it for an abstract
"straight-line program over AND/OR with input literals" defined in the file, and state precisely the
bridge lemma to the hub type that remains.

## Target 2 (by hand, 60 minutes at most): the two-layer cost as an all-deletions cost
Jukna's Remark 1 says the factor n at width 2 can be replaced by the monotone cost of computing the n
restrictions of the ceiling together. Write this as an exact inequality in the notation above:
  C+(band f a 2) <= c*s + T(n) + AD+(a, f), with AD+ defined precisely,
and then examine the converse honestly: does a cheap two-layer band give cheap all-deletions for the
slice? Either prove a converse with explicit loss, or give the reason it is not expected (other
pseudo-complements than the ceiling's restrictions). No literature claims from memory; label [by hand].

## Target 3 (computed, optional, 45 minutes at most): exact all-deletions cost at tiny n
For each monotone f in a FIXED family at n = 4 and n = 5 (all 20 monotone threshold-type and symmetric
functions at n = 4 that depend on all variables; at n = 5 the ten functions of 348's probe, names in
side-project348_workdir/probe/jobs.py), compute by SAT the exact size of a smallest AND/OR/NOT fan-in-2
multi-output circuit for (f|x_1=0, ..., f|x_n=0) and the exact size of f. Reuse the encoding idea of
348's probe/monoexact.py in a new self-contained script (no imports from other project directories).
Per-instance cap 10 minutes; a value enters the table only if the next smaller size is refuted; anything
else is recorded as [lo, hi]. This table is for calibration only: NOTES must say that small n cannot
decide the asymptotic question, as 348 found.

## Success, failure, inconclusive
Success: L2 compiled in hub types (or with a precisely stated bridge), with explicit constants.
More: L1, L3; Target 2's inequality written out with a proved or refuted converse.
Failure worth reporting: a hub definition that makes L2 false or awkward as stated (for example if band
with w = 1 is not the slice function of the literature at the boundary weights): give the counterexample.
Inconclusive: partial Lean with the remaining goals listed.

## Stop conditions
- No claim beyond what is proved or computed; computed statements name the family.
- No statement about the asymptotic thin-interpolation question except the known bounds, with sources.
- Do not use ETH, SETH or k-Clique hypotheses as premises.
- If a theorem equivalent to L2 or L3 is found in the hub library, stop that item and report the name.
- 4 h in total; Target 1 has priority.

## Deliverables
NOTES.md; lean/*.lean; scripts/ (one self-contained file if Target 3 runs); DONE.md with the exact Lean
statements, axioms, constants, and what is consolidation of known results (all of L1-L3 are known
mathematics: say so; the contribution is the formal statement in hub types). texts/note.txt, at most
2000 bytes by wc -c, ASCII, first line "Scope: ...", for the thread of 2e45c5225a30: the "Known" upper
bounds now as Lean statements, credited to Berkowitz, Dunne and Kardes.
