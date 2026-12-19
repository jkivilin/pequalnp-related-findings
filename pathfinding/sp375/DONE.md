# SP375 done: the compress-then-diagonalize device, read at source

Start 2026-12-19 16:32:27 UTC, end 2026-12-19 16:37:12 UTC (times from date). Planner and executor: Fable.
Reading only: texts in hand, no fetch, no build, no compute. Written by an AI model; not
reviewed yet. The manuscripts are unrefereed; their theorems are claims, never premises.
Outcome: negative, with a named reason. NOTES.md has every quote with file and line.

## The four answers
1. What is diagonalized against: [cited] a non-uniform device for a universal counting
   function (OpenAI: "clocked universal GapP function"; Anthropic: sums over weighted runs
   of short nondeterministic programs). The diagonal program evaluates the device on its own
   description and adds one: V = 1 + V in F_p or a nonzero ring. Anthropic calls it an
   indirect diagonalization in the sense of Santhanam-Williams and others.
2. What allows compression: [cited] a Poincare-type inequality holding in every price metric
   of the field ("admits ports" / "contracting"), turned by duality into exact tensor
   identities with ring scalars. Neither text says for which fields it holds.
3. Counting: [cited] used in the target, in the compressor identities, in the "+1", and in
   the parse-tree evaluator. Whether NP-type acceptance could replace it:
   [not determined from the text]; [by hand] no within these arguments, because the
   compressor is a set of identities over commutative rings and "some run accepts" is a sum
   in the Boolean semiring.
4. Small fan-in oracle gates: [not determined from the text]. [by hand] the gate-by-gate
   form (OpenAI Theorem 12.1) uses only that the device's description fits in the stored
   description and can be enumerated within the larger clock, so it appears to tolerate
   oracle tables of fan-in about n^eps; then it is not the technique the magnification
   route needs (that route needs one that fails with such gates). Parse-tree form: no
   inference. No clear answer either way, so nothing was flagged in advance.

## Further findings
- The device has two forms (NOTES section 0): gate by gate (near-linear tensor networks,
  bound n^(1+delta), reaches Boolean circuits for parity-P-type functions only, and only if
  characteristic 2 admits ports) and parse trees (arithmetic circuits only; the
  superpolynomial bounds). My stocktake sentence "the same device" is refined accordingly.
- "Paths, trees and grids" has no diagonal step of its own [cited]: rank across cuts priced
  in Euclidean space; its price theorem is proved in E by compress-then-diagonalize.
- E and the Anthropic paper share the split (see "After the review").
- Directions, one-way: IF characteristic 2 admits ports AND OpenAI Theorem 12.1 THEN a
  parity-P function needs circuits of size n^(1+delta). Nothing follows for NP.

## Files
STOCKTAKE.md, PROGRESS.md, NOTES.md, DONE.md, texts/note.txt (ASCII; size by wc -c in
PROGRESS.md). Sources are in side-project372/373/374_workdir.

## Limits
- Not read: the proofs of OpenAI Theorem 14.1 and of the compressor theorems in E (its
  reference [44]; statements read after the review), OpenAI Sections 16-19 beyond the first page, Anthropic Appendices G-J, and the
  superseded OpenAI manuscript after its overview. Answers 3 and 4 rest on outlines.
- The [by hand] parts are inferences by one AI reader, not verified.
- pdftotext only; several line numbers were corrected against grep before writing this.

## After the review (Opus high)
- Read E (OpenAI "Euclidean geometry...", which is C's reference [44]): statements of its
  Theorems 12.1, 13.1, Lemma 13.3 and the opening of Section 16 (NOTES section 8). Proofs
  not followed. Answer 3 sharper (the identities are tensor restrictions over a field,
  expanded into sums valid over commutative unital rings); answer 4 unchanged: E's
  Section 16 diagonalizes against a network built inside the proof, so it says nothing on
  oracle gates.
- Corrected: both forms compress the evaluator's run; they differ only in how the device
  is evaluated (gate by gate / parse trees).
- Corrected: "Paths, trees and grids" has no diagonal step of its own, but its price
  theorem is proved in E by compress-then-diagonalize.
- Replaced the "one lab claims what the other leaves open" remark: E proves existence of
  flats by refuting the non-flat case with ports plus a diagonal argument, the same split
  as the Anthropic flat/contracting cases; Anthropic stops at the dichotomy. Definitions of
  "price" not compared.
- Oracle caveat: volume counts wires, so a fan-in-f oracle tensor costs at least f; the
  inference holds for f = n^o(1), or with the bound weakened by n^eps.
- Minor: quote location A 562-563; the A 3378 remark removed from (c); "duality" cited for
  the Anthropic text only; "is not covered by" in answer 3.
