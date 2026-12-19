# SP372 done: the imported volume bound (49) at its source

Start 2026-12-19 11:40:03 UTC, end 2026-12-19 11:44:01 UTC (PROGRESS.md; times from date). Planner and executor: Fable.
A reading at source with the user's direct permission; one exhaustive computed check; no Lean.
Nothing from the repository was built or run; the three PDFs were fetched by the coordinator
(SOURCE.md) and their sha256 re-checked by me. The expectation written in PLAN.md held.

## Answers (NOTES.md; quotes with text line numbers)
Q1 Yes. Zhou's (49) and 359's Hyp49 are Theorem 2.2 of the manuscript at k = F_2, t = 1,
   eta = sigma(F_2): same tensors, same networks, same volume count, same strict inequality.
   Direction: Theorem 2.2 ==> (49) <==> Hyp49 ==> 359's circuit bound. No converse.
Q2 Section 4:
   - 4.1 (reduction to tagged-permutation tensors): self-contained; checked by hand in full
     and exhaustively for h = 1 (2^6 inputs) and h = 2 (2^24 inputs), tools/check_tag.py
     ALL OK, 52 s.
   - 4.2 (fields without ports): logic followed; counting steps checked by hand; imports:
     the price calculus (companion [E], not read beyond its abstract and three statements),
     [C] Theorem 6.1 (statement read), [C] Corollary 5.2 (statement and short proof read; it
     rests on [C] Theorem 5.1, not read).
   - 4.3 (finite fields with ports): arithmetic of the descent iteration checked by hand, no
     error found; imports: [E] Proposition 14.1 (statement read) and [C] Theorem 12.1
     (statement and first page of the proof read; it rests on [C] Theorem 14.1 and Section 13).
   - Which case holds for a given characteristic is not stated in what I read.
Q3 The chain of 357/359 is unchanged and stays conditional on unrefereed manuscripts, now on
   five named statements (price calculus; [C] Thm 6.1; [C] Cor. 5.2; [E] Prop. 14.1; [C] Thm
   12.1) instead of one. [C] Theorem 12.1 over F_2 would by itself give circuit size
   > (n^(1+delta) - 2n - 4)/9 for a parity-P function (by 359's Lean form of Zhou's
   Lemma 7.15), but only if characteristic 2 has ports. No bearing on NP vs P/poly.

## Files
PLAN.md, PROGRESS.md, NOTES.md (PATHFINDING 5a paragraph at the end), DONE.md,
texts/note.txt (1,984 bytes, ASCII), tools/check_tag.py and check_tag.out,
papers/*.txt (pdftotext of the three PDFs; the PDFs and SOURCE.md are the coordinator's).

## Limits
- This is a reading of one theorem and one four-page section, with the cited statements of
  two companions; it is not a verification of (49), of the 9/4 theorem or of the companions.
- Not read: the price calculus and spectral spaces of [E] (so the step "monotonicity and
  additivity of prices" in Lemma 4.1 is taken as stated); the proofs of [C] Thm 5.1, 6.1,
  12.1 (beyond its first page), 14.1; the proof of [E] Prop. 14.1.
- [M] 2.1 does not say in words that loops, parallel wires and disconnected networks are
  allowed; Zhou and [C] do. I treat the definitions as the same and say so in NOTES Q1.
- pdftotext displaced some exponents and symbols; formulas are written as I read them, and
  the PDFs were not consulted page by page.
- The Boolean consequence of [C] Thm 12.1 is my own two-line deduction and conditional on
  "characteristic 2 has ports".

## Side note recorded (not chased)
The manuscript's bibliography lists "[17] Claude (Anthropic). A 2^o(n) time algorithm for
3-SAT. Hexagon preprint 2610.00577v1, October 27, 2026" (text lines 5935-5936).
