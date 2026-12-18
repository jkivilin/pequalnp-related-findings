# 357 DONE (Opus executor, 2026-12-18, 11:25-11:42 local)

Reading of Zhou, arXiv 2611.38525v3 (7 Dec 2026; latest version on 18 Dec), Section 7.3, pp. 141-147.
Details, quotes with pages, search log: NOTES.md. Scripts: scripts/check_sec73.py (+ .out),
scripts/mutation_test.py (+ .out). Hub text: texts/note.txt (1932 bytes, ASCII). Nothing posted, no
repository opened, no contact.

## Five-part verdict
1. Proved in the paper and followed by us
   - Lemma 7.15 (fan-in-2 B2 circuit of size s on N inputs -> exact trivalent bit network, volume
     O(s + N), every finite field): followed completely. Explicit constant 10s + 3N + 5 [by hand]. One
     unstated trivial case: dead gate outputs need a (1,1) closer (or deletion). Checked on 400 random
     B2 circuits and 300 random hub circuits (hub semantics incl. dangling wires) [computed].
   - Lemma 7.16 (selector contraction): followed completely; checked over F_2 and F_3 [computed].
   - Theorem 7.17 from (49): followed completely (Lemma 7.15, w = Theta(log N_w), AC0 upper bound,
     padding to every large N with N_{w+1}/N_w bounded, logspace uniformity).
   - Lemma 7.20 from (49) (list distinctness -> tagged permutation, vol(D_h) <= 2 vol(Tag) + O(nh)):
     followed completely; contraction identity checked for h = 1, 2 (all inputs) [computed].
   - Theorem 7.22 from Lemma 7.20: followed completely. M = m(2h+2) = 2^(h+1)(2h+2) confirmed; encoder
     has n h + n + O(1) gates, so the reduction is linear; every F_z meets the zero-or-one promise;
     identity (50) exact over every field. Checked for h = 1 (all), 2, 3 (samples) [computed].
2. Imported
   - (49) = [Ope26d, Theorem 2.2]: over F_2, vol(T_{D_w}) > N_w w^eta for D_w on 2^w words of 2w bits,
     N_w = 2w 2^w, some eta > 0, all large w. OpenAI manuscript of 24 Nov 2026; unrefereed; per news
     pages only a PDF inside a code repository; NOT opened, NOT checked. Per a secondary report it rests
     on companion OpenAI manuscripts ([Ope26c] and at least one more), also unrefereed: not checked. A
     Lean formalization of Thm 2.2 is reported (secondary, from Weis's own note): not checked.
   - [Wei26] (Weis, 25 Nov 2026, manuscript + formalization repository): credited for Thm 7.17, whose
     proof Zhou reproduces in full; not opened, not needed beyond attribution.
   The Boolean bounds use only (49) (t = 1, F_2). They do not use omega = 9/4 or the 9/4 upper bound;
   in [Ope26d] the dependence runs the other way (Thm 2.2 -> omega >= 9/4, secondary reports).
3. Claimed beyond that: Weis's transfers to sorting, counting distinct elements, graph acyclicity,
   witness-counting models (Zhou p. 144); the t-copy, every-field form of Thm 2.2 (news report);
   [Ope26b, Cor. 1.4] Omega(N sqrt(log N)) for an E^NP language at infinitely many lengths. None checked.
4. Meaning: IF (49) holds, THEN an explicit logspace-uniform AC0 language needs Omega(N (log N)^eta)
   fan-in-2 gates at every large N (so it is outside the hub's SIZE(c n) for every c), and 3-SAT in
   Zhou's sparse-name encoding needs Omega(M (log M)^eta) at lengths 3 M_h. Contrapositive: if D_w has
   O(N_w)-size fan-in-2 circuits for infinitely many w, (49) fails for every eta. eta is unspecified
   (gain below one log factor if eta < 1). Nothing reaches NP-hardness or N^(1+eps): the hard SAT
   instances are unit clauses, decidable in AC0 (347's "P-type" sharpened to AC0; nuance: the width-3
   statement formally bounds circuits for all 3-CNFs at those lengths, inherited from the AC0 subfamily).
   Recommendation for PATHFINDING 0(d)/5a: reframe, keep, partly pause. Write "4n - O(log n) by gate
   elimination [P]; Omega(N (log N)^eta) for an AC0 language conditional on [Ope26d, Thm 2.2] [C]";
   keep the line; pause record-chasing on (4+eps)n until Thm 2.2 is checked by others.
5. Formal check would need: bit-network definitions, exact representation and volume (~60 lines Lean);
   Lemma 7.15 on the hub Circuit (estimate several hundred to ~1500 lines; under-an-hour attempt not
   feasible, not tried); Lemma 7.16 and the Tag/encoding reductions (similar each); and the statement of
   [Ope26d, Thm 2.2] at t = 1 over F_2 as a hypothesis. Realistic target: a conditional theorem
   "(49) -> padded D_w not in SIZE(O(n))", roughly 1-3 days of agent work. Proving Thm 2.2 itself needs
   the OpenAI manuscripts and their spectral-geometry machinery: size unknown.

## New observation (for the second reader)
Over F_2, vol(T_f) equals, up to constant factors, the size (gates + witness bits) of the smallest
fan-in-2 parity-nondeterministic circuit for f (Lemma 7.16 one way; network -> XOR over internal
assignments of an AND of <= 3-bit relations the other way) [by hand]. So (49) is a superlinear lower
bound against parity circuits for list distinctness, stronger than a deterministic bound. Not a check of
(49); it makes the imported claim a statement about a standard model.

## What the reviewer must double-check
- The parity-circuit equivalence above, both directions (NOTES T2).
- Constant 10s + 3N + 5 and the dead-gate remark (NOTES T2).
- Width-3 nuance in T4 (a width-3 circuit must decide all 3-CNFs at that length).
- That Zhou's (49) matches [Ope26d, Thm 2.2] as stated in the manuscript (we only have Zhou's
  transcription and a news report of a t-copy form). This needs the manuscript, which sits in a
  repository: the user's decision.
- No concrete error found in Section 7.3. Nothing here says (49) is true or false.
- Web quotes (news pages, blogs) came through a model-based page-fetch tool; re-fetch before quoting
  them in public. Zhou quotes were read from the rendered PDF pages.

## Not checked / not done
- (49) and everything it rests on (manuscript not opened: repository rule).
- Weis's manuscript (repository only; no abstract page found).
- Bhattacharjee preprint, preprints.org 202611.0576 v4 (bot-check page; a retry with a browser user
  agent was refused by the permission system; not repeated). Search snippet suggests an independent
  Lemma 7.15 constant "3N+10g+4" and an element-distinctness title.
- Citation index lookup for works citing 2611.38525 (six-search limit reached; only search hits used).
- Lean: not attempted (estimate above one hour).
