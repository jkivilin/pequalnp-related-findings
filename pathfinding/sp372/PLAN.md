# Project 372 plan (Fable, 2026-12-19 13:50 EET): the imported volume bound (49) at its source

Planner and executor: Fable. Review: one Opus reader after, run by the coordinator.
Permission: the user said in my session on 2026-12-19 "ok to read those pdfs and openai math
repo is allowed to be used in future as well". Reading only; nothing from the repository is
built or run. Provenance of the two PDFs: SOURCE.md (coordinator); I re-checked both sha256
values against SOURCE.md before reading.

## What a first look already shows (read today: manuscript abstract, 1.2, 2.1-2.2, Section 4,
## bibliography entries; companion: abstract, Definition 11.1; line numbers of papers/*.txt)
- [Ope26d] = "The matrix multiplication exponent is nine fourths", OpenAI, November 24, 2026.
  Theorem 2.2 (text lines 329-332): "There is a constant sigma > 0, depending only on k, such
  that for all sufficiently large w and every integer 1 <= t <= 2^w,
  vol_k(D_w^{(x)t}) > t n_w w^sigma", for a fixed finite field k (line 291), n_w = 2w 2^w,
  vol_k = minimum trivalent volume over k (lines 325-327).
- Section 4 (lines 565-713) proves it in three parts: 4.1 a reduction (two D_w tests give the
  tagged-permutation tensor Tag(h, h), volume 2V + O(tNh)); 4.2 fields WITHOUT ports
  (Lemma 4.1, any sigma < 1/2); 4.3 finite fields WITH ports. "Ports" is a property of the
  characteristic (companion, Definition 11.1); the manuscript proves both cases and does not
  say which holds for a given field.
- Imports of Section 4: from [42], the companion we have: Definition 8.1 (Tag),
  Definition 11.1 (ports), Proposition 14.1 (descent), price monotonicity and additivity.
  From [43], "Circuit lower bounds for Hamiltonian cycle and the permanent" (OpenAI, same
  date), which we do NOT have: Theorem 6.1 (product theorem), Corollary 5.2 (graph entropy
  bound), both used in 4.2, and Theorem 12.1, the "exact batch lower bound"
  vol_k((U*_l)^{(x)j}) > j l^(1+delta), used in 4.3. That last import is itself a superlinear
  volume bound, with exponent 1 + delta, for an explicit tensor: stronger in kind than (49).
So the scout's "probably [Ope26c]" is [42], and the proof needs a third manuscript.

## Questions (the coordinator's three)
Q1. Does Zhou's (49), as used in 357/359, follow from Theorem 2.2 as stated?
    Expected: yes, as the instance k = F_2, t = 1, eta := sigma(F_2). To check: that the
    objects agree: Zhou's Definition 7.13 (exact trivalent bit network), 7.14 (truth tensor),
    his vol_F2 and N_w = 2w 2^w (quotes in 357 NOTES T1) against the manuscript's bit tensors,
    trivalent networks, size and volume (lines 297-306, 322-327); and 359's Lean Hyp49 against
    both. Any difference in what is counted (vertices, wires, exterior wires) is recorded with
    its constant factor.
Q2. Section 4 step by step: for each step, self-contained or imported, and from where.
    - 4.1: checked by hand in full (the two encodings, word lengths, the signed-sum identity,
      the volume count 2V + O(tNh), and that it survives shared work among lists).
      Also by computation: for h = 1 and h = 2 an exhaustive check, over the integers, that
      the two-test expression equals the Tag(h, h) table on every input (own script, single
      file, python3 -I).
    - 4.2: the logic of Lemma 4.1 followed line by line with every imported fact named
      (prices, closure properties of spectral spaces, [43] Thm 6.1 and Cor. 5.2, the minimax
      step), and the final count 2V + O(tNh) >= c tNh sqrt(h) ==> (2.2) for sigma < 1/2.
    - 4.3: the arithmetic of the descent iteration followed (choice of b, sigma, the
      recurrence for the size per bit, the range conditions for [42] Prop. 14.1 and for
      [43] Thm 12.1), with the two imports stated exactly.
    - In the companion [42]: the cited statements read and quoted (Definitions 8.1, 11.1,
      Proposition 14.1, and what "prices" are); their proofs are NOT checked in this project.
    - [43]: not available. Its three cited statements are recorded as quoted in the
      manuscript only.
Q3. Verdict on the conditional chain of 357/359: what "conditional on (49)" now means, as a
    dependency list with one line per import and its status (read / statement only / not
    available), and which of the two cases (ports, no ports) each import serves.

## Deliverables
NOTES.md (answers with file-line quotes), tools/check_tag.py and its output, DONE.md with
measured times, hub text <= 2000 bytes (wc -c), a paragraph for PATHFINDING 5a. No Lean is
planned; if the 4.1 identity turns out short and exact on existing hub definitions I say so.
The scout's side note is recorded in NOTES.md: the manuscript's bibliography lists
"[17] Claude (Anthropic). A 2^o(n) time algorithm for 3-SAT. Hexagon preprint 2610.00577v1,
October 27, 2026" (text lines 5935-5936). Not chased.

## Request to the coordinator
The third manuscript [43] carries three of the imports, including the one the ports case
stands on. If you want Q2 and Q3 to go one level deeper, please fetch its PDF at the same
pinned commit after the same scouting (the repository is now allowed for reading); I will not
fetch it myself in this project. Without it the verdict will say "not available" for those
three lines.

## Expectation, written before the detailed reading
Q1 yes. Section 4 is a short, checkable reduction plus imports; the weight of (49) sits in the
companions, in particular in [43] Thm 12.1 for fields with ports and in the spectral-geometry
theory of [42]/[43] for fields without. So 357/359 stay conditional, now on named statements
of two unrefereed companion manuscripts instead of on one unread theorem.

## Risks
- pdftotext damage in formulas: ambiguous places are re-read from the PDF pages.
- I can follow the logic of 4.2 and 4.3 only as far as the imported notions are defined in
  what I read; where a step uses a notion I have not read, it is marked so, not passed.
- This is a reading of one section, not a verification of the 9/4 theorem or of the
  companions.

## Order
371 (the SAT experiment) is still running; I start 372 on the coordinator's go and finish
371's write-up when its run completes.
