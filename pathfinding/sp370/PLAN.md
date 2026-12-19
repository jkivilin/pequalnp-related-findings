# Project 370 plan (Fable, 2026-12-19 12:41 EET): the uniform magnification theorem of Atserias and Mueller, read in full

Planner and executor: Fable (rule: all = 52, fable = 57 at 10:38Z; I execute). Review: one Opus
reader after, run by the coordinator. Papers only; no repository.

## What we have (re-read before planning)
346 (D1.md Q4.4-Q4.8, DONE.md) quoted, from arXiv 2503.24061 v2 (copy in 346's papers/):
Theorem 9 (non-uniform, formulas), Theorem 11 ("P != NP^(parity P) if there exist a real eps > 0
and a function sigma(l) <= 2^o(l) such that n^(-eps)-MCSP[sigma] is not in
P-uniform-SIZE[n^(1+eps+o(1))]"), the remark that the threshold "can be judged almost known"
because of Santhanam-Williams, and the locality passage ("seems to sidestep ... Santhanam and
Williams' proof does not seem to localize"). 346 noted that the conclusion is P != NP^(parity P),
which P != NP implies and which does not imply P != NP. 346 did NOT read Sections 3-5: no
definitions, no proof map, no analysis of the hypothesis. That is this project.
369's errata that touch this route are taken over: "Frege-type systems"; the meta-complexity
reopen condition is "a lower bound meeting the model's magnification threshold".

## Questions
Q1. Exact objects: n^(-eps)-Q (the approximate version of a problem), MCSP[sigma], the
    sparsity condition, P-uniform-SIZE[s] (which uniformity: who generates the circuit, in what
    time, is the polynomial fixed), the o(1) in the exponent. Every definition quoted.
Q2. Proof map of Theorem 11 = Theorem 27 (Section 5.2) on top of Theorem 25 (5.1), Theorem 17
    (strongly explicit distinguishers), Definition 18, Lemmas 19-21: each step, what it uses,
    where uniformity enters, and exactly why the conclusion has NP^(parity P) and not NP (which
    step needs parity P; whether the authors say what would remove it).
Q3. What the hypothesis needs, by sandwich [by hand, to be checked against the definitions]:
    - it is implied by "n^(-eps)-MCSP[sigma] not in P" (a P-uniform circuit family is a
      polynomial-time algorithm), which already gives P != NP when the problem is in NP;
    - it implies a deterministic TIME lower bound n^(1+delta) on multitape Turing machines
      for the same problem, if DTIME(t) is inside P-uniform-SIZE[t polylog t] under their
      definition (oblivious simulation, to be checked).
    So the content of the theorem is: a superlinear uniform-circuit bound, weaker than "not in
    P", gives a separation weaker than P != NP. State both directions and what is and is not
    equivalent.
Q4. Does any known technique come close? For each, the exact known statement with a quote or
    [mem]: Santhanam-Williams (P not in P-uniform-SIZE[n^c]: by diagonalization, for a
    language built by the proof, not for a given problem); Paul-Pippenger-Szemeredi-Trotter
    (DTIME(n) != NTIME(n)); time-space trade-offs for SAT (Fortnow, van Melkebeek, Williams);
    one-tape crossing sequences; uniform ACC0/TC0 bounds for the permanent (Allender-Gore,
    Allender). For each: model, strength, whether it applies to a specific problem such as
    approximate MCSP, and the distance to n^(1+eps) for P-uniform circuits.
Q5. Locality in the uniform setting. The non-uniform barrier is their Corollary 23 (oracle
    gates of fan-in n^o(1) decide every sparse problem with small formulas). Is there a uniform
    analogue inside the proof of Theorem 27 (an upper bound for the problem by P-uniform
    near-linear circuits with oracle gates), so that any technique that still works with such
    gates fails here too? Which of the techniques in Q4 localize in that sense, argued one by
    one, or marked "not determined". The authors' sentence is "does not seem to"; I report
    what can actually be shown.
Q6. Their own open questions and the "Discussion" passages, quoted; anything newer (one or
    two web searches for later versions or citing papers; abstracts only unless a paper bears
    directly on Q3-Q5).

## Deliverables
READING.md (quotes with file line numbers, sentence before and after), NOTES.md (Q1-Q6
answers, every claim labelled [cited]/[by hand]/[mem]), a one-paragraph verdict in the form
"hypothesis H is between A and B; closest known result is C at distance D; localization:
...", a corrected PATHFINDING line 1 paragraph for the coordinator, DONE.md with measured
times, hub text <= 2000 bytes (wc -c). No Lean and no computation are planned; if Q3's
sandwich turns out to have a short exact form on existing hub definitions I say so and
propose it, not do it.

## Expectation, written before reading
The hypothesis is far from "almost known" for a specific problem: Santhanam-Williams gives a
diagonal language, and for a given NP problem nothing beyond n polylog-type deterministic time
bounds is known on multitape machines. Localization is not the obstacle here; the absence of
any technique for specific problems is. And the conclusion stops short of P != NP. If the
reading shows otherwise (for instance that the diagonal argument can be aimed at
approximate MCSP), that is the interesting outcome and I report it first.

## Risks and stop conditions
- pdftotext damage in formulas (exponents displaced, as 346 found): every quoted formula is
  re-read against the PDF pages with the Read tool where the text is ambiguous.
- Q4's literature statements are mostly [mem]; those that carry the verdict get a quote from
  a paper (arXiv, ECCC, journal page), the rest stay labelled [mem].
- If Section 5 depends on [7] (CHOPRS) for a step not reproduced in the paper, the step is
  marked "imported" and read in 346's copy of TR19-168 if it is there.

## Not in scope
Verifying the proofs line by line (this is a reading for statements, structure and
hypothesis strength); Theorem 10 (the formula lower bound of Section 6) beyond its statement;
ETH, SETH or k-Clique as premises; the (49) source.
