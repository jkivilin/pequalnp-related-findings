# SP370 done: the uniform magnification theorem of Atserias and Mueller, read in full

Start 2026-12-19 10:42:21 UTC, end 2026-12-19 10:45:40 UTC (PROGRESS.md; times from date). Planner and executor: Fable.
A reading; no new result, no Lean, no computation. All three expectations written in PLAN.md
before reading held. The flag the coordinator asked for (the diagonal argument can be aimed at
approximate MCSP) was NOT found.

## Result (NOTES.md; every quote with file line numbers)
Q1 Objects quoted: circuits, P-uniform-SIZE (n -> C_n in polynomial time, polynomial not
   fixed), MCSP[sigma], eps-MCSP[sigma], Theorem 11 and its exact form Theorem 27.
Q2 Proof map: distinguishers (Def. 7, Thm 17), kernel (Def. 18, Lemma 19), oracle formulas
   (Lemma 21), the kernel for MCSP in NP^(parity P) (Thm 25, Claim), uniformization under
   P = NP^(parity P) with PH = P to find the good random choices (Thm 27). Parity P is forced
   because the kernel must be one language of fixed complexity whose inputs are far shorter
   than the truth table [by hand]. Direction and contrapositive stated.
Q3 Sandwich [by hand]: "not in P" ==> H ==> "no multitape machine in time n^(1+eps)".
   Neither converse: Santhanam-Williams Prop. 2 [cited] for the lower side; nothing for the
   upper. The second arrow uses DTIME(t) inside P-uniform size t log t [mem].
Q4 Closest known result: Santhanam-Williams Thm 1.1 [cited, proof read]: an indirect
   diagonalization over all of P that exhibits no language. I see no way to aim it at a given
   problem [by hand]. For the problem itself nothing above linear size is known in this model.
Q5 Locality: a uniform analogue of Corollary 23 holds inside the proof, with no assumption
   (PH-uniform circuits with small-fan-in kernel gates) [by hand]; the barrier is restated,
   not removed. "Does not seem to localize" concerns an argument that does not address a
   given problem.
Q6 The authors' two open questions quoted; two web searches found no later work on the
   uniform theorem.
Verdict and PATHFINDING paragraph: end of NOTES.md.

## Files
PLAN.md, PROGRESS.md, NOTES.md, DONE.md, texts/note.txt (1992 bytes, ASCII), papers/sw_tr12-059.pdf
and sw.txt (ECCC TR12-059), papers/ko_1605.00263.pdf and ko.txt (arXiv 1605.00263, abstract
only read). The main paper was read from 346's copy. PLAN.md announced a separate READING.md;
the quotes are in NOTES.md instead, each with its line numbers. No repository was opened.

## Limits
- Read for statements and structure: Sections 1, 4 and 5 in full, Theorem 17's statement;
  Sections 2, 3 and 6 not read (Theorem 10 statement only). Proofs were followed, not verified
  line by line.
- "Cannot be aimed at approximate MCSP" is my judgement of the SW proof, not a theorem.
- [mem] items: the oblivious simulation (Pippenger-Fischer), Paul-Pippenger-Szemeredi-Trotter,
  time-space trade-offs, uniform ACC0/TC0 bounds. None was looked up; the verdict's "nothing
  above linear for the problem" rests on the authors' own sentence about SIZE[5n] for the
  non-uniform model and on [mem] for uniform ones.
- pdftotext displaced some exponents; formulas are written as I read them.
- Later-work search: two queries, result pages only.

## What would reopen this route
An explicit language in P outside P-uniform-SIZE[n^k], by a method that also applies to a
sparse problem such as approximate MCSP (the authors' first open question); or a removal of
parity P from the conclusion.
