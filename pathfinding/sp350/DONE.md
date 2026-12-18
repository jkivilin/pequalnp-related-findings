# Side project 350: done. First written at 2026-12-18 02:27 (final update after the independent review, see the last section)
Planned and executed by Fable. Posted by the coordinator on 1e446bfdea06 (57d24bd3, text with one quote rephrased); correction note 9cf18e0b after the nightly review (condition is on his proof, not Theorem 1.1 alone; contrapositive needs p != q; Fleming-Pitassi do not name Count_q). All results are CONDITIONAL on Xiao, arXiv 2612.22450 v1.

Done
- Literature: Buss-Grigoriev-Impagliazzo-Pitassi (journal version) read for the status of counting
  principles and for the Tseitin-to-counting reduction; one web search. NOTES.md Section 1.
- Proposition 3.2' [by hand]: Xiao's size bound for CNFs of any width, when every clause has a sub-clause of
  bounded degree whose violation vanishes on U. NOTES.md Section 2.
- Counting principles [by hand; computed]: a substituted local evaluation for the Count_q CNF and the
  conditional corollary S >= exp(Omega(N^(1/(200d)))). NOTES.md Section 3; scripts/count_reduction.py passes
  exhaustively on 10 instances.
- All q coprime to p [by hand]: step table for Lemma 4.1 with general q. NOTES.md Section 4.
- texts/count_q.txt: post-ready, rewritten after the review, 1,838 bytes as posted (1,844 before one quote was rephrased) (wc -c).

Not done
- The Pang bridge is a sketch marked NOT proved (NOTES.md Section 5). Making it precise needs a single space
  carrying Pang's degree-bounded quotients; the natural graded space fails the half-dimension condition, so
  the sketch may not be repairable as stated.
- Lean covers only the two abstract ring identities (lean/WideClause.lean); nothing of Xiao's framework.
- Novelty was checked against Xiao's paper and one web search only.

For the coordinator to double-check
- Proposition 3.2' changes one case of Xiao's Appendix A; please re-derive that case.
- The corollary uses the CNF with one variable per q-subset and N of the form 3q b(b-1) + 1; other N by
  restriction.
- The step table for general q (NOTES.md Section 4) is my own re-derivation; it inherits any error of Xiao's proof for q = 2, 3.

After the independent review (18 Dec)
- Confirmed given Xiao: Proposition 3.2', the substitution, the corollary, the role of q, the script.
- Corrected framing: the reduction is Buss-Grigoriev-Impagliazzo-Pitassi's (Lemma 4); for q in {2,3} the
  corollary follows from Theorem 1.1 by lifting it to Frege at depth d + 2, so it is folklore-level given
  Xiao. Ours is only the transfer to his operators at the same depth and the wide-clause step.
- Other N and residues: by padding the local evaluation and by 0/1 charges with c ones (NOTES.md Section 7).
- Not done: full Lean of Xiao's Section 3 (deferred by the coordinator); the Pang bridge (sketch only).
