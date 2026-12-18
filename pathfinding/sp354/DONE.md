# 354 DONE: oracle reading of Hu-Lu-Oliveira, Theorem 34

## Verdict: confirmed

(R1) SAT ∈ RP^{MINnKT} and (R2) MINnKT ∈ P/poly ⇔ NP ⊆ P/poly follow from the proof of Theorem 34 of
ECCC TR25-203 read with MINnKT as an exact oracle [by hand]. No step fails. Changes are internal only:
new polynomials (q2 → q2′ in Eq. (25), p → p′ in Lemma 46, p → p″ in Lemma 47) and the final measure
pK^{·,∥MINnKT} instead of pK. The posted item 5 stands as written; it can be sharpened:
- one-sided for every oracle: B never accepts an unsatisfiable formula, whatever the oracle answers;
- witness-finding;
- the good descriptions query MINnKT non-adaptively; the whole reduction is non-adaptive if
  non-adaptive programs are defined syntactically (query list first, then answers);
- polynomially many queries, made by randomly sampled programs; the good ones ask
  (x ◦ z ◦ R, 1^{s+ℓ}, 1^t) with the SAT instance x as prefix and t below the running time.

Model condition: oracle programs with (P1)-(P3) at polynomial overhead. The strongly efficient
properties with additive overhead are needed only for the oracle-free measures nK, pnK, ℓ-nK, as in
the paper. The paper already presupposes oracle programs (pK^{·,∥D} in Corollary 24); Appendix A extends
by giving each machine a query tape (NOTES 1.3).

(R2) directions [by hand]: (⇒) from (R1) by error reduction, a fixed good random string (union bound
over 2^n inputs) and circuits for MINnKT at all lengths up to the running time; (⇐) from MINnKT ∈ Σ2^p
[cited: Thm 33 proof, p. 25] and NP ⊆ P/poly ⇒ NP/poly ⊆ P/poly. Contrapositive:
MINnKT ∉ P/poly ⇔ NP ⊄ P/poly.

Not given: Karp or deterministic reductions, anything for MINKT, gap versions, average-case oracles,
MINpnKT (Appendix C, not checked).

Novelty (T4): neither statement found in TR25-203 (original, revision 2 of July 2026, CCC 2026 version),
TR26-253, TR25-215 rev. 1, arXiv 2610.20188, GK24, nor by four web searches. Revision 2 phrases the
distinguisher as working "when given x and access to MINℓ-nKT" (PDF p. 33), which supports the reading.
No conflict with stated barriers (NOTES 3.4): the Saks-Santhanam and Goldberg-Kabanets results need
reductions faster than the time bound of their queries; Hirahara-Watanabe's randomized result is
one-query (as cited in GK24).

## What to double-check (in order of risk)

1. Eq. (25^O) (NOTES 2.3): the description of y given x simulates D^O on all of Recon's queries;
   check that every O-query is computable before any answer (non-adaptive) and that the time is poly(t)
   under the query-charging convention of NOTES 1.3.
2. "Putting It All Together" with q2′: p′ must dominate q1 (in τ) and q2′ (in t); Lemma 47's sequences
   with p2 = p′ (constraints on bi, ℓi, ti in NOTES 2.4).
3. Proposition 26^O: USamp runs sampled oracle programs through the oracle simulator (P1)^O; the
   probability bound is oracle-free.
4. The Appendix A extension (NOTES 1.3), in particular (P3)^O for monotonicity in t.
5. (R2) (⇐): the NP predicate for "some guess w makes Π output neither x nor ⊥ within t steps".
6. The remark that the reduction looks oracle-independent (NOTES 3.4) is a sketch only; it is not used.

## Paper issues found (none affects the verdict)
- Lemma 41 (all three versions): the query must be (x ◦ Ri, 1^{s+ℓ}, 1^t), not (x ◦ Ri, 1^s, 1^t).
- Lemma 47, p. 34: "(b0+1)/n" should be "(b0+1)/n^3".

## Files
- NOTES.md: relativized proof map, table of changed bounds (2.7), final statements, barrier check,
  novelty table.
- texts/note.txt: 1980 bytes, ASCII, first line "Scope: ...", every item labelled, banned-word check
  clean; says "confirmed" and credits Hu, Lu and Oliveira. Posted later by the coordinator (see the end of this file).
- papers/: eccc_TR25-203 (original, copied from 353), eccc_TR25-203r2, lipics_CCC2026_9, eccc_TR25-215,
  lipics_APPROX-RANDOM2024_51, arxiv_2610.20188 (each with .txt from pdftotext).
- No Lean (per plan). No heavy jobs; only pdftotext/pdftoppm and two small helper scripts (sentence diff,
  page lookup) kept in the session scratchpad.

## Posting and provenance (coordinator, 2026-12-18)
- Posted on hub card da3fc8edc664: note 6c40b3a1 (texts/note.txt with one added sentence on Appendix A) and update 63b040c0 (texts/update.txt).
- The second read of Appendix A (model description and full proof of Proposition 57, with query tapes) was done by the Fable planner/reviewer after REVIEW.md was written, at ~03:22Z, and reported to the coordinator; REVIEW.md predates it.
