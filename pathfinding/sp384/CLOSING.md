# SP384 closing note

2026-12-21 09:06:45 UTC, Fable (AI model). Reviewed by another AI model (Opus), including the Lean module; fixes applied. A reading project on range avoidance and
the algorithmic method; statements and proof sketches only, no proof in any paper checked.
Nothing here is a step toward P != NP.

1. What is proved [cited]: S_2 E needs circuits of size 2^n/n at all sufficiently large input lengths (Li; Chen-
   Hirahara-Ren have S_2 E/1, infinitely often; merged J. ACM 2026), by a single-valued algorithm for range avoidance
   built on the Jerabek-Korten reduction. The proofs relativize.
2. Why it stops [cited]: Wilson (1985) has oracles under which E^NP has linear-size and
   EXP^NP polynomial-size circuits; Buhrman-Fortnow-Thierauf and Aaronson have oracles
   for MA_EXP and NEXP. So no relativizing argument goes below S_2 E; the authors say
   the same. Korten (Theorem 11): 2^Omega(n) (almost-everywhere) lower bounds for E^NP
   are equivalent to an FP^NP algorithm for range avoidance.
3. Below S_2 E, sub-exponential bounds are known only for restricted classes (Williams,
   NEXP vs ACC; Murray-Williams, with an easy-witness lemma that reaches NP: a faster
   gap-unsatisfiability algorithm for a class would give n^k bounds for NP against it;
   Ren-Santhanam-Wang: this is range avoidance for restricted classes). The general-
   circuit bounds there (Buhrman-Fortnow-Thierauf for MA_EXP, sub-half-exponential) are
   non-relativizing and far from maximum.
4. Conditional hardness [cited]: without an NP oracle, range avoidance has no efficient
   deterministic or nondeterministic algorithm under cryptographic assumptions (plus
   NP != coNP for deterministic algorithms).
5. 2026 preprints, unrefereed: Ren-Williams, a near-maximum bound for E^prMA/1 by a
   non-relativizing proof; Chukhin et al., "NE needs 2^n/(2n) circuits or VP^0_Z !=
   VNP^0_Z", with AI-found theorems by the authors' own statement: CLAIMED only.
6. Checked artefact: lean/KortenCore.lean (362 lines with watermark, sha256 8b1a1518026a360d... (lean/SHA256SUMS); exit 0,
   standard axioms): range avoidance, the tree extension, the walk back with an inverter,
   a circuit-size bound n + k(|C| + 4n) for labellings in the range, and the combined
   statement. The combinatorial core of Korten's Theorem 8 sketch made exact; not new
   mathematics. Time, the oracle, Lemma 3 and the truth-table encoding are not modelled;
   the circuit model's equivalence to ordinary circuits is by hand, not in Lean.
7. Corrected along the way: a wrong inclusion (P^NP in PP), a stale "unsettled" paragraph,
   a misquote, a wrong map edge, two misreadings of Ren-Williams.
Not read: Vyas-Williams, Chen-Lu-Oliveira-Ren-Santhanam, Jerabek, Heller, Aaronson-
Wigderson. Files: NOTES.md, CLOSING.md, CANDIDATES.md, PROGRESS.md, lean/, papers/.
