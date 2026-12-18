# 355 DONE

Executor: Opus, 2026-12-18 05:30-05:51 EET. Deliverables: TABLE.md (rows), NOTES.md (quotes, use lists,
derivations), texts/row_1.txt and texts/row_2.txt (hub texts for the best-kind rows; ASCII, at most 2000
bytes, first line "Scope:", banned-word grep clean). Nothing was posted. No Lean, git or code
repositories. Papers fetched: Hir18 rev. 1 (papers/eccc_TR18-138/) and HKLO24, CCC 2024 version
(papers/lipics_CCC2024_29/).

## Summary

- Best kind (1), all three [by hand]. In each, the direct non-uniform proof fails, the oracle reading
  works for any language consistent with the promise, and the circuit form was not found in print:
  - 1a, HLO Thm 10 / Cor 11. Gap-Cond-MINnKT in prP/poly <=> Cond-MINnKT in P/poly <=> NP in P/poly,
    plus SAT in RP^O for every promise-consistent O. The use list is complete, because the proof is two
    pages.
  - 1b, HLO Thm 9 / Thm 62. MINpnKT in prP/poly <=> NP in P/poly. Sketch-level.
  - 2a, Goldberg-Hu-Lu-Lyu-Oliveira TR26-253, Lemma 3.4. Mild-Gap-MINpKT^SAT in prP/poly => NP in P/poly,
    and with Lemma 3.3 the PH version is an equivalence. Sketch-level, because the paper's own proof is a
    sketch.
- Second kind (2):
  - 1d, HLO Prop 58: a NO-condition contradiction, p. 48.
  - 6(ii), HN26 Thm 7.15: description size of h^M, p. 64; stated by the authors, p. 18.
  - 8, Hir18 Thm 4.21: Lemma 3.9; stated by the author.
  - 1c, HLO Thms 2-3: the composition of Lemma 52 with Lemma 51, p. 37.
  - 2b, TR26-253 Lemma 3.13: the same composition, at Claim 3.17, p. 29.
  - The 1c and 2b readings use HKLO24 Lemma 36's proof. Only the papers' proofs fail there; a different
    proof is not excluded.
- Unclear: 2c (TR26-253 Lemmas 3.11, 3.12), because the proof is by reference only.
- Evident or baseline:
  - row 3, TR25-215r1: stated, already non-uniform;
  - row 4, Hir22: a reduction plus Adleman;
  - row 5, Liu-Pass: all uses of type (a), so the circuit form is evident;
  - 6(i) and 6(iii): (i) needs an average-case oracle;
  - row 7, LMP26: already non-uniform; the authors state that it is BPP-restricted.
- Pattern across rows [by hand]: the oracle reading survives when the description bound obtained from the
  hypothesis feeds only a witness sampler. It fails when that bound must contradict the NO condition of an
  oracle-free meta-complexity problem (1d, 6(ii), 8), or when it must enter symmetry of information
  through the YES side of the same oracle (1c, 2b).
- Correction to project 354: its "nothing for gap versions" covered Gap-MINnKT only. The promise versions
  Gap-Cond-MINnKT, MINpnKT and Mild-Gap-MINpKT^SAT do carry over.
- No novelty claim: "not found" means not found in the named papers and in two web searches.

## Reviewer must double-check

1. 1a: Lemma 56 run with a promise-consistent O.
   - Item 2 needs random y' to be NO instances of Gap_tau-Cond-MINnKT. The counting is in the proof of
     Lemma 55, p. 41, which has a mixed t/t'.
   - The advantage 2/3 - 1/t' against the printed Eq. (34). As printed, (34) gives no advantage.
   - m' should include the t bits of r.
   - Corollary 24, the randomized distinguisher, is the step used, not Lemma 23.
2. 1b: Lemma 69 with an oracle that answers out-of-promise queries arbitrarily. NOTES 1b claims those
   queries always fall on the favourable side. Also check the 1^{s+l} typo.
3. 2a: in Claim 3.10, set k := pK^{q(t),||O}(y|x) - log q(t). Check that nothing else in Lemma 3.8 or in
   the sketch of Lemma 3.4 (p. 24-27) needs an oracle-free pK(y|x).
   - Eq. (11) was taken as unconditional, from HLO Lemma 71 (p. 54).
   - The threshold s is stored as a number.
4. The (<=) directions:
   - 1a: Cond-MINnKT in Sigma2, and monotonicity in t makes YES and NO disjoint for tau(t) >= t.
   - 1b: a non-uniform version of Theorem 61.
   - 2a: prAM^O subseteq prNP^O/poly, then the PH collapse.
5. 1c and 2b: Lemma 49 / 3.15 read through HKLO24 Lemma 36. Is the oracle-free pK^t(x,y) really forced by
   Eq. (39), p. 29:40? And does a different proof avoid it? NOTES 1c (ii) has an idea only: run the SoI
   argument with the coMINnKT oracle and pnK.
6. 1d: the failure step on p. 48. The NO condition is printed as pnK on p. 46 and as "pK^{tau(t)}(X)" in
   the proof; it is oracle-free either way.
7. Model: oracle programs keep (P1)-(P3) at polynomial overhead (same condition as 354). Also, pnK must
   be monotone in t for the 1b (<=) direction.
8. 1b and 2a are sketch-level, which is stated in the table and in both hub texts. Lemmas 63-75 were not
   re-checked line by line.
9. Row 5: the Goldreich-Levin step is cited by Liu-Pass, not proved. The non-uniform form is also
   standard folklore [from memory]. Before any post, compare with hub question 0f09df449bbd, where
   circuit-adversary drafts already exist.
10. Not read: HKLO24 Prop 11 and Lemma 47, Hir23, AKRR11, ABKMR06, Ilango TR23-165 (the optional ninth
    row).

Posting (coordinator): this project was posted on the hub after this file was written; see the sp355 row of ../README.md.
