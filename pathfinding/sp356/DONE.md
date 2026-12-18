# 356 DONE (executor Opus, 2026-12-18, 03:58-04:17Z; within budget)

Details, quotes and pages: NOTES.md. Hub text: texts/note.txt (1985 bytes, ASCII, "Scope:" first
line); posted nowhere.

## Target A: TR26-253 Lemma 3.13 under the oracle reading
Outcome: REPAIRED AT SKETCH LEVEL, by a modified proof of Claim 3.17, not by the planned ladder. [by hand]
- The ladder (A1-A4) closes at the second rung, but only while every oracle in the tower lies in PH,
  where it gives nothing new. A circuit language cannot enter the tower, because the hypothesis covers
  only Gap-MINpKT^L for L in PH.
- The paper's chain fails in the reading at two steps: "(by Lemma 3.16)" (355 row 2b) and the x-term
  step pK^{.,O} <= pK^{.} (L4). The modified chain avoids both:
  (SoI**) pK^{q(t),||O'}(y|x) <= pK^{t,O}(x,y) - pK^{T(t),O}(x) + O(log t), for every language O'
  consistent with Gap_rho-MINpKT^O. It is proved with the paper's own p. 21 pattern (D1 = (x, DP(y)),
  D2 = (x, U)), O' as the distinguisher, and Ilango TR23-165 Thm 16 (weak SoI for pK, unconditional)
  relativized.
- Result: (L, D) in AvgBPP^{O'} for every L in Sigma_k, samplable D, and consistent O'.
  Circuit form: Gap-MINpKT^{Sigma_k} in prP/poly for all k => DistPH has errorless heuristic
  circuits (AvgP/poly).
  - Relation to 355 row 2a: this is a different trade (standard gap, average-case conclusion). It does
    not follow from row 2a and does not give NP in P/poly.
  - Not found in TR26-253 or in Hirahara TR20-143 (abstract and grep only).
- A reviewer must check (NOTES "What a reviewer must check", A1-A5):
  - the threshold s inside the O'-relative description, and the time chain t1 -> rho(t1) -> T;
  - Ila23 Thm 16 relative to an oracle and with lambda = 1/3;
  - that Claims 3.18-3.20 use the hypothesis only through Approx;
  - the coding-theorem route for samplable D;
  - the literature check.

## Target B: HLO Theorems 2-3 (Lemma 52)
Outcome: (B1) WORKS; Theorem 2: the paper's proof fails at Claim 53, and a modified certification
REPAIRS it AT SKETCH LEVEL for uniform instances (samplable D via [IL90], from memory, not checked);
Theorem 3: OBSTRUCTION STATED PRECISELY for this proof. [by hand]
- (B1): HKLO24 Lemma 36 read with pnK in (34), (39). Item 1 of the coMINnKT heuristic covers
  nK-simple strings. This gives Lemma 52 in the reading without Lemma 51:
  pK^{p(t),||O}(y|x) <= pnK^t(y|x) + pK^t(x) - pK^{p(t),||O}(x) + log p(t).
- Claim 53 (Thm 2) fails:
  - Approx-depth in the reading certifies s >= pK^{t,||O}(x) - pK^{p(t)}(x), but the claim needs
    s >= pK^t(x) - pK^{p(t),||O}(x). The first is at most the second.
  - Repair: test with the oracle itself at k close to n, using the trivial bound pnK^t(x) <= n + O(log n)
    (leftover hash for uniform x).
  - It stays average-case. Circuit form: (MINnKT, U) in AvgP/poly => DistNP in AvgP/poly (not found
    stated).
- Thm 3 fails at Eq. (32) (p. 40):
  - It needs oracle-free pK^T(x) <= pK^{T',||O}(x) + O(n/log n) for some T in the telescoping range.
  - The reading gives only O-relative bounds: oracle removal (Lemma 51/56) yields O-relative bounds, and
    O's queries are Sigma_2-type MINnKT questions with O's own bottom pattern.
  - No oracle separation attempted.
- A reviewer must check (B1-B3):
  - pnK amplification and the Avg_1 parameter regime;
  - the uniform-x certification (leftover hash, Markov over guesses) and [IL90] with an average-case
    oracle;
  - that Thm 3's mismatch is not removable by another choice of the x-term.

## Not done
No Lean, no posting, no git. Not read: [Hir21], [IL90], HKLO24 Proposition 11, HLO Lemma 56; [Hir20]
abstract and grep only (fetched to papers/eccc_TR20-143/).

Posting (coordinator): this project was posted on the hub after this file was written; see the sp356 row of ../README.md.
