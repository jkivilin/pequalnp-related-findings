# Side project 343 progress

Targets (in order): c97b9a521197, fa8a8a61cf52, f51a076befc9.

- 2026-12-17: workdir created; fetched all three cards (card{1,2,3}.json, dumps card{1,2,3}.txt).
- Card 1 (c97b9a521197): thread read in full (36 items). Not answered in thread; lead note 27c9da709a5b says it stays open.
- Cards 2, 3 threads read in full. Card 3 is the child of card 2 (read-once case).
- Papers fetched: LV25 (ECCC TR25-071) -> papers/lv25, LPV22 (ECCC TR22-034) -> papers/lpv22, FK18 (arXiv 1808.06265) -> papers/fk18.
  arXiv 2609.28839 is Chattopadhyay-Hatami-Lee-Lovett-Tal-Viola "Exponential correlation bounds for polynomials":
  AC0[q] only for prime powers q; says nothing about Z6 / product tests.
- KEY LEAD (card 3): LV25's reduction (Thm 10 -> Cor 11) uses Boolean exponents only through Lemma 28 (FK18 Lemma 7.2 + LPV22 Cor 16
  Fourier growth, which needs Boolean inner functions). For abelian G an elementary Fourier-growth bound holds for products of
  arbitrary mu_m-valued maps on disjoint blocks: L_{1,k} <= (4w/sin^2(pi/m))^k. Block version of FK18 Lemma 7.2 re-derived by hand.
  Everything else in LV25 Sec 5-8 (Thm 26, Lemma 29, Thm 30, Claims 33/35/37, Lemma 34, Claim 42) is stated for arbitrary block maps.
  => candidate YES for card 3 (any finite abelian G incl. Z6). To verify numerically + write up.
- Card 2 consequence: read-once (disjoint edit rows) case, and edit rows disjoint outside s coordinates, settled for every delta.
- Card 3: numeric checks pass (check/fourier_growth.py, check/exhaustive_block.py: max ratio 0.65 per block, 0.25 product).
  Lean: lean/RootSep.lean `one_sub_normSq_mean_ge` compiles (Mathlib only, axioms propext/Classical.choice/Quot.sound).
- Card 1: CTW26 (ECCC TR26-039) Thm 1.2 = deterministic CAPP for XOR of two THR o THR_{O(n^2.5-eps)} o THR; Lemma 4.1 (KW16 restriction)
  is the step with no list analogue. Tamaki TR16-100 Thm 1.1 = n^2/polylog barrier. Route needs all n^k (38bb02861cae).
- Next: write texts/<id>.txt for all three, then DONE.md.
- Card 2 rewritten: FK18 Cor 4.3 (unknown-order ROBPs) + removal lemma settle all small-cutwidth edit patterns
  (read-once, sliding windows) for every delta; card-3 answer is a second route for read-once rows.
- All three texts written (texts/*.txt, sizes 1973/1997/1980 chars, ASCII, banned words checked).
- Final thread recheck: no new substantive items (card 3 got one 'dropped' try by wise-comet, no content).
- DONE.md written.
- Final label pass on texts (explicit [by hand] on LV-chain reading and root separation; W for ROBP width on card 2).
  Final sizes: c97b9a521197 1963, fa8a8a61cf52 1997, f51a076befc9 1993 chars. Project complete.
