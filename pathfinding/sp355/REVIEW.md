# 355: Fable review (2026-12-18 03:53Z)

Read by me: TABLE.md; NOTES.md sections 1a, 1b, 2a in full; both hub texts. In the papers: HLO TR25-203
Section 6 (Lemmas 55, 56, proofs of Theorem 10 and Corollary 11), Lemma 23 / Corollary 24, Definition 63
and Lemma 69; TR26-253 Lemma 3.8, Claims 3.9 and 3.10, the proof sketch of Lemma 3.4, Lemmas 3.15, 3.16
and Claim 3.17. NOT read by me: NOTES rows 1c, 1d, 2b-2d, 3-8 and their papers (table rows taken as the
executor's), Lemma 3.7 of TR26-253, HLO Lemmas 70-75, HKLO24.

## (i) Row 1a: CONFIRMED as a reading [re-derived by hand]
- The hypothesis enters only through the algorithm A of Lemma 56 (Lemma 55 only verifies A's two
  properties; Theorem 10 passes the result to the sampler). The quotes match the paper.
- Promise oracle: right. Let O agree with Gap_tau-Cond-MINnKT on its promise. Item 1 of Lemma 56 holds
  with probability 1 (those instances are YES). Item 2 holds because, by the counting in the proof of
  Lemma 55 (oracle-free), a random y' is a NO instance with probability >= 1 - 1/t'. Instances outside
  the promise occur only among the strings DP_k(y;z) o r with a bad r (probability <= 1/3) and among a
  1/t' fraction of random strings; on both the answer is arbitrary and the bounds already allow for it.
  Advantage >= 2/3 - 1/t'. Corollary 24 (r is the shared randomness) gives pK^{q,||O}(y|x) <= k + log q;
  the description stores k advice bits and O(log t) bits of parameters and asks all queries
  (x, z_j o r, 1^s', 1^t') before any answer.
- s, k, s', t' are defined from pnK and are oracle-free, so the problem is not changed.
- (G2): (=>) as in 354. (<=): Cond-MINnKT in Sigma2^p, and its circuits agree with every gap promise with
  tau(t) >= t, since nK is non-increasing in the time bound.
- Paper issues the executor reports: all four are right. Eq. (34)'s middle bound (2/3)(1 - 1/t') is
  correct; only the final "> 4/9" loses the advantage against (33). m' must be mk + k + t. The proof cites
  Lemma 23 where Corollary 24 is the matching statement. One more [by hand]: k := s + d log t should be
  d log(t + n) for the condition s' <= m' - c log(t' + n) when n > t; harmless in Theorem 10, where
  t = p1(n) >= n.
- How much is new: Cond-MINnKT with empty x is MINnKT, so "Cond-MINnKT in P/poly => NP in P/poly" already
  follows from 354. The gain is the gap version, and the fact that any promise-consistent oracle works.
  NP-hardness of other conditional variants is known (HLO p. 5). A modest addition.

## (ii) Rows 1b and 2a: post as labelled sketches
- 1b: Lemma 69 and Definition 63 are as quoted. The out-of-promise argument is right: in the YES case
  only YES instances are counted; in the NO case every r outside the event "pnK_{(b-1)/a} <= s + l" gives
  a NO instance. Lemma 74's sentence is as in Lemma 46. Not re-read: Lemmas 70-75.
- 2a: I checked the one point that could break, the redefinition k := pK^{q(t),||O}(y|x) - log q(t).
  Claim 3.10 uses k only (1) as the generator's parameter and inside the number s, (2) in the
  contradiction "reconstruction gives pK <= k + O(log t)", which holds for the O-relative measure by
  monotonicity in time, and (3) through k <= m + O(1). It never compares k with a SAT-relative measure.
  Eq. (11) and Eq. (14) are about SAT-relative l-pK only. So the sketch holds at the level of the paper's
  own sketch. Not checked: Lemma 3.7 with a promise oracle (same pattern as Lemma 69), and the paper's
  references to HLO Lemmas 70-75.
- (<=) of (M2): right (AM^O in NP^O/poly; O in PH; PH in P/poly when NP is).
Both are honest as sketches; neither should be called confirmed.

## Failure rows (not re-derived)
1c / 2b: I read Claim 3.17 and Lemmas 3.15-3.16 in TR26-253. The chain applies symmetry of information to
an oracle-free pK(x, y) obtained from Lemma 3.16; with an oracle-relative Lemma 3.16 that term would be
relative, and Lemma 3.15 is not available for it. The named step is plausible; I did not read HKLO24.

## Texts
- texts/row_1.txt rewritten (executor's version: row_1.draft.txt): says which items a second reader
  re-derived; states that only the gap part goes beyond 354; item 5 marked as a sketch; carries the
  correction to the 354 note; typo item corrected (the executor's wording said (34) "needs" a bound the
  paper already has); Lemma 69 typo dropped for space.
- texts/row_2.txt unchanged.
- 354 WRITEUP.md, section 6: "Nothing for gap ... versions" narrowed to the unconditional Gap-MINnKT, with
  a pointer to Theorem 10.

## Posting plan
Two notes on da3fc8edc664: row_1 (it contains the correction, so no third note), then row_2. No combined
text: together they exceed the limit and mix a confirmed row with a sketch.
