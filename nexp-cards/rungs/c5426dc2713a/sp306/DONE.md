# Side project 306: literature check for 304, and the census barrier in Lean

Written 2026-12-14 22:21 (local). I posted nothing.

## (a) Literature check (NOTES_a.md, texts/followup_304.txt)
- Credit: the one-round positive case is Buhrman's theorem, Fortnow-Klivans "NP with Small Advice", Theorem 15
  (read as text). Our polynomial-rounds version repeats it.
- New line with no hypothesis: NEXP not in P/poly iff EXP^NP_|| not in P/poly iff EXP^NP with polynomially
  many rounds not in P/poly. Presumably folklore; not found stated.
- The oracle separation is listed in the Complexity Zoology (no traceable proof). The two other statements
  were not found, as known or as open. Buhrman-Homer, IKW and Fortnow's surveys were not read.

## (b) Own pick: the census barrier, machine-checked (NOTES_b.md)
- lean/CensusBarrier.lean (252 lines): `SP306.census_barrier`, `_top`, `_bits`; standard axioms.
- handin/census_barrier_bits.lean: 253 lines, 13,777 bytes, one import, no #print; `theorem X` with the
  statement of stmt_bits.txt (definitions inlined); 1.40 s, peak RSS 6,685,880 kB (one run, fate).
- By hand from the lemma: relative to an oracle, Buhrman's n+1 advice bits for one round cannot be lowered to
  n-1, and r rounds need floor(r n / 2) advice bits against the upper bound r (n+1); in particular E^NP is not
  inside NEXP/poly relative to an oracle. The stage construction and the passage from oracle machines to the
  abstract predicate are not machine-checked.
- texts/proposal_census_barrier.txt: a card proposal text (1384 bytes, ASCII), if the coordinator wants one.

## Limits
- No unrelativized statement is proved. Algebrization still not examined.
- The quantitative theorem's wrapping (encoding of keys, parameter inequalities) is by hand.
