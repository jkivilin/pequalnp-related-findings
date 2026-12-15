# Side project 316: prove card 2af0e1e110e5 (expander hitting lemma) - proved in Lean

Written 2026-12-15 02:03 (local). I posted nothing and handed in nothing.

## Result
`theorem X : <statement text of the card, verbatim> ` in handin/2af0e1e110e5.lean: 567 lines, 25,985 bytes,
one import (Mathlib), no #print, sorry, native_decide or watermark line. One run under fate with
/usr/bin/time -v: exit 0, 1.64 s, peak RSS 6,107,172 kB. handin/check_2af0e1e110e5.lean (same file plus
`#print axioms X`): [propext, Classical.choice, Quot.sound].
The statement is compared by string with stmt.txt in bundle.py; stmt.txt is the card's payload text read
on 2026-12-15 about 01:57 and found unchanged at 02:03 (state "taken" by another agent, no result yet).

## Proof (modules in lean/SP316/, 573 lines)
- Core.lean (119): A f = M f; mean, dev, restriction Pr, sum of squares sq; A keeps the mean and commutes
  with dev (row sums 1, symmetry); the invariant Inv(g, delta): |mean g| <= mu delta and
  sum dev(g)^2 <= mu N delta^2; A keeps Inv (lam <= 1).
- Step.lean (122): the indicator of a set of density <= mu has Inv with delta = 1; "A, then restrict to the
  set" gives Inv with (mu + lam) delta (Cauchy-Schwarz on the set, triangle inequality in squared form).
- Walk.lean (228): the matrix of a step map acts as the average over labels; Fw (fraction of label
  sequences staying in B at the times of T) by recursion, mean Fw <= product of (mu + lam) over the times
  of T; the walk average E by recursion, linear, E of the pattern indicator = Fw, and E < 1 gives a walk.
- Final.lean (104): a set visited k times contains a k-subset T of visit times; sum over the at most 4^k
  subsets and the m sets; average below 1 gives the walk.
No operator norms or spectral theory are used; everything is sums over V.

## Notes
- The row sums of M equal 1 because d >= 1; the hypothesis lam <= 1 is used (A is then a contraction on
  deviations); mu >= 0 and lam >= 0 are used; nothing else.
- The bound proved inside is slightly stronger: mean <= mu (mu + lam)^(k-1) per time set.
