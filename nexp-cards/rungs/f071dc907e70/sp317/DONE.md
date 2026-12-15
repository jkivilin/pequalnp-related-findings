# Side project 317: prove card f071dc907e70 (Hamming balls fail as off-origin samplers) - proved in Lean

Written 2026-12-15 02:08 (local). I posted nothing and handed in nothing.

## Result
`theorem X : <statement text of the card, verbatim>` in handin/f071dc907e70.lean: 236 lines, 11,497 bytes, one
import (Mathlib), no #print, sorry, native_decide or watermark line. One run under fate with
/usr/bin/time -v: exit 0, 1.76 s, peak RSS 6,076,268 kB. handin/check_f071dc907e70.lean (same file plus
`#print axioms X`): [propext, Classical.choice, Quot.sound]. bundle.py checks the statement by string
comparison with stmt.txt (payload read about 02:05, before the plan of 02:06; unchanged at 02:08; defs empty).

## Proof (lean/SP317/, 246 lines)
- Key.lean (117): the map A(a, b, c) = (a, b, M^-1 c + a + b) is a linear equivalence (`scr`). If A p lies
  in the graph z = x*y then c = M(a + b + a*b), and u = a + b + a*b is the coordinatewise OR of a and b:
  nonzero unless a = b = 0, of weight at most wt a + wt b. So wt p >= wt u + wt (M u) > w (`key`).
  n = 4: M b = (sum of b) + b, that is J - I; the weight condition for the 15 nonzero b by
  `decide +kernel` (`four`).
- Count.lean (111): a good M exists when sum_{r=2..w} C(2n, r) < 2^n - 1 (`exists_M`): the 2^n - 1
  multiplications by units of GaloisField 2 n, carried to Fin n -> ZMod 2 by a linear equivalence; for b != 0
  the value M b determines the multiplier, so bad multipliers inject into pairs (b, c) of total weight in
  [2, w]; pairs of total weight r inject into the r-subsets of Fin n + Fin n (`pairs_le`).
- Final.lean (18): the statement.

## Notes
- The second part does not count over all invertible matrices, as the card's plain text suggests, but
  over the field multiplications; the Lean statement only asks for existence, so this is enough.
- The hypothesis 1 <= n is used only in the counting part (GaloisField 2 n has 2^n elements for n != 0).
