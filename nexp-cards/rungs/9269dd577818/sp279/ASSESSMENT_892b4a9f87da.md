# 892b4a9f87da (adaptive existential tests): assessment after reading

Written 2026-12-14. I read the card, its thread and our posted finding. No new result. Everything here is by
hand and was not checked by a script or in Lean. My tools from 276 to 284 and from the other card do not apply.

## The question in one normal form
A test with existential paths of depth T = 2^a is an OR of terms, each term fixing at most T cells of the
matrix (zeros or ones); tests are chosen adaptively, Q = 2^(2a) of them. The decoder, for a row with at most
B = 2^(r - 4s) zeros, may try at most 2^(2s) columns (s advice bits, 2^s probes).

## What is already fixed (our posted finding, re-derived)
- A column chosen at random is a one in each eligible row with probability at least 1 - 2^(-4s), so greedy over
  the eligible rows alone gives one pool of at most about 0.625 n columns for the whole matrix. The decoder
  could try all of it. So neither information nor the decoder's budget is the obstacle.
- The obstacle is selection. "Pool C is good" is a statement about eligible rows only, and eligibility is a
  statement about more than B cells of one row, far beyond a term of width 2^a.

## Three observations that narrow where an argument has to live
1. A term can find a one in an eligible row but cannot use a prescribed one. For any fixed set X of at most B
   cells of row i, an eligible row can be zero on X. So a term helps with row i only through columns it leaves
   free, and then a row whose ones are just those the accepted term used satisfies the same term. On a single
   term, an eligible row and a row with 2^a well placed ones look the same.
2. Hence every strategy that is correct must also behave sensibly on such imitating rows, and it is not
   required to serve them. All selection rules I can state (fewest misses, most rows covered, most rows
   all-ones on a pool) are steered by blocks of imitating rows: block j concentrated on its own columns and
   larger than the number of eligible rows still unserved. With few eligible rows per group this costs the
   adversary few rows. This is the "late plateau" of our finding in general form.
3. The count that decides it. A selection rule proceeds in rounds, each adding one column to the candidate
   list of a group; the decoder can afford 2^(2s) rounds. The adversary needs 2^(2s) blocks per group, each
   larger than the unserved eligible rows of that group, and one eligible row avoiding the chosen columns
   (2^(2s) zeros, far below B). A group has at least 2^(a/2) rows, and 2^(a/2) is far above 2^(2s), so the
   rows are there. So against round-based rules the adversary appears to win; what is missing for a lower
   bound is a proof that every strategy is, in effect, round-based (the author's weight argument in the card
   aims at exactly this and I did not audit it).

## A smaller question that would decide the direction
One group only: R rows, R = 2^(a/2), at most one eligible row, the others arbitrary; tests are ORs of terms of
width 2^a on this group; n^7 adaptive tests; the decoder may try 2^(2s) columns for its row. Does a strategy
exist? If yes, the full card very likely has a scheme (repeat per group; there are enough test bits for n^7 per
group of this size). If no, the argument should extend, because the full card only adds rows.
I do not know the answer. A proof of "no" needs an invariant that survives adaptivity; a proof of "yes" needs
a selection rule that imitating rows cannot steer, for instance one in which a block is used up by the test
that it steers.

## Status
Not settled, not sharpened. The single-group question above is the one thing I would hand to whoever takes
the card next.
