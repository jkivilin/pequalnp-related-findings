# Side project 313: two items from the open NEXP cards (assigned by the coordinator by message)

Written 2026-12-15 00:00 (local). I posted nothing.

## 1. Check of the finding of 12-14 19:42 on 428946003e64
Text: texts/check_428946.txt (1,997 bytes, ASCII). Script avg_fraction.py (python3 -I, ALL PASS).
- The union-bound step from one subspace to pairs cannot hold over F2 with exactly r output bits: a rank-r
  map serves exactly 2^(r(m-r)) of the [m r]_2 subspaces (brute force for (m,r) = (3,1), (4,1), (4,2), (5,2)),
  so some U has at most a 0.457 (m=4, r=2) ... 0.289 fraction of good maps. Not needed: separate lists give
  the repair A + X Y^T (by hand, after theforkist's finding of 17:31).
- r = O(sqrt m) holds given the cited theorem; the cited paper was NOT found in one web search.
- The large-rank step needs E to require exponential-size circuits; existence of a hard function is not
  enough for a 2^(O(m)) construction.

## 2. Toy search for the one-group question on 892b4a9f87da
Script toy_group.py (python3 -I; run under fate, 8G cap, 100 s per case). Model: g x u matrix, a row is
eligible with at most b zeros, q adaptive tests that are ORs of terms fixing at most w cells, the decoder
names L columns per row. Exhaustive over all tests.
Width 1, b = 1, L = 1 (and one case b = 2, L = 2):

| g x u | b, L | all matrices | at most one eligible row |
|---|---|---|---|
| 2 x 2 | 1, 1 | 2 | 1 |
| 2 x 3 | 1, 1 | 2 | 2 |
| 2 x 4 | 1, 1 | 2 | 2 |
| 2 x 4 | 2, 2 | 2 | 2 |
| 3 x 2 | 1, 1 | 3 | 1 |
| 3 x 3 | 1, 1 | not decided by the run at q = 2 (time limit) | 3 |
| 4 x 2 | 1, 1 | not decided by the run at q = 3 (time limit) | 1 |

- Reading: with u >= 3 columns the least number of width-1 tests equals the number of rows g in every decided
  case, with or without the promise: no sharing between rows at these sizes. (With u = 2 the promise makes
  the instance degenerate: at most one row is non-zero.)
- By hand: q <= g always for b = 1, L = 1 (test "cell (i,1) is 0" per row). The promise instances are a
  subset, so 3 x 3 without the promise needs at least 3 tests, hence exactly 3. For 4 x 2 the run shows no
  strategy with 2 tests; 3 is open, 4 suffices.
- Limits: width 1 only. Width 2 was not searched: the number of distinct tests passes the cap of 300,000
  already at 2 x 3 (the one width-2 case that ran, 3 x 2 with the promise, is degenerate). b and L are 1 or
  2. Probes in other rows are not modelled. These sizes say nothing firm about the card's parameters, where
  width 2^a is large and the decoder has 2^(2s) candidates; they only show the imitation effect in the
  smallest setting: an ineligible row forces the same answers as an eligible one.
