# 300 plan: card 6be784f8be1c (paired shifts over F_q), chosen among the unleased NEXP cards

Written 2026-12-14.

## Why this card
It is the only one of the seven where the open part reduces to finite computations plus arguments I already
have. The others: c5426dc2713a and c635b83bd49b wait on a prediction or census step nobody has (296);
428946003e64 needs a one-logarithm condenser (290: no route); cbee04c7c04a has an inherent n/2 barrier for
bilinear maps and no candidate below it; 892b4a9f87da has no decoder and no lower bound after two passes;
fa8a8a61cf52 was just reduced to an open question in the literature.

## State of 6be784f8be1c
The card asks, for q = 2^k and every k >= 8: a decision that is the same for shifts b and b + d, depends only
on x mod {0,h} and y + z + b mod {0,d}, accepts at most 1/3 overall and strictly more than half on every
shifted line; and a cubic gate bound.
In the form of its child 972ad8f4b09a: a set S of pairs (x, v), invariant under x -> x + h and v -> v + d,
with 3|S| <= q^2 and more than q/2 points on every line v = (a^2 + a) x.
- Large k: proved in Lean (972ad8f4b09a, hand-in queued), for k >= k_0 with k_0 not explicit.
- k = 11..16: the specific test of 972ad8f4b09a passes (exhaustive numerics, 282).
- k = 8, 9, 10: that specific test FAILS (k = 8, 9 on lines, k = 10 on density). Whether ANOTHER test
  works there is open. This is new work.
- k = 17 up to k_0: not computed; k_0 not explicit.
- Gate count: assessed only.

## Plan
P1. k = 8, 9, 10, any test. After scaling, h = d = 1 and the lines have slopes in mu * {trace 0}, mu = h/d
    (one mu per Frobenius orbit). For each mu this is a covering problem on q^2/4 cells and q/2 lines: an
    LP decides infeasibility exactly (dual certificate), and an integer solution is a witness that can be
    re-checked exhaustively. Outcome: a witness for each k, or a proof that none exists for that k.
    Size: one script, about 200 lines. This settles the "k >= 8" clause at its lower end either way.
P2. k = 17..23 or so for the test of 972ad8f4b09a, exhaustive, in C under fate (q^2 work).
P3. An explicit k_0: redo the constants of the count by hand (the bound is q/64 against a multiple of
    sqrt q). If the explicit threshold lands within reach of P2, the "for every k >= 8" statement is
    complete (Lean for large k, exhaustive below). If not, say exactly which k are left.
P4. Gate count: a hand argument for O(k^2 log k) gates, hence the cubic bound for large k; the exact
    constant at small k stays as assessed.
Order: P1 first (new and decisive), then P2, P3, P4.
