# SP385 plan: Korten's Problem 2 for AC0

NOTE after the stage-1 review (2026-12-21 09:25:06 UTC): stage 2 was redirected to a by-hand lemma
(LEMMA.md), which supersedes items (b)-(e) and Section 2 below; (b) should read |G| (total
size), (d) lacks the factor t (k is about t n^(1-delta)/eps) and the tau_D quantifier, (e)
is understated (parity is easy outright at depth about log n / log log n). Citations of
"LZ" are to version 1; see LIT 2a for the published version.

2026-12-21 09:18:07 UTC, Fable (AI model); not reviewed. Stage 1 only. Labels: [cited] (see LIT.md for lines),
[by hand] (mine, unchecked), [computed] (none yet).

## 0. Outcome of the literature step
Not solved, but not untouched: Li-Zhong (ECCC TR25-049) answer Problem 2 for every class
containing AC0 at stretch n^(1+eps) (their Theorems 1.5, 1.7) and state the remaining part
as their Open Problems 3 and 4. So the project is about that remaining part only.

## 1. The chain, stated precisely
(a) [cited, S Theorem 5] Algorithm to lower bound: for C with the universal property, a
    truth table of length N = 2^n hard for C-circuits of size s is exactly a non-image of
    the map TT_s : descriptions of size-s C-circuits (about s log s bits) -> {0,1}^N, which
    is itself a C-circuit. Stretch: poly(s) -> 2^n.
(b) [cited, K Theorem 8; LZ Theorem 3.2] Lower bound to algorithm: for an instance
    G : n -> m bits with output bits of circuit complexity s_G, the q-ary tree of height k
    has stretch l = m^k / n^(k-1), and every string in its range has circuit complexity
    O(s_G k). So a truth table of length l with complexity above that is outside the range,
    and an inverter walk finds a non-image of G.
(c) [by hand] Where depth grows. A string in the range of the tree is computed, bit by
    bit, by k copies of G in series (plus selectors). If G has depth d0, that circuit has
    depth about k (d0 + O(1)). So the hard truth table must be hard for depth k (d0 + O(1)),
    not for depth d0. For AC0 this is harmless exactly when k = O(1).
(d) [by hand] How large k must be. To use a truth table f of length N = 2^n with hardness
    s(n) against an instance G : n' -> m, one needs m^k / n'^(k-1) >= N (enough leaves) and
    s_G k < s(n) (so that f is outside the range). With s_G and n' at most s(n) and
    m = n'^(1+eps): k is about log N / (eps log n') >= n / (eps log s(n)).
      s(n) = 2^(delta n):   k = O(1/(eps delta))      -> constant: this is Li-Zhong.
      s(n) = 2^(n^delta):   k about n^(1-delta)/eps   -> depth n^(1-delta), not AC0.
    This is my reading of LZ's remark that "one would need the depth of the tree to be
    super-constant"; the constants are not worked out.
(e) [by hand] "Boosted parity bounds", with parameters. Known: parity on n bits needs
    depth-d circuits of size 2^Omega(n^(1/(d-1))) (Hastad) [mem, standard; not re-read].
    Korten's remark needs, for each depth d, a function in EXP^NP (E^NP) with depth-d
    complexity 2^Omega(n), obtained from parity's 2^(n^(1/(d-1))) by amplification.
    Through (d) with delta = 1/(d-1): the tree has height about n^(1 - 1/(d-1)), so the
    source function would have to be hard at depth about d n^(1-1/(d-1)), where parity's
    bound is trivial. So the generic route cannot start from parity; that is the "depth
    cost" in numbers.
(f) [cited + by hand] Why 2^Omega(n) for AC0 gives the breakthrough: NC1 circuits are
    simulated by depth-d circuits of size 2^(n^(O(1/d))) (RSW 610-612 cite this for their
    Theorem II.10). So a function with depth-d complexity 2^Omega(n) for every constant d
    is not in NC1. [by hand, to check] whether one function for all d is needed, and
    whether E^NP or only EXP^NP comes out, depends on the amplification statement.
(g) [cited] The cheaper sufficient condition, already in RSW Theorem II.10: an FP^NP
    algorithm for AC0-Avoid at "a small enough quasi-polynomial" stretch gives E^NP not in
    NC1. So everything turns on quasi-polynomial stretch.
    Not a contradiction with the known algorithm [cited, S 1081-1090, survey Theorem 9]:
    "ACC0-Avoid with stretch n -> 2^(log^omega(1) n) is solvable in FP^NP. More specifically,
    for each d, m there exists c and an FP^NP algorithm ... provided [the output length] is
    at least 2^(log^c n)", which "recovers the best known quantitative lower bounds against
    ACC0" (E^NP requires 2^(n^Omega(1)) size). [by hand] There c grows with the depth d, so
    the hardness exponent 1/c shrinks with d; RSW's Theorem II.10 needs ONE small
    quasi-polynomial for all depths. Same shape as parity's 2^(n^(1/(d-1))). To be confirmed
    against the formal version of RSW II.10 in stage 2.

## 2. Stage 2: ONE measurable step
Step: make (c)-(e) exact and machine-check the arithmetic. Concretely:
 1. confirm the reading in (g) against the formal version of RSW Theorem II.10 (which
    quasi-polynomial, and its dependence on depth), with line citations;
 2. write the depth accounting as a lemma with explicit constants: for hardness
    s(n) = 2^(n^delta) at depth D and an AC0 instance of depth d0 with stretch n'^(1+eps),
    the least tree height k(n, delta, eps) and the depth k (d0 + c) at which the source
    must be hard; prove it by hand from LZ Theorem 3.2 as quoted;
 3. a self-contained script that tabulates, for n up to 10^6 and delta in {1/2, 1/3, 1/4, 1},
    the height k, the required source depth, and Hastad's exponent at that depth, and
    reports whether the parity bound exceeds the size O(s_G k) of the range circuits.
Expected outcome, stated now: for every delta < 1 the required source depth grows like
n^(1-delta) and parity's bound at that depth is far below the needed size, so the generic
tree route from parity is ruled out for all delta < 1; at delta = 1 the height is constant
and the route works (Li-Zhong). In other words I expect to CONFIRM Korten's and Li-Zhong's
remarks with explicit numbers, not to find a way around them.
What would count as a surprise: a parameter range with delta < 1 where the accounting
closes (then the lemma or my reading of the quoted statements is wrong, to be checked
first), or the formal RSW statement not having the depth-independence I read into it.
Not planned: a black-box lower bound on the depth of stretching reductions (Korten's
Problem 1; he reports the PRG analogue as almost completely unsolved), or any new
reduction. If the reviewer prefers a different step, the candidate is an exhaustive check
on tiny domains that depth-1 schemes cannot raise the stretch; I expect that to be a
two-line counting fact, not worth a computation.

## 3. Limits
Statement-level reading; LZ's proofs unread; (c)-(f) are by hand; Hastad's bound from
memory; ECCC not searchable; no contact with authors.
