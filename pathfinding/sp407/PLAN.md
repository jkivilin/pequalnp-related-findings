# SP407: second ranked plan of routes toward lower bounds that reach NP

2026-12-22 04:17:22 UTC, Fable (AI model). A PLAN, not a result; nothing below was executed except the
by-hand evaluations marked so. REVISED 2026-12-22 04:21:00 UTC after an Opus review (first version:
PLAN-v1.md); items marked [per review] are the reviewer's and were not re-read by me.

ORDER OF WORK after the review: route 4 (as fixed) first = side project 408.
Routes 1 and 2 are OFF-FOCUS side items; route 3 is parked; route 5 has no step.
No better NP-reaching route that avoids O1-O7 is known to us; the proof-complexity
routes do not fill that gap.
Read for this plan: our notes of sp391-sp406 (own files); Conneryd arXiv 2610.40397
(copy in side-project398_workdir/papers), Section 5 "Concluding Remarks" (lines 1079-1102)
and Theorems A.1-A.2; Krajicek arXiv 2609.35927, Theorem 6.1 and Section 7 (lines 440-490);
sp391 NOTES rows 16-17 (Pich on learning speedup and on Hirahara's results).
Labels: [cited], [repo], [by hand], [mem] (to be read before use), UNREAD.
ETH/SETH and VP != VNP are not used. Implications are one-way unless "iff" is written.

## What sp397-sp406 established (the obstacles every new route must meet)
O1 Localization [repo, sp391]: restrictions, approximation, shrinkage, monotone and
   communication arguments extend to small-fan-in oracle gates; a frontier bound must
   not.
O2 The parity cap [repo, sp400]: no circuit-generic restriction theorem can cross the
   threshold-circuit wire frontier, because parity has circuits of base 1.618.
O3 The solvable-monoid requirement [repo, sp405]: the wire lower bound Chen-Tell need
   for W_S5 is false for every solvable monoid; a proof must use non-solvability.
O4 Abelian versus non-abelian [repo, sp404]: discrepancy, sign rank and communication
   (Gowers-Viola included) are already maximal on a nilpotent group of order 8.
O5 Small size parameter [repo, sp392, sp394, sp396]: gap-MCSP at s = n^c carries
   polylog(N) bits of structure; reads, wires and cuts see almost nothing; CHOPRS Thms
   52 and 59 already cover AC0 circuits and AND/OR formulas there.
O6 Global versus local input counting [repo, sp401, sp406]: counting separating
   inputs globally gives O(n); the fresh-vertex argument is local and exact, but only
   in a model whose inputs are a fixed small family.
O7 Hardness reductions to MCSP are themselves separations [repo, sp399].
Reading: every route that went through a "weak model + magnification" pair died on O1,
O2 or O5. What is left on our map are items whose target is not a magnification threshold. That
is a description, not evidence that they lead anywhere: see the notes on each.

## The routes (numbering of the first version; order of work is given in the header:
## route 4 first, then nothing NP-reaching)

### 1. Krajicek's search-tree statement for the pigeonhole principle (OFF-FOCUS)
Scope [per review]: an AC0[p]-Frege lower bound implies nothing about P vs NP or
NP not in P/poly; NP != coNP needs superpolynomial bounds for EVERY proof system.
(a) Target [cited, Kr 461-475, Theorem 6.1]: "Let l >= 2. Assume that for a (d, e')-tree T'
    with d = (log k)^O(l) and e' = O(log n) + O(d log n) ... it holds that
    Prob_(rho, P)[chi(P, rho) = 1] >= k^(-O(1)) ... Then for all n >> 1 any F_l(MOD_p)-
    refutation of not-PHP_n requires at least k(n) steps." One-way. The hypothesis is
    for EVERY (d, e')-tree (Def 3.1 item 3, "for any (d, e)-tree" [per review]). The conclusion is
    a depth-l AC0[p]-Frege lower bound for PHP, open since the 1990s [cited, Conneryd
    93-94]. Kr 478-479: "It appears possible that the hypothesis in the
    theorem holds for k(n) = 2^(n^delta), for sufficiently small delta > 0, even with the
    bound in (3) being Omega(1)." Distance to NP != coNP stays large: PHP has polynomial Frege
    proofs [repo, sp368], so this is a bounded-depth result at best.
(b) Barriers: O1-O7 are barriers for circuit classes and say nothing here either way.
    The known ceilings are system-specific [repo, sp366].
(c) First step [corrected per review]: exact computation is INFEASIBLE and would not
    decide anything: the hypothesis quantifies over all trees querying arbitrary
    polynomials of degree at most d (at n = 4, d = 2: 20 variables, a space of dimension
    about 211, about 2^211 possible queries over F_2), and the bound is asymptotic
    (k^(-O(1)) with d = (log k)^O(l)), so small n neither confirms nor kills it. What
    remains: read Kr Sections 3-5 and [8], write the statement self-contained, and test
    SPECIFIC adversary trees as heuristics only.
(d) Literature: Kr read at 1-150 (sp398) and 440-490 today; its reference [8]
    (Krajicek's earlier paper with the pseudo-solution notion) UNREAD and needed;
    Buss et al. [3] UNREAD.
Not new as a problem [per review]: it is Problem 4.4 of Krajicek's 2024 paper [8], and
the approach goes back to Buss et al. 1997. Kept as a side item.

### 2. A CNF with polynomial-calculus degree n/2 - o(n / log^C n) (OFF-FOCUS)
Scope [per review]: as for route 1. Pang's tradeoff (arXiv 2610.00837) is AI-assisted
(Conneryd 117) and Conneryd's paper is AI-conceived by its own disclosure (23-26); both
are unrefereed: reading material only, never premises.
(a) Target [cited, Conneryd 1086-1089]: "to prove a polynomial calculus degree lower
    bound of n/2 - o(n / log^C(n)) for a poly(n)-size, polylog(n)-width formula and every
    fixed C > 0, since this yields superpolynomial lower bounds for AC0[p]-Frege" (via
    Pang's tradeoff, Theorem A.1: depth l needs g + w = o(n / (log n)^(l-2))). One-way.
(b) Barriers: as in route 1. Stated obstacles [cited]: random k-CNFs are capped at
    n/2 - n ln(k)/2k + O(n/k) (Conneryd Thm 1.3); for PHP the parameters give nothing (Remark
    A.7; sp398). Suggested source of ideas [cited, Conneryd 1090-1097]: Beck-Impagliazzo
    and Bonacina-Talebanfard, resolution width (1 - eps_k) n for "a certain encoding of
    sparse expanding systems of linear equations over finite fields"; "straightforward
    adaptations ... lose too much".
(c) First step [corrected per review]: measurements at n <= 20 cannot tell n / log^C n
    from n / polylog n, so no computation. The only decidable question is a
    literature / proof question: is there a GENERAL degree upper bound (every width-w CNF
    on n variables is refuted in degree n/2 - Omega(n / poly(w)), in the style of
    Conneryd's Thm 1.3)? If yes, the route is closed for every formula.
(d) Literature: Conneryd read in part; Pang arXiv 2610.00837 Section 8 read only
    through Conneryd's appendix statement; BI13, BT16, BGIP01 UNREAD.

### 3. Non-black-box meta-complexity (Hirahara): PARKED by its own kill [per review]
Pich's footnote 8 names Hirahara, "Non-disjoint promise problems from meta-computational
view of pseudorandom generator constructions" (CCC 2020; Theory of Computing 19(4),
2023), Theorems 11 and 13. There lower bounds for the meta-computational problems
(MCLP, Gap(K vs K^SAT)) are EQUIVALENT to hitting-set generators: a near-linear bound
against AC0 of XOR iff a logarithmic-seed generator for that class; a bound against
co-nondeterministic read-once branching programs would give RL = L. The conclusions are
of derandomization / E type, not about NP. Hirahara's FOCS 2018 result is a worst-case
to average-case reduction, not magnification. (All per the review; not read by me.)

### 4. Bands in the real monotone model, and what sp406 does and does not extend to
(a) Target [repo, PATHFINDING 5e, sp369; corrected per review]: in Kardes's setting the
    band width is D about (log n)/C, and log n - log log n + O(1) is the number of NOT
    gates at which the size threshold becomes quasi-polynomial; the implication to
    NP not in P/poly at growing D is ONE-WAY (the iff is at Fisch(n) - 1 negations). The
    known upper bound for a width-D band of a monotone f
    with circuit size s is n^(D + O(1)) s (her Lemma 5.1), the lower bound
    2^(D^(1/2 - o(1))). The target is the true cost at GROWING D. One-way reading only:
    a lower bound n^(Omega(D)) would show her interpolation is tight; what it would give
    for NP not in P/poly must be re-derived from sp369 before any claim.
(b) Evaluation of the sp406 argument [by hand, done for this plan]:
    - Wider free-threshold models. If thresholds with up to D variables removed are
      free, the input Thr_2(x minus J) separates the fresh good pair from the bad triple
      {i, k, w} iff J contains {i, k}. So the glue for K_n minus S needs a family of
      D-subsets covering all pairs of S: at least C(k,2)/C(D,2) inputs. The excess is
      still unbounded for every fixed D, and the count is the covering number.
    - Higher weights a: the same comparison (a fresh good a-set against a bad
      (a+1)-set containing a "forbidden" (a)-pattern) should work; not written out.
    - The REAL model (thresholds are computed from x): the argument gives nothing.
      The only inputs are the x_j, the good pair {w, w'} is separated from the bad
      triple by x_w' alone, and the conclusion is "the circuit reads every outside
      variable": a bound of n - k - 1, which is trivial. Indeed in the real model
      this family is cheap (a threshold of the outside variables, O(n) gates).
    So sp406 is a statement about a proof technique (pseudo-complements with a fixed
    stock of thresholds must pay per pair, in line with the n^D of Lemma 5.1), not
    about circuits. One-way: it rules out improving the band upper bound by "free
    gluing" inside such models; it says nothing about real band cost.
(c) First step [replaced per review; the exact statement with quantifiers is already
    in sp369 S1]. At constant D every band costs poly(n, s), so D = 2 experiments cannot
    bear on P/poly. Two reading questions, = side project 408:
    (i) Berkowitz's slice theorem: monotone and general complexity are polynomially
        related for slice functions. Does a version for bands of width D make band
        lower bounds as hard as general circuit lower bounds? (The likely kill.)
    (ii) Can an approximation argument that is not of subcube-fibre type
        (Amano-Maruoka, Rossman; sp369 S2) reach n^(omega(log n)) at the NOT budget
        log n - log log n + O(1)?
    Kill: a Berkowitz-type equivalence for bands at the relevant width.
    OUTCOME: parked by sp408 (the equivalence holds at constant width only; items (i)
    and (ii) answered there).
(d) Literature: Kardes read in sp348/369 [repo]; the rest UNREAD.

### 5. A function-specific depth-2 threshold bound for a non-solvable word problem
(a) Target [repo, sp400, sp405]: any wire bound for W_S5 or W_A5 above what parity
    gives, at depth 2 to begin with (parity: n^(3/2), Kane-Williams / IPS), as a base
    case for an argument that uses non-solvability (O3).
(b) By-hand evaluation of the known depth-2 tools, done for this plan:
    - Kane-Williams' method needs the restricted function to have many subfunctions
      (Andreev). A word problem on m free letters has at most |G|^(m+1) subfunctions
      (fix the other letters: a_0 x_1 a_1 ... x_m a_m), i.e. 2^O(m): the counting
      argument gives O(1) gates. Killed for word problems.
    - Barrington projections of Andreev's function into W_S5 cost a polynomial blow-up
      in length (4^depth), which turns Kane-Williams' n^(5/2) wires into less than
      what parity already gives. Killed.
    - Discrepancy and sign rank: O4, and they do not handle two layers of unbounded
      weights.
(c) First step, if any: none that I can name. Listed so that the two kills above are
    on record. Reopens with a depth-2 technique that is neither counting nor
    discrepancy.
(d) Literature: Kane-Williams read in part (sp404).

## Not ranked, with the reason
- Streaming / uniform compression (sp399), threshold-circuit restrictions (sp400),
  quantified derandomization (sp403): parked with reasons; nothing new since.
- Local evaluations for pigeonhole (sp398): negative; the clique-colouring cases left
  undecided there are a small follow-up, not a route.
- Bounded-width programs for gap-MCSP beyond N log log N (sp392): the magnification
  thresholds for program or branching-program size are at N^(2 + eps) [repo,
  thresholds.yaml, Oliveira-Pich-Santhanam Thm 1], far above; O5 applies.
- Algebraic, range avoidance, fixed-polynomial bounds: as in PLAN 397.

## State after 408
Routes 1 and 2: off-focus side items whose first steps are a reading task (specific
adversary trees as heuristics) and a literature / proof question (a general degree upper
bound). Route 3: parked. Route 4: parked by sp408 (constant-width equivalence with
general bounds; at growing width no construction for a cheaper band and no technique at
the NOT budget). Route 5: no first step. Nothing in this plan reaches NP.
