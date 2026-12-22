# SP407: second ranked plan of routes toward lower bounds that reach NP

2026-12-22 04:17:22 UTC, Fable (AI model). A PLAN, not a result; nothing below was executed except the
by-hand evaluations marked so. Not reviewed.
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
O2 or O5. What is left are routes where the target is not a magnification threshold:
proof complexity (targets are systems, not circuit classes) and non-black-box
meta-complexity. They are ranked first.

## Ranking (by expected information from the first step)

### 1. Krajicek's search-tree statement for the pigeonhole principle
(a) Target [cited, Kr 461-475, Theorem 6.1]: "Let l >= 2. Assume that for a (d, e')-tree T'
    with d = (log k)^O(l) and e' = O(log n) + O(d log n) ... it holds that
    Prob_(rho, P)[chi(P, rho) = 1] >= k^(-O(1)) ... Then for all n >> 1 any F_l(MOD_p)-
    refutation of not-PHP_n requires at least k(n) steps." One-way. The conclusion is
    a depth-l AC0[p]-Frege lower bound for PHP, open since the 1990s [cited, Conneryd
    93-94]. Kr 478-479: "It appears possible that the hypothesis ... holds for
    k(n) = 2^(n^delta)". Distance to NP != coNP stays large: PHP has polynomial Frege
    proofs [repo, sp368], so this is a bounded-depth result at best.
(b) Barriers: O1-O7 are about circuit classes; none applies to proof size as such. The
    known ceilings are system-specific [repo, sp366]. Why plausible: the hypothesis is
    a finite combinatorial statement about trees querying linear maps on low-degree
    polynomials over F_p, exactly the kind of object we can compute with.
(c) First step (a day): read Kr Sections 3-5 (UNREAD: definitions of (d, e')-trees,
    Omega(n, d), Res(n, d), chi) and write the hypothesis as a self-contained statement;
    then compute it exactly for the smallest n, d, p (own code, exact arithmetic over
    F_p, under fate).
    Success: the statement in checkable form plus small-case values consistent with a
    bound k^(-O(1)), or a proof for d = 1. Kill: small cases violate the shape (the
    probability drops faster than any fixed power), or the statement needs objects
    too large to compute even at n = 3, 4.
(d) Literature: Kr read at 1-150 (sp398) and 440-490 today; its reference [8]
    (Krajicek's earlier paper with the pseudo-solution notion) UNREAD and needed;
    Buss et al. [3] UNREAD.
Why first: an open problem with a concrete finite hypothesis, new (Sep 2026), and in
the one line where none of O1-O7 applies.

### 2. A CNF with polynomial-calculus degree n/2 - o(n / log^C n)
(a) Target [cited, Conneryd 1086-1089]: "to prove a polynomial calculus degree lower
    bound of n/2 - o(n / log^C(n)) for a poly(n)-size, polylog(n)-width formula and every
    fixed C > 0, since this yields superpolynomial lower bounds for AC0[p]-Frege" (via
    Pang's tradeoff, Theorem A.1: depth l needs g + w = o(n / (log n)^(l-2))). One-way.
(b) Barriers: as in route 1. Stated obstacles [cited]: random k-CNFs are capped at
    n/2 - n ln(k)/2k (Conneryd Thm 1.3); for PHP the parameters give nothing (Remark
    A.7; sp398). Suggested source of ideas [cited, Conneryd 1090-1097]: Beck-Impagliazzo
    and Bonacina-Talebanfard, resolution width (1 - eps_k) n for "a certain encoding of
    sparse expanding systems of linear equations over finite fields"; "straightforward
    adaptations ... lose too much".
(c) First step (a day): read Bonacina-Talebanfard and Beck-Impagliazzo (UNREAD) for
    the encoding; compute exact polynomial-calculus degree over F_2 and F_3 for the
    smallest instances of that encoding and of two controls (random k-CNF, Tseitin),
    as a function of n, with our own linear algebra (the sp345 machinery).
    Success: a family whose measured degree deficit n/2 - deg grows more slowly than
    for random k-CNF at the same n. Kill: a general upper bound (any width-w CNF on n
    variables is refuted in degree n/2 - Omega(n / poly(w)), in the style of Conneryd's
    Thm 1.3), which would close the route for every formula, or exact degrees
    unreachable beyond n about 20.
(d) Literature: Conneryd read in part; Pang arXiv 2610.00837 Section 8 read only
    through Conneryd's appendix statement; BI13, BT16, BGIP01 UNREAD.

### 3. Non-black-box meta-complexity: Hirahara's statements that escape locality
(a) Target [repo, sp391 row 17, from Pich]: Hirahara's magnification for
    meta-computational circuit lower-bound problems, for which "the locality barrier
    does not apply", with the caveat "we do not have any interesting lower bound for
    MCLPs either". The exact statement, hypothesis and conclusion are UNREAD by us.
(b) Barriers: O1 is said not to apply (Pich's words, not checked); O7 warns that
    anything phrased as hardness of MCSP is a separation in disguise; relativization:
    Hirahara's non-black-box reductions are the known non-relativizing tool here [mem].
(c) First step (half a day): find and read the MCLP paper's main theorem (title to
    be located from Pich's footnote 8; arXiv/ECCC, else ask the user) and write
    hypothesis => conclusion with quantifiers; then list the weakest model for which a
    lower bound on an MCLP is open.
    Success: a hypothesis about a model where we have a working technique (bounded-
    width programs as in sp392, or formulas). Kill: the weakest open case already
    needs general circuit lower bounds, or the conclusion is about E or NEXP only.
(d) Literature: UNREAD except Pich's two sentences.

### 4. Bands in the real monotone model, and what sp406 does and does not extend to
(a) Target [repo, PATHFINDING 5e, sp369]: Kardes's equivalence needs band width D
    about log n - log log n; the known upper bound for a width-D band of a monotone f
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
(c) First step (a day): at constant D every band costs poly(n, s), so D = 2
    experiments cannot bear on P/poly. The step is therefore a clarification plus a
    search: (i) write, from sp348/sp369 and Kardes's paper, the exact statement a
    real-model lower bound must have (which f, which D(n), which size) to give NP not
    in P/poly, with quantifiers; (ii) literature on slice and multi-slice functions
    (Wegener's book ch. 6, Dunne; UNREAD) for any lower bound on bands.
    Success: a target statement that a monotone lower-bound method (approximation,
    sunflowers) could in principle address, with the localization status of that
    method from sp391 row 9 taken into account. Kill: the required statement is
    itself equivalent to NP not in P/poly with no weaker intermediate (then the
    equivalence gives no leverage, as with MINnKT in sp353-356).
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

## What I am unsure of
Routes 1 and 2 are both "compute small cases of a 2026 open problem"; which is more
tractable depends on definitions I have not read (Krajicek's trees; the
Bonacina-Talebanfard encoding). Route 3 is a pure reading step and could turn out to be
the most informative or empty. Route 4's kill may well trigger.
