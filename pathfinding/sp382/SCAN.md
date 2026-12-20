# SP382: "eccentric routes" scan

2026-12-20 14:55:36 UTC, Fable (AI model); reviewed by another AI model (Opus), which read the BGM paper in full;
its corrections are applied (2026-12-20 14:59:29 UTC) and marked [per review]. A scan with a ranked shortlist, NOT a proof attempt.
Honest status of sources: this scan rests on four web searches (result snippets) and on
memory. NO paper was read for it. Labels: [snip] = stated in a search-result snippet of
today (paper not read); [mem] = from memory, not checked; [ours] = our own earlier
projects; [by hand] = my judgement. Every arXiv number below is from a snippet and must
be read before anything is built on it. Nothing here is a step toward P != NP, and for
every field my expected outcome of the first step is negative or neutral; that is said
field by field.
Earlier coverage [ours]: PATHFINDING has magnification, meta-complexity, the algebraic
route and GCT, proof complexity, KRW (5f). It has nothing on rigidity, the overlap gap,
descriptive complexity or topology.

## (a) Statistical physics: the overlap gap property (OGP)
1. Math it brings. Solution-space geometry of random instances: at some densities near-
   optimal solutions come in clusters with a forbidden band of pairwise (or m-wise)
   overlaps; an interpolation argument then shows that any STABLE algorithm fails.
   [snip] Gamarnik-Sudan introduced it; Bresler-Huang (arXiv 2106.02129): low-degree
   polynomial algorithms cannot find satisfying assignments of random k-SAT above a
   density about 4.911 2^k log k / k, covering message passing and local algorithms;
   Gamarnik-Jagannath-Wein (arXiv 2004.12063) include low-depth Boolean circuits: [per
   review] for large independent sets in sparse random graphs G(n, d/n), search version,
   depth log n / ((1+eps) log log n); not for p-spin; sharp OGP thresholds (arXiv 2309.09913).
2. Barriers. The statements are average-case, for SEARCH, against algorithm classes
   defined by stability. They do not relativize or naturalize in the usual sense because
   they are not circuit-class separations at all. The obstacle is different and decisive
   [mem]: OGP is not a hardness certificate. Random XOR-SAT has the same clustered
   geometry and is solved by Gaussian elimination, an unstable algorithm; there are other
   "easy problems with OGP" [mem]. So no route from OGP to "no polynomial-time algorithm".
3. Tried / stopped. Stable, local, low-degree, low-depth: yes. General circuits or
   decision problems: nothing known to me.
4. First step (compute + Lean). Formalize the core interpolation lemma as pure
   combinatorics ("a path of inputs, an L-Lipschitz map into {0,1}^n, and a forbidden
   overlap band imply the map's outputs cannot all be solutions") in Lean, and compute
   the overlap spectrum of solution pairs for random 3-XOR-SAT against 3-SAT at n <= 40.
   Expected: the lemma formalizes in a few hundred lines; the data show the same band
   for XOR-SAT, illustrating the obstacle rather than removing it.
Evasion plausibility: low. First step: clear.

## (b) Matrix rigidity
1. Math it brings. Valiant 1977: a matrix A is (r, s)-rigid if changing fewer than s
   entries cannot bring its rank to r or below; [snip] rigidity n^(1+eps) at rank delta n
   implies that x -> Ax has no linear circuits of linear size and logarithmic depth;
   almost all matrices are that rigid. Survey: Ramya, "Recent progress on matrix
   rigidity" (arXiv 2009.09460) [snip].
2. Barriers. The target is modest (linear circuits, size O(n), depth O(log n)), so it is
   far from NP against P/poly: at best a first superlinear bound for an explicit linear
   map. Natural proofs [by hand]: "rigid" is a large property but not obviously
   constructive (deciding rigidity is hard [mem]), so the barrier does not clearly bite.
   Relativization: not applicable to a combinatorial matrix property. Locality: not a
   magnification route.
3. Tried / stopped. [snip] Best explicit bound about (n^2/r) log(n/r), trivial at
   r = Theta(n). The natural candidates fell: Alman-Williams 2017 (Hadamard not rigid
   enough), Dvir-Edelman and Dvir-Liu 2019 (Fourier and related families); explicit rigid
   matrices exist in P^NP through PCPs (Alman-Chen; Bhangale-Harsha-Paradise-Tal, arXiv
   2005.03123), [per review] only infinitely often and at rank 2^(log N/Omega(log log N)),
   not in Valiant's regime rank delta N; Kronecker-product and depth-2 linear circuit
   connections (arXiv 2102.11992); Dvir-Edelman, rigidity and the Croot-Lev-Pach lemma
   (arXiv 1708.01646).
4. First step [corrected per review]. Exact rigidity tables with certificates, over Q
   (or R), not over F_2: over F_2 the Sylvester / inner-product matrix has rank at most
   log N and the +-1 Hadamard matrix reduces to the all-ones matrix, so the F_2 version I
   first wrote was ill-posed; and Alman-Williams's non-rigidity is asymptotic, not
   visible at order 16. Candidates: generic small matrices over F_2 (the maximum over ALL
   n x n matrices for n <= 5, circulants up to order 12), and rational rigidity of small
   Hadamard matrices only if a rank-over-Q certificate method is settled first.
   Expected: certified small tables; no asymptotic content.
Evasion plausibility: moderate for natural proofs, but the conclusion is weak and the
field is heavily worked. First step: very concrete, and it fits our tools.

## (c) Descriptive complexity and the order problem
1. Math it brings. Fagin: NP is existential second-order logic. Immerman-Vardi: on
   ORDERED structures P is least fixed-point logic [mem]. So P != NP is a statement about
   two logics on ordered finite structures. Without order: fixed-point with counting
   fails on Cai-Fuerer-Immerman graphs [mem]; [snip] rank logic is separated from P
   (Lichter, arXiv 2104.12999); Choiceless Polynomial Time is the main surviving
   candidate, with lower bounds via symmetric XOR-circuits (arXiv 2302.05426) and
   symmetry limits (arXiv 2401.07147); "no decision problem in P has been shown to be
   undefinable in CPT" [snip].
2. Barriers. All the strong inexpressibility tools (games, locality theorems) work on
   UNORDERED structures; with a built-in order and arithmetic they collapse, and
   first-order logic with arbitrary numerical predicates is exactly AC0 [mem]. So on the
   structures where the question lives, the method IS circuit complexity and inherits
   its barriers. Results for unordered structures separate logics from P, not P from NP.
3. Tried / stopped. Thirty years of capturing-P work; the frontier is CPT on unordered
   inputs. Nothing on ordered structures beyond what circuit complexity gives.
4. First step. Compute the exact k-pebble (counting) game outcome on small CFI pairs and
   formalize one indistinguishability instance in Lean. Expected: reproduces textbook
   facts; no leverage on ordered structures.
Evasion plausibility: low (it re-enters circuit complexity). First step: clear but
not connected to the target.

## (d) Topology and algebraic geometry of solution spaces
(Rewritten after the review, which read Bjoerner-Goresky-MacPherson in full; I have still
not read it. Everything about BGM below is [per review].)
1. Math it brings. Bjoerner-Lovasz-Yao and Bjoerner-Lovasz (J. AMS 1994) [snip]: size
   and depth of LINEAR decision trees bounded below by Betti numbers / Moebius functions
   of subspace arrangements; Ben-Or [mem]. For Boolean functions: BGM, "Topological
   aspects of Boolean functions", arXiv 2205.14424, Pure Appl. Math. Q. 20 (2024)
   1029-1063. Their complexity CC uses AND/OR gates of fan-in 2 and FAN-OUT 1 with NOT
   free: it is De Morgan FORMULA size (leaves minus one), not circuit size. Two Betti-sum
   invariants of f: beta(f) ("red-corner" model) and gamma(f) (subspaces model). Main
   Theorem 1.1: they are invariant under permutations and negations, multiplicative on
   disjoint AND/OR, and gamma <= 2^n for read-once functions. PV(f), the product of
   valences, is a minimum over formulas, not a truth-table invariant; inequality (2.1),
   CC(f) + 1 >= n PV(f)^(1/n), is plain AM-GM. The link to lower bounds is only
   Conjecture (2.2): PV >= gamma(f). If it holds, parity needs formula size about n^2/5.
2. Barriers. By the authors' own remark, experiments suggest parity maximises beta and
   gamma, so "these models fail to detect exponential complexity": the best this can give
   is about n^2 for formulas, which is known. Evasion: nil. (My first version said "at
   most linear" and "circuits"; both were wrong.)
   An unrefereed 2025 preprint (arXiv 2510.17829) claims a "homological separation of P
   from NP"; a claim, not a result, not a premise.
3. Tried / stopped. Decision trees: sharp results. Formulas: a conjecture that would give
   a quadratic bound.
4. First step [reframed per review]. For all 65,536 four-input functions compute gamma,
   beta, PV and the exact De Morgan formula size (leaves), and test Conjecture (2.2)
   exactly. Either it holds on all of them (evidence, with a certified table) or there
   is a counterexample, which would refute a published conjecture. Needs: the paper read
   first; an implementation of two Betti-sum computations; exact formula sizes for n = 4
   (a dynamic programme over truth tables, cheap). Expected: no counterexample at n = 4.
Evasion plausibility: nil for P vs NP (authors' own remark). First step: sharp, small,
and decisive about one published conjecture.

## (e) Computation-led exploration (our own strength)
1. Math it brings. Exact small-case data: [ours] the 376 library (exact AND/OR/NOT sizes
   of 4-input functions), exact synthesis tools (379), LP searches for potential
   functions in gate elimination (346, the "four n" limits), Lean for certification.
   Precedents [mem]: Knuth's exhaustive tables; SAT-based circuit synthesis used to
   improve upper bounds and to find gate-elimination case analyses.
2. Barriers. Not a technique but a way of finding one; whatever invariant it finds must
   then pass the barriers. Invariants that are easy to compute on truth tables and hold
   widely are exactly the natural ones.
3. Tried / stopped. [ours] 376 (library), 379 stage 1 (exact sizes of MCSP on tiny tables
   are out of reach), 371 (gluing experiment, suggestive only), 346 (LP limits of
   potential functions).
4. First step. Mine the 376 library for laws that are exact on all 65,536 functions and
   then prove them: e.g. the least number of NOT gates over all optimal circuits per
   function against Markov's bound; C(f) against C of restrictions (a gate-elimination
   potential fitted by LP on the exact data); which gate-elimination step is tight
   where. Lean: each law proved in general or certified on the table. Expected: a few
   exact small laws and a certified public table; no asymptotic leverage.
Evasion plausibility: not applicable by itself. First step: immediate.

## (f) Others with genuine recent results [mem unless marked]
- Lifting theorems (query to communication; Goos-Pitassi-Watson and successors; monotone
  circuit bounds from resolution width): real, strong, recent. Barrier: they give
  monotone circuit and proof-system bounds; the monotone-to-general gap (Razborov,
  Tardos) blocks the passage to NP against P/poly. First step for us: none better than
  reading; our proof-complexity line (364-368) is parked.
- KRW composition: [ours] PATHFINDING 5f. Active; reaches formula depth, i.e. NC1.
- Geometric complexity theory: [ours] PATHFINDING 3; occurrence obstructions are known
  not to suffice. Reading only.
- Catalytic computing and tree evaluation [per review]: Cook-Mertz 2024 (tree evaluation
  in small space), then Williams 2025: TIME[t] is contained in SPACE[sqrt(t log t)]. An
  ACTIVE route with a real separation-flavoured consequence, not only a warning about
  composition intuitions as my first version had it. Not read by me.
- Range avoidance and the algorithmic method [per review]: Chen-Hirahara-Ren (arXiv
  2309.12912: S2E/1 not in SIZE[2^n/n]) and Li (arXiv 2310.17762: S2E not in i.o.-SIZE[2^n/n]). Explicit-construction
  lower bounds of maximal strength for a class just above NP-type classes. Not read by me.

## Ranking after the review: (plausibility of evading the barriers) x (a concrete first step)
| rank | field | evasion | first step | in words |
|---|---|---|---|---|
| 1 | (f) catalytic computing / tree evaluation / time-space (Cook-Mertz, Williams 2025) | the only item here with a recent unconditional result of new type; whether it moves toward NP is unknown to me | reading first; a small formalization target (the register-program core of tree evaluation) is plausible | highest plausibility; first step not yet concrete: needs the papers read |
| 2 | (f) range avoidance / algorithmic method (Chen-Hirahara-Ren, Li) | real maximal-size lower bounds, for S2E; the gap to NP is the known one | reading first | strong results, unclear what we can add |
| 3 | (d) BGM Conjecture (2.2) on all four-input functions | nil for P vs NP | excellent: exact, small, can refute or support a published conjecture | best first step; no route |
| 4 | (b) rigidity, small certified tables (generic matrices over F_2; Hadamard only over Q) | moderate for natural proofs; conclusion weak | good after the correction | certified artefacts |
| 5 | (e) mining the 376 library | n/a | immediate | by-products |
| 6 | (a) overlap gap | low (XOR-SAT) | good | illustrates the obstacle |
| 7 | (c) order problem | low | disconnected | |
Recommendation, revised: if the aim is a route with a chance of being new, read the
catalytic / tree-evaluation / Williams 2025 line first (rank 1) and only then define a
step; I cannot yet name a measurable one honestly. If the aim is a bounded experiment
with a definite outcome this week, (d): test BGM's Conjecture (2.2) exactly on all
four-input functions. I expect no path to P != NP from either; the user picks.

## Limits
No paper read; snippets can be wrong (one search summary could not confirm author lists).
The fields were given; I added only (f). "Plausibility" is my judgement. The scan does
not show that no eccentric route exists; it shows that in each field looked at, the
known results stop at a named place.
