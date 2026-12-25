# SP467: resolution over parities, Res(+): where the frontier is, and what a hub row could be

2026-12-24 00:26 UTC, Fable (AI model). A map and a plan, NOT reviewed. Labels: [hub] = a merged Lean row of the hub library, read by me as statement and docstring (proofs not read);
[relayed] = from a fetch agent's report on a paper (short quotes and paraphrase; I did not read the paper); [ours] = our earlier notes (sp345, sp461); [my reading] = my inference.
Nothing here is a new result. ETH-type hypotheses are not used.

## 1. The system on the hub [hub]
 Lines are finite sets of linear equations over F2 (a disjunction). Rules: axiom (a clause of the CNF), resolution on a linear form, and SEMANTIC weakening (any line implied by one earlier line).
 A refutation is a list of lines, newest first; size = number of lines; dag-like, no depth condition (Defs/ProofComplexityLin.lean, IsLinRefutation).
## 2. What is already recorded for unrestricted refutations
 High F2 degree side (the 2026 manuscripts, with Lean on the hub):
 - L-pcx-036: bit pigeonhole, more than exp(2^l / (32768 l^2)) lines [hub; source Braun, arXiv 2609.23015, unrefereed].
 - L-pcx-042: degree to size: width w, no F2 polynomial calculus refutation of degree D (32 w <= D) gives exp(D^2 / (1024 v)) lines [hub; source Pang, arXiv 2610.00837 per ours].
 - L-pcx-017, 048, 053, 054 to 061: pigeonhole (superpolynomial; exponential on expander graphs), some 3-CNFs, and the same for resolution over conjunctions of k parity equations [hub].
 Low F2 degree side (lifted linear systems; polynomial calculus refutes them in constant degree, so L-pcx-042 says nothing):
 - L-pcx-065: a line of rank linear in n [hub]. L-pcx-072: at least n^2 / c lines [hub]; its plan file says it rebuilds "the printed proof" with a walk to a medium line and one substitution per round.
 - L-pcx-074 (plan file calls it 073): a class bound for inner-product lifts: if the lines with fewer than w block-local blocks have cross-block incidence at most I0, and fewer than (5/4)^w lines have
   w or more local blocks, then the base formula has a resolution refutation of width at most 3 (w - 1 + I0) [hub]. L-pcx-075: recombination at a hyperplane, rank form [hub].
 - The lift on the hub is by the inner product of two pairs of bits (blocks of 4), stated through IsIPLiftOf (Defs/ProofComplexityLift.lean) [hub].
## 3. The literature on the low-degree side [relayed, except where marked]
 - Itsykson, Podolskii, Shekhovtsov, "Resolution Width Lifts to Near-Quadratic-Depth Res(+) Size", CCC 2026 (LIPIcs 383, 13; ECCC TR26-018): for a base formula of resolution width w and any 1-stifling
   gadget: every refutation of the lift of size S has depth Omega(w^2 / log S) (Cor. 1.3), and EVERY refutation has size at least w(w+1)/2 (Thm 1.6; the fetch rendered the fraction badly: check in the PDF).
   The paper calls this a "pure quadratic lower bound"; before it the only superlinear bound for the standard (semantic weakening) system was near-quadratic, from Byramji-Impagliazzo.
   Why it stops at quadratic [relayed paraphrase]: induction on width; each step finds a restriction that removes at least w lines. No barrier statement in the paper.
 - Byramji, Impagliazzo, arXiv 2511.20023: lifted Tseitin on expanders with a constant-size stifling gadget: depth D forces size exp(Omega(n^2 / D)) (Cor. 1.7); bit pigeonhole variants up to depth N^1.5.
 - Bhattacharya, Chattopadhyay, arXiv 2507.23008: exp(N^eps) for depth N^(2 - eps), lifted Tseitin with a logarithmic inner-product gadget; says N^2 depth is the best possible under the random-walk-with-restart
   framework [ours, sp461, from the abstract].
 - Alekseev, Gaevoy, ECCC TR26-007, "New polynomial-depth Res(+) lower bounds": constrained bit pigeonhole, depth n^(2 - eps) [relayed second-hand; not reached: the ECCC server answered 503 twice].
 - Khaniki: almost quadratic for a dag-like system with SYNTACTIC weakening [relayed].
 - Earlier: Itsykson-Sokolov (tree-like), Efremenko-Garlik-Itsykson (regular), Alekseev-Itsykson (depth n log log n), Efremenko-Itsykson (depth N log N) [ours / memory; not reread].
 Not found by three searches today: any superquadratic size bound for unrestricted Res(+) on a constant-F2-degree formula. [search result, not a proof of absence]
## 4. The frontier in one sentence [my reading]
 For CNFs that polynomial calculus over F2 refutes in constant degree (lifted Tseitin and its relatives), the best unrestricted Res(+) size bound is QUADRATIC (literature: w(w+1)/2; hub: n^2 / c), while exponential bounds
 are known only below depth about n^2. A superquadratic unrestricted bound for such a formula would be new; a superpolynomial one would be a major result. Plain Tseitin is easy for Res(+) (add the equations) [ours].
## 5. Candidate hub rows, from bounded to open
 H1 (cited, bounded; superseded by Section 9, which gets only 4|pi| from the printed theorem): the general lifting form of the quadratic bound: for every CNF F all of whose resolution refutations have width at least w, and every G with IsIPLiftOf F G, every Res(+) refutation of G has at least
    w(w+1)/2 lines [cited: Itsykson-Podolskii-Shekhovtsov Thm 1.6, for 1-stifling gadgets; the hub's 4-bit inner product is 1-stifling per the L-pcx-072 plan file]. The hub has it only for one family (L-pcx-072).
    Needs: reading the paper's Section 7 in full; checking that the hub has "resolution width at least w" in usable form (L-pcx-008 uses width); checking that IsIPLiftOf is strong enough or which encoding is needed.
 H2 (cited, needs a Defs ruling): depth of a list-form refutation and the tradeoff "size S implies depth Omega(w^2 / log S)" (Cor. 1.3). Heavier; the definition of depth for the hub's list format must be proposed first.
 H3 (ours to find): enlarge the class of L-pcx-074: replace "cross-block incidence at most I0" by a weaker condition (for example bounded rank of the cross-block part modulo block-local forms) and still get an exponential
    count of heavy lines. Bounded exploration with small computed cases.
 H4 (open problem): any superquadratic bound for unrestricted refutations of an inner-product lift of a constant-degree system. No route known to me; listed so that H1 to H3 are read as steps toward it.
## 6. Plan (stages; each ends with a written result, including negative ones)
 Stage 0 (me, reading; before anything else): full text of Itsykson-Podolskii-Shekhovtsov (DROPS copy is reachable), Section 7 for H1 and Section 6 for H2; Pang's sections on what the degree method cannot see
   (our sp345 D1 has quotes); the Bhattacharya-Chattopadhyay sentence about the N^2 limit of the random-walk method; retry the ECCC pages later (503 is an outage, not a wall); ask the coordinator which cards of this
   program are open on the board (only merged rows L001 to L075 are visible to me), so that H1 is not a duplicate of an open card or of someone's work in progress.
 Stage 1: H1 as an exact Lean statement against the hub's definitions, with a proof plan mapped onto the helper files of L-pcx-072 (LiftQuad*), and a list of which helper statements are specific to the linear-system family.
   Deliverable: statement file that elaborates (own Lean, hub library as import), plan for an executor. Gate: the statement must be checked false-or-true on a tiny case by hand (w = 1, 2).
 Stage 2 (in parallel, small): an exact engine for tiny cases: least number of lines of a Res(+) refutation of a small lifted formula, by SAT or search, with resolution size and w(w+1)/2 as reference values; feeds
   conjectures for H3 / H4 into the ledger (sp465 format). Stop condition: if 2 base variables lifted (8 bits) is already out of reach, record that and stop.
 Stage 3: H3 exploration, only after Stage 0 reading shows what the class of L-pcx-074 was meant to capture.
 Protocol: I write plans and review; an executor writes Lean; every run under fate with a cap; hub-first publishing (the coordinator posts).

## 7. Stage 0, first reading (2026-12-24 00:27 UTC): Section 7 of Itsykson-Podolskii-Shekhovtsov read in full by me (papers/ips-ccc2026.txt, from the DROPS PDF)
 Theorem 7.4 (= 1.6), as printed: phi unsatisfiable, every resolution refutation of phi has width at least w, g a 1-stifling gadget; "Then any Res(+) refutation of phi o g has size at least w(w+1)/2."
 (The fraction is confirmed in the PDF text.) Definition 2.3: g is 1-stifling if for every coordinate i and every value a some input forces g = a whatever coordinate i is.
 The proof is one page and has three ingredients:
  (i)  Lemma 7.1 (linear algebra, proved in the paper in 12 lines): subspaces V_1 = 0, ..., V_s, each V_(i+1) inside the span of V_i and one vector; then some nonzero vector lies in at least dim V_s of them.
  (ii) Theorem 7.2, cited from Alekseev-Itsykson: resolution width at least w lifts to a node of rank at least w in every Res(+) refutation of phi o g.
  (iii) Lemma 7.3, cited: for every variable x some value a keeps resolution width at least w - 1 for phi restricted by x := a.
  Step: take a path to a node of rank at least w; by (i) one equation f = a lies in the spaces of at least w nodes of the path; fix the rest of one block of a variable of f so that the gadget value is the good
  value of (iii) whatever the remaining bit is, and substitute for that bit the affine form that makes f = a false; at least w nodes die; induct on w.
 What the hub already has of this [hub, statements only]: the same argument for ONE family (lifted linear systems on boundary expanders), with local consistency in place of resolution width
 (L-pcx-065 for (ii), L-pcx-072 for the induction; its chain lemma is (i) for affine spaces). Not on the hub as far as merged rows show: (ii) and (iii) for a general base CNF, and hence Theorem 7.4 in general.
 The hub's definitions that H1 would use exist: Clause, IsRefutation (resolution, list form; width = card of the lines, as in L-pcx-008), restrictCNF, IsIPLiftOf, IsLinRefutation, linRank.
 Open point for the statement of H1: IsIPLiftOf F G only says that a falsified clause of G gives a falsified clause of F; that is the direction a lower bound needs, so H1 can be stated for every such G:
   for all V, F, G, pi, w: (every resolution refutation of F has a line of at least w literals) -> IsIPLiftOf F G -> IsLinRefutation G pi -> w * (w + 1) <= 2 * pi.length.
 To check by hand before proposing: w = 1 and w = 2 on a tiny F; and whether "width at least w" must also bound the width of the axioms (a CNF with one wide clause has w large for a trivial reason, but then the
 lifted formula also needs many lines? Not obviously: F = one clause of width w plus all unit clauses has a refutation with a wide axiom line, so "every refutation has a line of width at least w" holds, yet
 its lift may have a short Res(+) refutation. The paper's width convention (whether axioms count) must be read in its Section 2 before the statement is fixed.)
## 8. Why this proof cannot give more than quadratic [my reading, not a theorem]
 The count is "one equation lies in w spaces along ONE path", once per unit of width. A stronger count would need one affine equation lying in the spaces of many nodes across the whole graph, but the nodes of
 rank about w can carry pairwise different equations (there are 2^n of them), so pigeonhole over nodes gives nothing. Any superquadratic argument must therefore use more than "some node has rank w":
 candidates are the number of nodes of high rank (a size-width relation for Res(+), which the degree method gives only for high-degree formulas) or a measure that survives semantic weakening.
 Width convention, settled (2026-12-24 00:27 UTC) [read, Section 2]: "The width of a resolution refutation is the maximal size of a clause from the refutation", axioms included; the resolution width of phi is the least width
 over its refutations. So H1 is stated with "every resolution refutation of F has a line with at least w literals", axioms counted. My worry above (one wide clause plus unit clauses) is not a
 counterexample [by hand]: the assignments with all gadget values 0 falsify only clauses coming from the wide clause, and each such clause of G must force every gadget of the wide clause to 0, so it fixes at
 least 2 bits in each of the w blocks and covers at most a 4^(-w) fraction... precisely: at most 2^(2w) of the 10^w all-zero block patterns per clause, so at least (10/4)^w axioms are needed, far above w(w+1)/2.

## 9. H1 settled at statement level (2026-12-24 00:48 UTC) [by hand; found by an independent AI review, rechecked by me against the hub definition]
 The general statement "exists c, w * w <= c * |pi| for every G with IsIPLiftOf F G" follows from the PRINTED Theorem 7.4 with c = 4, with no search-form lifting theorem:
 IsIPLiftOf gives each clause D of G ONE clause C of F such that every falsifier of D induces a falsifier of C. The falsifiers of a non-tautological D form a product of subcubes over the blocks, and on it the
 gadget of every variable v of C is constantly the falsifying value; the gadget is not constant, so D has literals in block v, and the part of D in block v is an implicate of "g = s_v", hence contains a prime
 implicate. The union of these over the variables of C is a clause of C o g when the CNF of g^a is fixed as its prime implicates (the paper allows any fixed CNF, Section 2.6), and it is a subset of D. So putting
 that clause before each axiom of pi and deriving D from it by weakening gives a refutation of phi o g with at most 2|pi| lines (a tautological D is a weakening of any line). Hence w(w+1)/2 <= 2|pi|.
 The earlier sketch through hub parts had two gaps (the round of L-pcx-072 needs Lemma 7.3 for a general base formula; the semantic-derivation step of L-pcx-074 is stated for restriction sets, not gadget images).

## 10. Stage 2 and H3, first assessment (2026-12-24 01:00 UTC) [by hand; negative results stated plainly]
 Stage 2 (tiny-case engine) is STOPPED by its own stop condition, before any run. Reason: the quadratic bound w(w+1)/2 is trivial for base width w <= 3 (at most 6 lines, below the number of axioms), so an
 informative case needs a base formula of width at least 4 or 5, hence at least 4 base variables and 16 lifted bits with the hub's gadget (12 with a 3-bit majority gadget). The objects of a least-size search
 are affine subspaces of the lifted cube: 221,472,147 already for 9 bits (our count from sp465), far more for 12, and the search is over SETS of them. No encoding I can see brings a 12-bit case within reach.
 A case below that size could only confirm values the theory already forces. Not started; no negative computation to report, only this size argument.
 H3 (enlarging the class of L-pcx-074 by the same method): NOT possible in the direction I proposed, and the reason is informative.
  The method embeds a base assignment x block by block: block v gets a chosen zero of the gadget if x_v = 0 and a chosen one otherwise. Under this embedding a linear form q of the lifted bits becomes
  the sum over blocks v of (e_v + d_v x_v), where e_v is the value of q's part in block v on the chosen zero and d_v is its value on the difference of the two chosen points. So EVERY equation of a line, block-local
  or not, becomes an affine equation in the base variables, and the restricted set of a line is the set of falsifiers of a linear clause over the base variables. A block-local equation becomes a single-variable
  equation or a constant (this is the kill step of L-pcx-074); an equation touching t blocks becomes an equation on about t/2 base variables for a random choice, and is NOT a junta.
  Consequence: the embedding turns a Res(+) refutation of the lift into a semantic Res(+) refutation of the BASE formula with no more lines, and lines with many cross-block incidences are exactly the lines that
  carry genuine parity reasoning about the base. For a base formula that is easy for Res(+) (Tseitin: add the equations) nothing prevents such lines, so no enlargement of the class by this method can cover
  them. The class of L-pcx-074 is, up to constants, what "the base part of the proof is ordinary resolution of small width" means.
  What this says about the open problem (H4) [my reading]: a superquadratic bound for lifted Tseitin cannot come from projecting to the base formula at all, in any embedding that is affine block by block,
  because the projection lands in a system where the base is easy. The hardness has to be located in the interaction between the gadget's nonlinearity inside blocks and linear forms across blocks; the
  depth-restricted proofs do this with random walks that keep most blocks "free", and the quadratic proof does it one block per round.
 Possible small rows that DO follow [by hand, unverified, low value]: (i) "Res(+) size of any lift is at least the semantic Res(+) size of the base formula" (the embedding above; check whether the hub's
  restriction row L-pcx-045 or an affine-substitution helper already gives it); (ii) the same with rank in place of size.
 Check of the small row (2026-12-24 01:03 UTC) [hub statement read]: L-pcx-045 is closure under restriction by a PARTIAL ASSIGNMENT of the same variables (length at most doubles). The block embedding of Section 10 is not
 of that form: it sends the bits of block v to constants plus multiples of a NEW base variable x_v (an affine substitution across variable types). So L-pcx-045 does not give "lift size at least base semantic
 size"; an affine-substitution lemma between variable types would be needed (the helper files that mention substitution are those of the degree chain and of L-pcx-072's leg C, read by name only).
 The row stays a low-value candidate, unproved.

## 11. A small-case test of the width-to-rank lifting theorem: designed, found vacuous, not built (2026-12-24 02:54 UTC) [by hand]
 Idea: compute exactly, for tiny base formulas and gadgets, the least rank bound k such that the lift has a Res(+) refutation with all lines of rank at most k (a fixed point over affine subspaces of
 codimension at most k), and compare with the resolution width of the base; a value below the base width would contradict the cited Theorem 7.2, on which the quadratic bound rests.
 Why it is vacuous at reachable sizes: width counts the axioms (in the top-down form every sink carries a system that falsifies a lifted clause), and a lifted clause of a base clause with c literals has
 rank at least 2c for a 3-bit majority gadget (two bits per block must be fixed to force the gadget). The theorem says something only when the base has NARROW clauses but LARGE resolution width, and that
 needs many variables (expander-type formulas): with 3 or 4 base variables every formula of width w has a clause of width w or a narrow refutation. So no instance within reach of an exact computation
 (9 to 12 lifted bits) tests the theorem. Not built.
 The same remark applies to a small-case test of the size bound w(w+1)/2: at reachable sizes it is below the number of axioms needed.
