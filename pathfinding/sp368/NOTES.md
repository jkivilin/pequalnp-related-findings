# Project 368 notes: the shift construction and random CNFs

Labels: [Lean] = lean/DimOne.lean, compiled today, standard axioms; [computed] =
tools/rank3xor.py, exact GF(2) arithmetic, fixed seed; [by hand] = my argument, not checked by
anyone else; [cited] = read today in a paper under papers/ or in Xiao arXiv 2612.22450
(project 349 copy); [mem] = from memory, not read today.
"Shift construction" = the operators of Xiao's Lemma 4.2: a space with basis indexed by
labelings modulo gradients, shifts X_e with scalar phases, T_{e,a} their Fourier projections,
U spanned by basis vectors.

## 1. The bridge and its direction [by hand]
A clause C on x, y, z is falsified by exactly one assignment alpha of (x, y, z). Let b_C be the
parity of alpha plus one. The equation x + y + z = b_C (mod 2) excludes alpha, so C is one of
the four clauses of its CNF. For a 3-CNF F let S_F be the system of these equations. Then
F is a sub-formula of CNF(S_F), and:
  refutation of F  ==>  refutation of CNF(S_F) (the same lines);
  lower bound for CNF(S_F)  ==>  lower bound for F;   local evaluation of CNF(S_F)  ==>  of F.
Not conversely. Not for a sub-system S' of S_F: a bound for CNF(S') says nothing about F.
[mem] This is how degree bounds for random k-CNF in polynomial calculus over odd
characteristic are obtained (Ben-Sasson-Impagliazzo); not read today, and nothing below
depends on the attribution.
Satisfiability: S_F implies F, so F unsatisfiable ==> S_F inconsistent; S_F consistent ==>
F satisfiable. CNF(S_F) is unsatisfiable exactly when S_F is inconsistent. Density ranges for
m = Delta n random clauses [mem for the numbers]: S_F inconsistent w.h.p. for Delta above the
3-XORSAT threshold, about 0.918; F unsatisfiable w.h.p. for Delta above about 4.49 (proved
upper bound; the conjectured threshold is about 4.267). So both are unsatisfiable w.h.p. for
Delta > 4.49, and in that range F is the interesting formula. [cited, papers/ps.txt lines
9-21, Pittel-Sorkin abstract] "Dubois and Mandler proved that m/n = 1 is a sharp threshold for
satisfiability of constrained 3-XORSAT, and analyzed the 2-core of a random 3-uniform
hypergraph to extend this result to find the threshold for unconstrained 3-XORSAT"
("constrained" = every variable appears in at least two equations).
Frege: S_F itself has polynomial-size Frege refutations by Gaussian elimination [mem], so by
366 any bound for CNF(S_F) is a bounded-depth bound with MOD_p gates, p odd, and stays under
exp(N^(O(1/d))). For F (random 3-CNF) no polynomial Frege proofs are known [mem]; a bound
obtained through CNF(S_F) is still capped by the complexity of CNF(S_F).
One-hot encoding: Xiao's CNF for q = 2 has variables x_{e,0}, x_{e,1}. With T_x := T_{e,1} the
clause polynomials of the usual one-variable encoding are those of the one-hot vertex clauses
on U, because T_{e,0} + T_{e,1} = I there [by hand].

## 2. C1: Lemma 4.2 for an arbitrary linear system [by hand]
Setting. R = equations, E = variables, B an R x E integer matrix, beta in (Z/q)^R, q prime,
K a field of characteristic p != q with an element omega of order q. CNF(B, beta): variables
x_{e,a}; for each e the clauses "some a" and "not two"; for each r and each tuple (a_e) on the
support of row r with sum_e B_{r,e} a_e != beta_r, the clause OR_e not x_{e,a_e}. Width
max(q, row weight). Unsatisfiable iff some lambda in ker B^T has lambda . beta != 0.
Notation: Ker = ker B^T (left kernel, a subspace of (Z/q)^R); potentials = (Z/q)^R / Ker;
||[g]||_0 = minimum support in the class; d = minimum weight of a nonzero element of Ker.
For Tseitin on a connected graph Ker = <1> and d = n.
(4.1')  s : (Z/q)^E -> (Z/q)^R / Ker with s(c + B^T g) = s(c) + [g].
(4.2')  c is good if ||s(c + a) - s(c)||_0 <= d/20 for every a with |supp a| <= L.
Lemma 4.2' [by hand]. Suppose s satisfies (4.1'), a fraction at least 2^(-k) of the classes of
Omega = (Z/q)^E / im B^T is good, d >= 20 (so that a unit potential 1_r has weight <= d/20 and
representatives of weight <= d/10 are unique), and L >= q * (row weight). Then CNF(B, beta)
has a local evaluation through degree L on V = K[Omega] with dim V <= 2^k dim U.
(The exact lower bound needed on L was not re-derived; 362's Lean statement for graphs has
q <= L and degree <= L.)
The paper's proof, step by step:
- basis v[c], c in Omega; minimum-support representative nu: unchanged. "Two representatives
  of support less than n/2 agree at some vertex and differ by a constant, so they coincide"
  [cited, p. 8] becomes: they differ by an element of Ker of weight < d, hence coincide. This
  is the only place where the graph enters.
- (4.3) X_e v[c] = omega^(beta . nu(s(c+e) - s(c))) v[c+e]: unchanged; well defined by (4.1').
- telescoping d_c(a + e) - d_c(a), (4.4): unchanged, with n/10 read as d/10.
- (4.5): for an equation r take a = B^T 1_r; [c + a] = [c], d_c(a) = 1_r; so
  prod_e X_e^(B_{r,e}) = omega^(beta_r) on U. Unchanged; uses at most (row weight) edges.
- (4.6) Fourier projections, edge clauses, forbidden tuples: unchanged.
- dim U >= 2^(-k) dim V because all fibres of the quotient have equal size: unchanged.
With 367 (prop32_rho_width): D = L < max((100(p+1) + k - 1) a, k a + max(q, row weight)).
Not formalized: 362's Lean proof is for graphs; this generalization is by hand only.
dim V = q^(|E| - rank B) (rank over Z/q).

## 3. C2: one-dimensional spaces and common eigenvectors [Lean]
lean/DimOne.lean (verbatim block = lines 27-96 of 363's Prop32.lean, cmp identical):
- sat_of_dim_one: LocalEval K V F D, finrank V = 1, U != bot, 2 <= D ==> F is satisfiable.
- no_dim_one: the contrapositive, for an unsatisfiable F.
- sat_of_common_eigen: LocalEval K V F D, F' a subset of F, u a nonzero vector of U with
  T_i u = t_i u for every variable i occurring in F', 2 <= D ==> F' is satisfiable.
- sat_of_eigen_functional (added after the review; statement suggested by the reviewer, proof
  written here): phi a linear functional with phi(T_i v) = t_i phi(v) for every variable i of
  F' and every v, and phi(u) != 0 for some u in U, 2 <= D ==> F' is satisfiable.
Proof: words [i] and [i, i] have the same letter set, so t_i^2 = t_i; a clause polynomial acts
on u as its value at t; a product that vanishes has a vanishing factor.

## 4. C3: when the shift construction cannot work (restated after the review)
Let W = {e : the unit vector 1_e lies in im B^T}. For e in W, [c + e] = [c] for every class,
so X_e maps each basis vector v[c] to a multiple of itself, for any choice of phases,
equivariant or not: X_e and every T_{e,a} are diagonal in the class basis on all of V.
Let S_W be the equations all of whose variables lie in W, and F_W any CNF on variables of W.
Claim [by hand on sat_of_eigen_functional, Lean]. If a local evaluation of a CNF F on
V = K[Omega] has operators that are diagonal in the class basis for every variable of a
sub-CNF F', and U != 0, then F' is satisfiable. Proof: take u != 0 in U and a class c with
nonzero coordinate; the coordinate functional phi_c satisfies phi_c o T_i = t_i phi_c for
those variables and phi_c(u) != 0. No assumption that U is spanned by classes.
Consequences:
(a) Full column rank: W = E, dim V = 1; also directly by no_dim_one.
(b) If S_W is inconsistent, CNF(B, beta) has no local evaluation of the shift type (take
    F' = CNF(S_W)). "The 2-core has full column rank and is inconsistent" is the special case
    where W contains all core variables.
(c) For a sub-formula F of CNF(B, beta), with T_x := T_{x,1}: if the clauses of F on variables
    of W are unsatisfiable, F has no local evaluation of the shift type (section 6).
What "shift type" covers: operators X_e that send each class basis vector to a scalar multiple
of the basis vector of the shifted class (monomial in the class basis), with T_{e,a} their
Fourier projections; any decoder, any phases. Why the quotient by im B^T: without it the
vertex identity (4.5) maps a basis vector to a different basis vector and the clause
polynomials do not vanish; that argument is for monomial operators only. Operators that are
not monomial in such a basis are not covered by anything here.
Systems with small W survive: Tseitin on a bridgeless cubic graph has W empty and
|E| - rank = n/2 + 1.

## 5. C4: ranks of random 3-XOR [computed]
tools/rank3xor.py, ALL OK. Controls: empty system; incidence systems of random cubic
multigraphs: rank = vertices - components, deficiency = vertices/2 + components, the system
is its own 2-core, and W is exactly the set of bridges.
First table (5 samples per row; defic = n - rank; core = after peeling), n = 4000:

  Delta |  defic     | core n_c    core m_c     | core defic | core dependencies
  0.5   | 2000       | 0           0            | 0          | 0
  0.8   | 800        | 0           0            | 0          | 0
  0.9   | 400        | 2360..2548  2313..2499   | 5..58      | 0
  0.95  | 268..294   | 2658..2752  2735..2837   | 0          | 68..94
  1.0   | 226..260   | 2846..2924  3102..3184   | 0          | 226..260
  1.5   | 44..60     | 3694..3739  5754..5791   | 0          | 2044..2060
  2.0   | 9..12      | 3921..3936  7931..7947   | 0          | 4009..4012
  3.0   | 0..3       | 3990..3995  11990..11995 | 0          | 8000..8003
  4.3   | 0          | 4000        17200        | 0          | 13200
  5.0   | 0          | 3999..4000  19999..20000 | 0          | 16000

Five samples hid the tail. Second table (added after the review): number of samples whose
core is rank deficient, the smallest |W| / (variables occurring in equations), and the
smallest number of dependencies among the equations supported in W:

     n  Delta | samples | min |W|/used | min deps(S_W) | deficient cores
   300   0.95 |   400   |   0.0790     |      0        |   70
   300   1.0  |   400   |   0.9062     |      8        |   40
   300   1.5  |   400   |   0.9864     |    150        |    0
   300   2.0  |   400   |   0.9900     |    300        |    0
   300   4.3  |   400   |   1.0000     |    990        |    0
   300   5.0  |   400   |   1.0000     |   1200        |    0
  1000   0.95 |   100   |   0.9145     |      6        |    9
  1000   1.0  |   100   |   0.9450     |     45        |    6
  1000   1.5  |   100   |   0.9909     |    505        |    0
  1000   2.0  |   100   |   0.9980     |   1000        |    0
  1000   4.3  |   100   |   1.0000     |   3300        |    0
  1000   5.0  |   100   |   1.0000     |   4000        |    0
  4000   0.95 |     3   |   0.9442     |     79        |    0
  4000   1.0  |     3   |   0.9580     |    224        |    0
  4000   4.3  |     3   |   1.0000     |  13200        |    0

(Full output, with the remaining n = 4000 rows, in tools/rank3xor.out.) Reading:
- "The core has full column rank w.h.p. above the threshold" is FALSE as I first wrote it:
  near the threshold a constant fraction of cores is rank deficient (the reviewer found the
  same and traced most cases to twin variables). The right object is W.
- The equations supported in W have many dependencies wherever Delta >= 1.5 in every sample,
  so S_W is inconsistent with probability at least 1 - 2^(-deps) over a random right side.
  Close to the threshold and at small n this can fail (n = 300, Delta = 0.95: a sample with no
  dependency in S_W).
- For Delta >= 4.3, W was all variables occurring in equations in every sample.
Finite samples, not theorems.

## 6. C5: random 3-CNF (rewritten after the review; the first version ran the bridge backwards)
The first version said "no local evaluation of CNF(S_F), hence none of F". That is the wrong
direction: F has fewer clauses, so a local evaluation of F is easier to have than one of
CNF(S_F). The direct argument:
- F's own 2-core. A variable that occurs in at most one clause of F can be set to satisfy that
  clause (pure literal), so peeling preserves unsatisfiability: F unsatisfiable ==> F_core
  unsatisfiable. The clauses of F_core are the clauses of F on the equations of the 2-core of
  S_F (same hypergraph).
- Let a local evaluation of F be given whose operators come from the shift construction for
  some system S mod 2 with F a sub-formula of CNF(S) (S = S_F is the case at hand), with
  T_x := T_{x,1}. For x in W(S) the operator T_x is diagonal in the class basis (section 4), so
  every coordinate functional is an eigen-functional for all such x. Let F_W be the clauses
  of F all of whose variables lie in W. By sat_of_eigen_functional, F_W is satisfiable.
- So: if F_W is unsatisfiable, no such local evaluation of F exists. F_W contains F_core
  whenever W contains the variables of the core, in particular when the core of S_F has full
  column rank.
What is computed: for Delta >= 4.3 (the range where F is unsatisfiable w.h.p. is above about
4.49 proved, 4.267 conjectured [mem]), W was the set of all variables occurring in clauses in
every sample (n = 300, 1000, 4000), so F_W = F there. This is a finite sample; for large n the
expected number of twin pairs (two core variables with the same equation set) is a constant,
about 9 Delta^2 e^(-6 Delta) (reviewer's estimate, about 1e-9 at Delta = 4.3), and then F_W is F
minus a few clauses, whose unsatisfiability is not proved here.
The obstruction is the opposite of the one recorded in 351 (no decoder known for hyperedges):
here the space is too small in the directions that matter.

## 7. C6: pigeonhole and clique [short; mostly mem]
- Width. The pigeon clauses of PHP have width n, clique formulas likewise; prop32_rho_width
  costs k a + w, so D must exceed the width, or the formula must be rewritten with extension
  variables, which changes what a local evaluation has to respect.
- Pigeonhole with n+1 pigeons has polynomial-size Frege proofs (Buss; cited inside
  Filmus-Pitassi-Santhanam, read in 366), so the 366 ceiling applies to any bound.
  The onto-functional version follows from counting mod 2 by a constant-depth argument [mem].
- No operator family is known to us for either. The shift construction needs an abelian group
  acting on labelings with the axioms as characters; neither formula has that form.
No construction was attempted.

## 8. C7: verdict and recommendation (wording after the review)
Decoder line parked as a route toward NP.
- 366: the black-box bound is of D^(O(1)/d) type for every formula; and CNF(S_F) has
  polynomial Frege refutations, so random 3-CNF through this bridge was never a Frege-hard
  target: the cap is 366's.
- 367: the good fraction may be exponentially small; no formula is known that needs this.
- 368: Xiao's shift construction (any decoder, any phases, any monomial basis) gives no local
  evaluation for a random unsatisfiable 3-CNF; by hand on Lean lemmas, with the W condition
  computed in every sample and not proved.
Untouched: other constructions (operators that are not monomial in a class basis) and other
formulas (pigeonhole, clique). 360-367 stand.
Recommendation for 369 (tentative; the notes of 346, 348 and 358 are to be re-read before a
plan): PATHFINDING 5e, negation-limited circuits: where exactly the known proof stops at
log n - (2 + o(1)) log log n negations, and whether the stop belongs to the technique or to
the statement. Second choice: magnification, a localization check of one more technique.

## 9. Paragraph for PATHFINDING section 4 (for the coordinator)
- Random CNFs (368): a 3-CNF F is a sub-formula of the CNF of its parity system S_F (bound for
  CNF(S_F) ==> bound for F; CNF(S_F) has polynomial Frege refutations, so this bridge was never
  a way past the 366 ceiling). Xiao's shift construction on K[(Z/q)^E / im B^T] (any decoder,
  any phases, any monomial basis) gives no local evaluation for a random unsatisfiable 3-CNF:
  for a variable e whose unit vector is a gradient, X_e is diagonal, a coordinate functional
  is an eigen-functional, and the clauses on such variables would be satisfiable (Lean:
  sat_of_eigen_functional; the rest by hand). The condition on the variables is computed in
  every sample (n <= 4000), not proved. Lemma 4.2 generalizes by hand to any linear system
  mod q. Decoder line parked as a route toward NP; 360-367 stand.
