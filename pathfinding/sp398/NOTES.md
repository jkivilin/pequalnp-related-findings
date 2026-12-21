# SP398: the sp368 obstruction test for pigeonhole variants and clique-colouring

2026-12-21 22:05:34 UTC, Fable (AI model); reviewed by another AI model (Opus): sound;
its fixes applied 2026-12-21 22:09:50 UTC. Route 4 of side-project397_workdir/PLAN.md.
Question: is Xiao's "shift construction" of a local evaluation (arXiv 2612.22450, as
generalized by hand in sp368 NOTES Section 2) a Tseitin-only method, or does some
pigeonhole or clique formula escape the obstruction found in sp368 for random 3-CNF?
Labels: [computed] = tools/shift_test.py, exact GF(2) arithmetic, out/shift_test.out;
[proved here] = by hand, in full below; [repo] = our earlier notes (sp368 NOTES, its Lean
file DimOne.lean), not re-derived; [search] = one web search today, results' summaries
only, papers NOT read.

## Answer in short
Negative for every pigeonhole variant tried; undecided for clique-colouring on an odd
number of vertices.
- In EVERY instance of every family the parity system S_F has an inconsistent set of
  three equations [computed, column loc]. So its left kernel has an element of weight
  3, and the hypothesis d >= 20 of sp368's Lemma 4.2' fails: the construction as
  built does not apply to any of these formulas.
- For the wider class "shift type, any decoder, any phases":
  PHP, functional PHP, onto variants and bit-PHP each fall to one of two obstructions:
  (A) sp368's: every variable is in W and the space is one-dimensional [repo, Lean];
  (B) new here: an inconsistent triple of irreducible equations, which forbids any
      class basis vector in U (Proposition 1) [proved here].
  Clique-colouring (4,3,2), (6,4,3), (8,5,4) falls to (B); for (5,3,2), (5,4,3),
  (7,4,3), (7,5,4) neither (A) nor (B) applies. Not decided; no pattern is claimed.
- (B) is weaker than (A): it excludes U containing (hence U spanned by) class vectors,
  which is what the construction produces, but not an arbitrary subspace U.
Kill criterion of the plan ("the obstruction appears for every family"): met for
pigeonhole, not established for clique-colouring. Nothing here is a lower bound.

## Setting [repo, sp368 NOTES Sections 1, 2, 4]
For a CNF F, S_F has one equation mod 2 per clause: the XOR of the clause's variables
equals parity(the falsifying assignment) + 1. F is a sub-formula of CNF(S_F). B = the
matrix of S_F, im B^T its row space, Omega = (Z/2)^E / im B^T, V = K[Omega] with basis v[c]
(char K != 2), dim V = 2^(|E| - rank B). Shift type: operators X_e with X_e^2 = I sending
v[c] to a scalar multiple of v[c + e]; T_e = (1 - X_e)/2. A local evaluation through
degree D (Lean: LocalEval): a subspace U on which words in the T_e of length <= D depend
only on their letter set, and every clause polynomial f_C(T) vanishes.
W = {e : 1_e in im B^T}. sp368: if the clauses on variables of W are unsatisfiable, no
shift-type local evaluation with U != 0 exists (obstruction A).

## Proposition 1 (obstruction B) [proved here]
Call an equation IRREDUCIBLE if no proper non-empty subset A of its support S has
1_A in im B^T.
(i) Let a shift-type local evaluation of F through degree D be given, C a clause of
    width <= D whose equation is irreducible, with support S and right side beta, and
    v[c] a class basis vector in U. Then for every ordering of S the word
    M = prod of X_e over S satisfies M v[c] = (-1)^beta v[c].
(ii) If three irreducible equations of clauses of width <= D have supports with
    S_1 xor S_2 = S_3 and beta_1 + beta_2 != beta_3, then U contains no class basis vector.
Proof of (i). f_C(T) is polyOp canonOrd of the commutative polynomial f_C; substituting
T_e = (1 - X_e)/2 and expanding term by term gives X-words in canonical order:
f_C(T) = prod over S of (1 + sigma_e X_e)/2 with sigma_e = +1 for a positive
literal and -1 for a negative one. Expanding, f_C(T) v[c] is 2^(-|S|) times the sum over
A inside S of sigma_A X^A v[c], and X^A v[c] is a multiple of v[c + 1_A]. The class of
c + 1_A equals the class of c only for A empty and A = S (irreducibility, and 1_S is a
row). So the coefficient of v[c] is 2^(-|S|) (1 + sigma_S theta) with X^S v[c] = theta v[c],
and f_C(T) v[c] = 0 forces theta = -sigma_S = (-1)^(#negative literals + 1) = (-1)^beta.
Any ordering: X-words of length <= D are polynomials in the T_e of degree <= D, whose
value on U does not depend on the order (polyOp_order_indep in the Lean file).
Proof of (ii). Put A = S_1 minus S_2, Bc = S_1 meet S_2, Cc = S_2 minus S_1; S_3 is the
disjoint union of A and Cc. Take M_1 = (word on A)(word on Bc), M_2 = (the reversed word
on Bc)(word on Cc), M_3 = (word on A)(word on Cc). As operators M_1 M_2 = M_3, because
X_e^2 = I cancels the middle. If v[c] were in U, (i) gives M_2 v[c] = (-1)^beta_2 v[c],
then M_1 M_2 v[c] = (-1)^(beta_1 + beta_2) v[c], and M_3 v[c] = (-1)^beta_3 v[c]:
contradiction, since char K != 2. QED
COROLLARY [proved here]. (B) holds for every PHP(m, n) with m >= 3, n >= 2 and D >= 2, and
for every bit-PHP(m, l) with m >= 3 and D >= 2l.
PHP: the hole clauses on a, b, c in one hole give x_a + x_b = x_b + x_c = x_a + x_c = 1.
W is empty for n >= 2: a row-space vector has all column parities equal, a unit vector
has column parities (1, 0, ..). A width-2 equation is irreducible exactly when neither
of its variables is in W, so the three hole equations are irreducible.
Bit-PHP: every pair of pigeons gives P_i + P_k = 1 for the parities P of their bit
blocks, the same equation for every hole value. The row space is the set of unions of
an even number of pigeon blocks; a proper non-empty subset of a block pair is not such
a union, so every equation is irreducible, and three pigeons give an inconsistent
triple. The clause width is 2l.
The parity patterns for functional and onto PHP in the table below are observed, not
proved.

## Computation [computed]
tools/shift_test.py (controls OK: PHP(3,1) has W = all, F_W = F; PHP(3,2) has W empty,
rank 5 and 2 triples, as by hand; all instances with <= 30 variables confirmed
unsatisfiable by the solver, the others are unsatisfiable by counting). Columns: dim =
|E| - rank; |W|; F_W = clauses on W; loc = smallest inconsistent set of equations (<= 3);
irr3 = inconsistent triples of irreducible equations.
  family (sizes tried)                          | dim      | W     | F_W   | loc | irr3 | verdict
  PHP(m,n): (3,2)..(13,12), (8,4), (12,5)       | n - 1    | empty | -     | 3   | > 0  | B
  FPHP(m,n), n even: (5,4), (7,6), (9,8)        | 1        | empty | -     | 3   | > 0  | B
  FPHP(m,n), n odd: (4,3), (6,5), (10,9)        | 0        | all   | UNSAT | 3   | 0    | A
  onto-PHP: (4,3), (6,5)                        | 2, 4     | empty | -     | 3   | > 0  | B
  onto-PHP: (5,4), (7,6), (9,8)                 | 0        | all   | UNSAT | 3   | 0    | A
  onto-FPHP: six sizes (4,3)..(10,9)            | 0        | all   | UNSAT | 3   | 0    | A
  bit-PHP(m,l): (3,1), (5,2), (9,3), (17,4), (33,5) | ml-(m-1) | empty | -  | 3   | > 0  | B
  clique-col (4,3,2), (6,4,3), (8,5,4)          | 2, 3, 4  | part  | SAT(empty) | 3   | > 0  | B
  clique-col (5,3,2), (5,4,3), (7,4,3), (7,5,4) | 1, 2, 2, 3 | most | SAT  | 3   | 0    | neither
Exact rows are in out/shift_test.out. The patterns in m, n (dim = n - 1 for PHP; the
parity dependence for FPHP and onto-PHP) are observed on these sizes; only PHP's W and
bit-PHP's equations are argued by hand above.
The spaces are small: dim V = 2^(n-1) for PHP with n holes, at most 16 for the
clique-colouring instances.

## What is and is not shown
- Shown: Lemma 4.2' (the construction as built) is inapplicable to all of these
  (d <= 3). For pigeonhole variants: no shift-type local evaluation with a class vector
  in U (B), or none at all (A).
- Not shown: (1) nothing about shift-type evaluations with a general subspace U in the
  B cases; a single hole clause does not exclude them (the 2 x 2 system on
  {v[c], v[c + a]} has solutions when theta_c theta_(c+a) = 1) [by hand]; (2) clique-
  colouring on odd vertex counts; (3) operators that are not monomial in a class basis;
  (4) other parity systems: q = 3 or other encodings were not tried. For q = 2 the
  system S must contain S_F; supersets keep d <= 3 and obstruction (A), but
  irreducibility in Proposition 1 is relative to the system used; supersets not tested.
- Reading: Lemma 4.2' needs d >= 20 for ANY non-zero element of ker B^T, that is, no
  small dependency among the equations at all, consistent or not; and the system as a
  whole must be inconsistent. Tseitin on a connected graph has one dependency, of
  weight n. The clause-wise system of a pigeonhole or clique formula has dependencies
  of weight 3 (in all instances checked, every dependent triple found was also
  inconsistent [per review]).

## Status of PHP in AC0[p]-Frege [search; papers not read]
One search today. Its summaries say: lower bounds for the pigeonhole principle in
AC0-Frege are classical (Ajtai); for AC0[p]-Frege the lower-bound problem has been open
since Razborov-Smolensky and is listed as open in Beame-Pitassi 1998 and Razborov 2016;
no result for the standard PHP was found. Titles seen and NOT read: arXiv 2610.40397
"Random (log n)-CNF Formulas Are Hard for Depth-2 Frege with Modular Gates"; arXiv
2609.35927 "Pseudo-solutions of polynomial systems and the lower bound problem for
AC0[p]-Frege systems"; arXiv 2509.16824 (ITCS 2026) "AC0[p]-Frege Cannot Efficiently
Prove that Constant-Depth Algebraic Circuit Lower Bounds are Hard". The first two bear
directly on this line and should be read before any further work on it.

## Two 2026 papers and how they bear on this line (2026-12-21 22:06:47 UTC; abstracts and introductions only)
C = papers/2610.40397.txt (Conneryd, arXiv 2610.40397v1; AI-assisted by its own
disclosure, C 22-25); Kr = papers/2609.35927.txt (Krajicek, arXiv 2609.35927v2). Proofs
NOT read. This replaces the [search] paragraph above as the better source.
[cited]
- C 1620-1624 (Remark A.7), on PHP and the tradeoff: Razborov's degree bound for
  pigeonhole variants has parameters that "seem insufficient", and the generic
  estimate "is also insufficient to extract a meaningful bound from the tradeoff in this
  case". C 1126-1146 (Thms A.1, A.2): the tradeoff needs degree above n/2 - g with n the
  NUMBER OF VARIABLES. [by hand] PHP has mn variables and degree bounds of order n, so
  no depth-2 bound for PHP follows this way; PHP in constant-depth AC0[p]-Frege appears
  open, depth 2 included, as far as these two introductions say.
- C 93-94: "it has been an open problem since [Raz87, Smo87] to prove lower bounds for
  AC0[p]-Frege"; C 101-129: Braun's Res(xor) bound for bit-PHP by a "common-multiplier
  method" resting on Razborov's polynomial-calculus degree bound for PHP, and Pang's
  black-box tradeoff: "strong enough polynomial calculus degree lower bounds imply
  AC0[p]-Frege lower bounds".
- C 130-135: the tradeoff's parameters: for depth l >= 3 it needs polynomial calculus
  degree at least n/2 - o(n / log^(l-2) n), and "such strong degree lower bounds are not
  known for any poly(n)-size formula"; for depth 2, n/2 - o(n) suffices.
- C 137-147 (Thm 1.1, Cor 1.2): random k-CNF with n 2^k clauses, omega(1) <= k <= O(log n),
  needs degree above n/2 - 4n/sqrt k over every field, hence size
  exp(Omega_p(sqrt k log n)) in depth-2 AC0[p]-Frege. C 156-162 (Thm 1.3): a matching
  degree UPPER bound n/2 - n ln(k)/2k + O(n/k), so (abstract) "other formula families are
  needed to obtain lower bounds for full AC0[p]-Frege through Pang's tradeoff".
- Kr 16-22, 48-56: the AC0[p]-Frege lower bound problem for a polynomial system reduces
  (his [8]) to the existence of a "pseudo-solution"; for the negation of PHP a candidate
  was proposed and left open ("[8, Problem 4.4]"); this paper reduces it further to "a
  mild (sub-exponentially small) lower bound for the error particular search trees
  solving a problem about PHP-type restrictions must make". Kr 105-124: PHP_n with n+1
  pigeons, functional (it includes x_(i j1) x_(i j2) = 0), as polynomial equations.
[by hand] Bearing on 398 and sp368:
1. There are now three separate routes to bounded-depth Frege with MOD gates: Xiao's
   local evaluations (ours, sp349-368), the Braun-Pang common-multiplier route through
   polynomial calculus degree, and Krajicek's pseudo-solutions. 398 says the first does
   not reach pigeonhole formulas as built. The other two are aimed AT pigeonhole: Braun's
   multiplier comes from PHP's degree bound, and Krajicek's candidate is for PHP. So PHP
   is the common target, and the place to look for a transfer is whether a local
   evaluation can be built from a pseudo-reduction operator or a pseudo-solution instead
   of from shifts. Not examined.
2. Both lines have a stated ceiling of the same shape as our sp366 one. C: random
   k-CNFs cannot give depth >= 3 through Pang's tradeoff (their Thm 1.3). Ours: any
   local-evaluation bound is of D^(O(1)/d) type and Tseitin has short bounded-depth
   proofs. Neither passes the Filmus-Pitassi-Santhanam threshold [repo, sp366].
3. C's key property is that small sub-formulas are satisfiable and medium ones expand
   (C 195-201). That is the same "locally consistent, globally inconsistent" requirement
   that 398 found the clause-wise parity system of PHP to violate at three equations; in
   C it is asked of the CNF itself, not of a parity system containing it. This suggests
   the obstruction in 398 belongs to the parity-system bridge, not to PHP. [by hand]
4. Status wording: C calls AC0[p]-Frege lower bounds a long-open problem and gives a
   depth-2 bound; Xiao's claim (Dec 2026, unrefereed) postdates both papers. Whether
   C's depth-2 system and Xiao's printed system are comparable was not checked.
