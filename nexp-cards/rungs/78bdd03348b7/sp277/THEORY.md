# sp277: statements and proofs

Notation. F = F_2, N = 3n, u = (x, y, z) in F^N with three n-bit blocks, x∘y the coordinatewise
product, q_i(u) = z_i + x_i y_i, G = {u : q(u) = 0} (the product graph, 2^(2n) points),
C_A(u) = [Au in G] for A in GL_N(F), S_A = A^(-1) G its accept set. "Block i" is the span of the
coordinates x_i, y_i, z_i; G = G_1 x ... x G_n with G_i = {000, 100, 010, 111}.
A valid answer for card 78bdd03348b7 is a pair (L, T') with S_A = {u : last n coordinates of
T'(L u) are 0}.

Status marks: [P] proved here by hand, [L] Lean-checked (file given), [T] tested by script,
[H] heuristic / numerics only.

---------------------------------------------------------------------------------------------------
## T1. A uniquely satisfiable circuit hides inside a scrambled product graph  [P][L][T]

Identify F^n with the field K = GF(2^n) through a fixed F-basis (product written x*w).
For a circuit D on n input bits define the function on F^N

    E_D(x, y, z) = [x = 0 and z = 0]  or  [x != 0 and D((z + x∘y) / x)].

**T1(a).** If D accepts exactly one input w, then E_D = C_A for the invertible F-linear map
A_w(x, y, z) = (x, y, z + x*w). If D accepts nothing, E_D is the indicator of {x = 0, z = 0}.

Proof. For x = 0 both sides say z = 0 (0∘y = 0). For x != 0, D((z + x∘y)/x) holds iff
(z + x∘y)/x = w iff z + x*w = x∘y iff q(A_w u) = 0. A_w is linear because x -> x*w is, and it is
its own inverse. Lean: `lean/Sp277Embed.lean` (`accept_eq_preimage₂`, `accept_unsat`), stated for
any field K, any map p with p 0 y = 0 in place of x∘y.

**T1(b) (gate count).** E_D has a fan-in-2 gate list of length |D| + O(n^3) on 3n inputs
(one field inversion by x^(2^n - 2): n-1 squarings, n-2 multiplications; one more multiplication;
schoolbook multipliers; an irreducible polynomial of degree n is needed, computable in
deterministic polynomial time by Shoup's algorithm, cited from memory). The builder `scripts/embed.py` gives overhead 19, 51, 118, 235, 397 gates
for n = 2..6 (below 6n^3) and checks E_D = C_{A_w} on all 2^(3n) inputs for n <= 6.
`artifacts/E_D_n3.json` is one such list (54 gates, 9 inputs).

**T1(c) (decoding).** From any valid (L, T') for E_D one gets w in time poly(n) plus O(n)
evaluations of the gate lists of L, L^(-1), T'. Proof: T' is triangular, so for any
w' in F^(2n) the point psi(w') = L^(-1)(w', h(w')) with h_j = g_j(earlier coordinates) lies in S.
The points of S with x = 0 form the linear space K = {x = 0, z = 0} of dimension n, and
psi^(-1)(K) lies in the projection of L(K) to the first 2n coordinates, a space of dimension <= n.
So one of the 2n unit vectors e_k has psi(e_k) outside K, i.e. with x != 0, and then
w = (z + x∘y)/x (Lean: `decode`).

**Corollary T1.1 (resource-preserving reduction).** A procedure that solves (P) of 78bdd03348b7
for every gate list of length <= n^c computing some C_A, in time t(n) with a(n) advice bits,
yields: for every circuit D with n inputs, exactly one accepting input and |D| <= n^c - 6n^3,
that input is found in time t(n) + poly(n) with the same a(n) advice bits. Direction: (P) solver
=> unique-SAT search. Contrapositive: if unique-SAT search for such circuits cannot be done in
those resources, (P) cannot either.

Consequences, with their exact strength:
1. Polynomial time. If (P) is solvable in deterministic polynomial time without advice, then
   promise-UniqueSAT is in P (run the solver on E_D, decode, check D(w)), hence NP = RP by
   Valiant-Vazirani (cited from memory). So no polynomial-time structural method (quadratic-form
   decomposition, tensor rank, Lie algebra, any rewrite schedule) recovers the substitution from
   every gate list unless NP = RP.
2. Time 2^n. Brute force solves unique-SAT on n inputs in about 2^n |D| steps; the card allows 2^n
   steps in total. So a (P) solver inside the card's budget saves the factor |D| (up to n^c) over
   exhaustive search for arbitrary circuits.
3. Advice. The card allows n advice bits chosen after seeing the sample. If those n bits may all
   be spent on one gate list, the advice can simply be w and T1.1 gives no constraint for that
   single list. In the game the n bits are shared by the ceil((n+2)/2) + ceil((n+2)/2) = about n+2
   circuits of the sample, so a game-budget solver would give: for any n+2 uniquely satisfiable
   circuits, one n-bit program that outputs the solution of each within 2^n steps. In the
   evaluation-only model this is impossible (T2); with access to the wiring it is open and looks as
   hard as speeding up exhaustive search for general circuits by a polynomial factor.
4. ETH/SETH are not used as premises anywhere (their status is disputed as of December 2026).

**Corollary T1.2 (classification is easier than recovery).** On the family {E_D} labels are
trivial: every member with D having at most one accepting input accepts a 2^(-n) or 2^(-2n)
fraction (label 0). Yet recovery on this family is unique-SAT search. So "find the hidden
substitution" is strictly more than the classification game needs.

**Corollary T1.3 (semantic predicates).** The predicate "this gate list computes some C_A" is
coNP-hard: for an arbitrary circuit D on n-1 bits let D'(w) = [w = 0] or [w_1 = 1 and D(w_2..w_n)];
D' has exactly one accepting input iff D is unsatisfiable, and E_{D'} computes some C_A iff D' has
exactly one accepting input (0 inputs: a subspace of size 2^n; k >= 2 inputs: about k 2^(2n)
points). So a class K1 of card 01127185f516 that is decidable in polynomial time cannot be
"all gate lists that have a simplification of the stated form" unless P = NP.

---------------------------------------------------------------------------------------------------
## T2. Evaluation-only procedures need Omega(n 2^n) evaluations  [P], numerics exact [T]

Model. The procedure may depend on the gate list only through the values C_A(u) at points u of
its choice (adaptively), plus a(n) = n advice bits that are an arbitrary function of A. It outputs
a description of a set; it succeeds if the set is S_A.

**T2.** For every n >= 2: every such procedure that makes at most n 2^n / 2 evaluations fails for
some A in GL_{3n}(F). (Asymptotically the constant 1/2 can be any eps < 3 * 2^(-1/3) / e = 0.876.)
In particular the card's budget (2^n steps, each evaluation costing at least the gate count) is
out of reach for evaluation-only procedures, for every family of gate lists.

Proof. Fix an advice string; the procedure is then a deterministic decision tree. Let A be
uniform in GL_N. Give the tree more: whenever it evaluates a point v outside the span Q of the
previously *revealed* points and Av is in G, it is told Av ("reveal"), and v joins Q. Then it knows
A on Q, so evaluations inside Q are free and we may assume all evaluations are outside Q; each
answer is "no" or a reveal. A transcript with reveals at times t_1 < ... < t_j and values
g_1..g_j in G fixes the evaluated points; the revealed points v_1..v_j are linearly independent,
and for independent targets
    Pr[A v_i = g_i for all i <= j] = 1 / P_j,   P_j = prod_{i<j} (2^N - 2^i) >= c0 2^(Nj),
c0 = prod_{m>=1} (1 - 2^(-m)) > 0.288.
(a) At least k reveals happen with probability <= C(q,k) |G|^k / P_k <= (1/c0) C(q,k) 2^(-nk).
(b) Fewer than k reveals and a correct output: for a transcript with j reveals and output S_B,
correctness means A = sigma B with sigma in the linear stabilizer of G, and sigma(B v_i) = g_i.
The points B v_i are independent points of G; extend them to a basis of F^N by 3n - j further
points of G (G spans F^N). sigma is fixed by the images of these, which lie in G: at most
2^(2n(3n-j)) choices. So Pr[transcript and correct] <= 2^(2n(3n-j)) / |GL_N|, there are at most
C(q,j) 2^(2nj) transcripts with j reveals, and in total (b) <= sum_{j<k} C(q,j) 2^(6n^2) / |GL_N|
<= (1/c0) 2^(-3n^2) sum_{j<k} C(q,j).
Take k = 3n and q = n 2^n / 2: (a) <= (e q / 3n)^(3n) 2^(-3n^2) / c0 = (e/6)^(3n) / c0 and
(b) <= 3n C(q, 3n-1) 2^(-3n^2) / c0 <= 3n (e n / (2(3n-1)))^(3n-1) 2^(-n) / c0 (binomials
increase up to q/2 >= 3n-1, true for n >= 4). For n >= 4,
2^n ((a)+(b)) <= (0.19^n + 3n 0.5^(3n-1)) / 0.288 < 1; n = 2, 3 by the exact evaluation in
`scripts/bbound.py` (which also evaluates the exact expression for n <= 40, q = 2^n, n 2^n/2 and
0.8 n 2^n: always below 2^(-n) from n = 2 on). So each advice string is right on fewer than
2^(-n) |GL_N| matrices, and 2^n advice strings do not cover GL_N.  []

Remarks. The same bound holds for randomized procedures (average over the coins). It is tight up
to a factor O(n): T3 gives a randomized procedure with O(n^2 2^n) evaluations.
The counting step Pr[A v_i = g_i for all i] <= 1/P_j is Lean-checked for any finite field and
finite vector space: `lean/Sp277Fiber.lean` (`card_fiber_mul_le`). The transcript argument around
it is by hand.

---------------------------------------------------------------------------------------------------
## T3. Recovery from accepted points; the exact ambiguity  [P][L][T]

**T3(a) (quadric ideal).** The polynomials of degree <= 2 vanishing on G form the 3n-dimensional
space V = sum_i V_i, V_i = span(z_i + x_i y_i, x_i z_i + z_i, y_i z_i + z_i).
Proof: substitute z_i -> x_i y_i in a polynomial of degree <= 2 and reduce multilinearly; the
monomials z_i, x_i z_i, y_i z_i, x_i y_i all map to x_i y_i and every other monomial maps to its
own distinct monomial, so the kernel is spanned per block by the three pairwise sums.
(One block: Lean `quadric_vanishes_iff`.) Hence V' = {Q∘A : Q in V} for S_A.

**T3(b) (algorithm REC; `scripts/recover.py`).** Input: the space V' (any basis). Steps:
polar matrices M_Q(u,v) = Q(u+v)+Q(u)+Q(v) for Q in V'; the algebra
C = {X : X^T M = M X for all polar M}; split F^N by the elements of C into its atoms W_1..W_n;
in each W_i list the three nonzero common zeros p1, p2, p3 of V'; take the basis
(p1, p2, p1+p2+p3) of W_i as (x_i, y_i, z_i) directions; L = the coordinate map; T' = (x, y, z+x∘y).
Correctness: in hidden coordinates the polar space is all block-diagonal matrices with
alternating 3x3 blocks. X^T M = M X for M supported on block i forces the off-diagonal blocks
X_ij (j != i) to vanish (the images of the alternating 3x3 matrices span F^3) and X_ii in {0, 1}
(Lean `centralizer`). So C = {sum_i c_i 1_{W_i}}, its atoms are the blocks W_i = A^(-1)(block i),
S_A = sum_i (S_A ∩ W_i), and S_A ∩ W_i has exactly three nonzero points; in the basis
(p1, p2, p1+p2+p3) they are 100, 010, 111. Deterministic, polynomial time
(a linear system in 9n^2 unknowns).

**T3(c) (from points).** If P is a set of accepted points whose vanishing quadrics have dimension
3n, that space is V' and REC applies. A uniformly random accepted point kills a fixed quadric
outside V' with probability >= 1/16 (on G, parametrized by (x,y), it is a nonzero polynomial of
degree <= 4), so 11(4.5 n^2 + t) random accepted points suffice except with probability 2^(-t);
in the tests about 4.5 n^2 + 5 were enough (n <= 7). Consequences:
 - randomized evaluation-only recovery with O(n^2 2^n) evaluations (tight with T2 up to O(n));
 - (P) is in FP^NP: while the vanishing space has dimension > 3n, some basis quadric Q does not
   vanish on S_A; ask the oracle for an accepted u with Q(u) = 1 and add it. At most 4.5 n^2
   rounds. Together with T1: (P) sits between unique-SAT search and FP^NP.
 - the only missing ingredient for a deterministic 2^n poly(n) procedure is an explicit set of
   poly(n) 2^n points that meets every S_A in a quadric-generic subset (open; note that fixed
   subspaces fail: W = {z = x + y} has dimension 2n and meets G only in 0).

**T3(d) (ambiguity; answer to the Walsh-bias note on 78bdd03348b7).** The linear stabilizer of G
is S_3 wr S_n, of order 6^n n!: by (b) the blocks are canonical, so a stabilizing map permutes
them, and on one block exactly 6 matrices preserve G_i (Lean `stabilizer`): they permute the
three nonzero points. Dually, the characters of bias +1/2 on G_i are z, z+x, z+y, the one of bias
-1/2 is x+y+z (Lean `bias_values`), the four sum to zero, and any labelling of the three positive
ones as (z, z+x, z+y) gives valid coordinates. So the 4n extreme characters with their signs do
determine the inverse coordinates up to exactly this group. What the Walsh route does not give is
a cheap way to *find* them: locating a character of bias 1/2 among 2^(3n) from samples is a
noisy-parity search, whereas the quadric route needs only linear algebra on O(n^2) accepted
points. The cost is entirely in obtaining accepted points (T2), and from a gate list in the worst
case in unique-SAT search (T1).

---------------------------------------------------------------------------------------------------
## T4. Top AND over arbitrary gates of degree <= 2  [P] for the stated class, rest [T]/[H]

Setting: the gate list is an AND over m gates, gate j accepting iff g_j(u) = 0 with deg g_j <= 2
(symbolic expansion truncated at degree 2 certifies this), and the accept set is S_A. Then every
g_j lies in V', so W = span(g_j) is a subspace of V' with common zero set S_A. The earlier finding
on 78bdd03348b7 covers W = span(q_i ∘ A) only.

**T4(a) (closure).** Let cl_D(W) = span{m g : g in W, m a monomial, deg(m g) <= D} ∩ {deg <= 2},
iterated to a fixed point. cl_D(W) is contained in V' and computable in time n^(O(D)).
If cl_D(W) = V', REC recovers (L, T'), and the result is certified for any input: the gates lie in
the recovered V' and the recovered V' lies in the ideal generated by the gates.
**Proved class:** if W contains the n forms q_i∘A (for instance n visible forms plus any further
quadric gates, all mixed by an unknown invertible matrix), then cl_3(W) = V', because
x_i q_i = x_i z_i + x_i y_i and y_i q_i already span V_i together with q_i. More generally cl_3
succeeds for "triangular" W (peel a block whose q_i is in W, add V_i, repeat).

**T4(b) (dual description).** Identify V_i with the even-weight functions on the 4 points of
block i outside G_i. Then W corresponds to U = W^perp in (F^3)^n (per block: F^4 modulo the
all-ones vector), and the zero set of W is exactly G iff every nonzero u in U has a component
that is a nonzero even class. (Per block this says a subspace with zero set G_i contains q_i:
Lean `subspace_contains_q`.) Deciding this condition for a given U has the shape of regular
syndrome decoding (at most one chosen point per block).

**T4(c) (limits of the sub-procedures, numerics).**
 - n = 2: all 307 subspaces W of V with zero set G satisfy cl_3(W) = V (exhaustive).
 - n = 3: there are W with zero set G (5 quadric gates, 9 inputs; `artifacts/quad_n3.json`) where
   cl_3(W) = W and the centralizer of the polar space is not the block scalars, so both
   cl_3 + REC and REC alone fail; cl_4 succeeds. This is the smallest n for that failure.
 - n = 6: W with zero set G (13 gates, 18 inputs; `artifacts/quad_n6.json`) where cl_4(W) = W;
   cl_5 succeeds. n = 8 and n = 10: cl_4 stalls on 3 of 4 resp. 2 of 2 sampled instances of this
   kind, cl_5 succeeds in one round. So degree 4 is not enough in general; degree 5 sufficed in
   every instance tried (n <= 10). No bound on the degree is proved, and no instance needing
   degree 6 is known.
 - On the n = 6, 8 instances the centralizer of polar(W) is already the block scalars, so REC
   applied directly to W finds the blocks, and the block zero sets then give S_A (under the
   promise; without it this branch has no certificate).
 - Combined count (`scripts/combined.py`): among 4015 distinct W with zero set G at n = 3 and
   13743 at n = 4 (random subspaces, all dimensions), cl_4 reaches V in every case; direct REC
   fails on 656 resp. 933 of them. No W was found on which both cl_5 and direct REC fail. The
   sampling is biased to large W for n >= 6. Whether "closure of bounded degree, or centralizer"
   always succeeds is open; so is polynomial-time recovery for this class in general.

---------------------------------------------------------------------------------------------------
## Related work actually consulted
 - Subspace-hiding obfuscation (Zhandry), as summarized in Coladangelo-Liu-Liu-Zhandry,
   arXiv:2107.05692 (read: search summary only): membership programs of a subspace vs. a random
   superspace are indistinguishable under iO + injective one-way functions. T1 is the worst-case,
   assumption-free counterpart for exact recovery.
 - Galbraith-Li, ePrint 2022/1516 (obfuscating membership in algebraic sets) and Augot-Finiasz-
   Sendrier 2005 / Esser-Santini ePrint 2023/1568 (regular syndrome decoding): located by search,
   not read in full.
 - From memory, not re-read: Valiant-Vazirani; Kayal's equivalence tests (they use values of the
   polynomial, which the AND hides); Wilson and Ivanyos-Qiao on *-algebra decompositions;
   Williams' "improving exhaustive search" theorem (needs superpolynomial savings; T1.1 gives only
   polynomial ones, so no lower bound follows from it).
 - 2026 arXiv/ECCC search (two queries on equivalence testing with membership access and on
   recovering hidden linear maps from membership circuits) found nothing matching T1-T4.
