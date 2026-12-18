# 350: consequences of Xiao's Proposition 3.2 beyond his Theorem 1.1

Everything here is CONDITIONAL on Xiao, arXiv 2612.22450 v1 (unrefereed). In project 349 I re-derived his
Proposition 3.2, Lemma 3.5 / Appendix A and Lemma 4.2 by hand and found no gap; Lemma 4.1 I checked as
written for q = 2, 3. Nothing below has been checked by anyone else.
Labels: [Xiao] = his statement; [349] = re-derived by me in project 349; [by hand] = new argument here;
[computed] = scripts/count_reduction.py, exhaustive; [BGIP] = Buss, Grigoriev, Impagliazzo, Pitassi,
"Linear gaps between degrees for the polynomial calculus modulo distinct primes", journal version, read
today (Sections 1, 3, 8.2); [mem] = from memory.

## 1. Status in the literature (read today)
- [BGIP, Section 1]: "It follows from a result of Krajicek [14] that our linear lower bounds on the degree of
  PC refutations imply exponential lower bounds of AC0[q]-Frege proofs of the mod p principles when Mod-q
  gates are present only at the top (root) of formulas." So for the counting principles a bound was known
  only for MOD gates at the root.
- The classical lower bounds of Ajtai, Beame-Riis and Buss et al. for counting principles concern
  bounded-depth Frege with Count_p AXIOMS, not MOD_p gates [mem; not re-read].
- A web search today returned several 2019-2026 papers that call superpolynomial lower bounds for
  AC0[p]-Frege a major open problem (search summaries only). I found no paper stating a lower bound for
  Count_q in AC0[p]-Frege with unrestricted MOD_p gates.
- The reduction from Tseitin mod p on a bounded-degree graph to the counting principle IS in print, at
  the level of low-degree polynomial definitions: [BGIP, Section 3, Lemma 4 and Section 8.2, Lemma 24]
  ("TS_n(p) is (d1, d2) reducible to MOD_p^m, where m = n + nrp, d1 = 2pr and d2 = 2pr"). Each variable of
  the counting principle is defined from the edge variables at one vertex or one edge, and "each single
  equation is a tautological consequence of a constant number of equations of TS_n(p)".
  It is a reduction for polynomial calculus, not for Frege proofs.

## 2. Proposition 3.2 for clauses of any width [by hand]
Definition 3.1' (change in item 2 only). A local evaluation through degree D with clause budget D0 of a
CNF F: maps T_i on V, a subspace U, such that (1) as in Xiao; (2') every clause C of F has a sub-clause C0
(a subset of its literals) with deg f_C0 <= D0 and f_C0(T) u = 0 for all u in U.
Proposition 3.2'. If F (any width) has such a local evaluation with dim U >= dim V / 2, and a refutation of
depth d and size S in Xiao's calculus, then with t = ceil(4 log(4S+4)) and a = ((p-1)t)^d:
   D < max{100(p+1) a, a + D0 + 1}.
Proof. Xiao's proof [349] uses the width of the CNF in one place only: an initial clause C must satisfy
B_C ~ 1 on the common vector xi (Appendix A, "Small connectives and initial clauses"). Replace that case
by the following. Let C = OR_{i in I} l_i with b_i the polynomial of the literal l_i, and I0 the index set
of the sub-clause. If |I| = 1 the line is the literal and f_C = 1 - b vanishes on U. Otherwise (A.1) gives
(1 - B_C) b_i ~ 0 for every i in I. Write P0 = prod_{i in I0} (1 - b_i) = f_C0 and use the polynomial
identity 1 = P0 + sum_{i in I0} b_i prod_{j in I0, j < i} (1 - b_j). Then
   1 - B_C = (1 - B_C) P0 + sum_{i in I0} [prod_{j<i} (1 - b_j)] (1 - B_C) b_i.
The first term is ~ 0 because P0(T) xi = 0 and an identity at xi may be multiplied on the left; each other
term is ~ 0 by multiplying (1 - B_C) b_i ~ 0 on the left. Degrees: at most a + D0 + 1 <= D. All other cases
of Appendix A are unchanged (they never mention the width). QED.
Remark. For a clause of constant width w one can take C0 = C, D0 = w.

## 3. Counting principles
Count_q^N: variables y_S for the q-subsets S of [N], N not divisible by q; clauses (cover) OR_{S contains u}
y_S for each u, and (disjoint) not y_S or not y_S' for intersecting S != S'. The cover clauses are wide.

Substitution [by hand, following BGIP with a simpler grouping; computed]. Let G be a graph of maximum
degree 3 with m edges and charge beta in {0,1}^V of total sum 1 mod q (unit charge: one vertex). Universe:
q elements (v, e, 1..q) for every incidence, plus beta_v elements at v; its size is 2qm + 1. For a flow f let
o(v,e) = B_{v,e} f_e mod q. Edge block of e = (u -> w), when o(u,e) != 0: the first o(u,e) elements of slot
(u,e) with the first q - o(u,e) elements of slot (w,e). Vertex blocks of v: the remaining elements at v, in a
fixed order, in consecutive groups of q. The number of remaining elements at v is
sum_e (q - o(v,e)) + beta_v, divisible by q exactly when the vertex equation holds.
Define r_S(x): for an edge block, the variable x_{e,a}; for a set that is a vertex block at v under some
value tuples of the edges at v, the OR over those tuples of the products of the x_{e,a_e} (a Boolean function
of at most 3q variables, as a multilinear polynomial of degree at most 3q); r_S = 0 for all other S.
[computed] scripts/count_reduction.py, exhaustive: (T1) for every flow the blocks never overlap and they
partition the universe iff B f = beta; (T2) every clause of Count_q after substitution follows from the
Tseitin clauses at ONE vertex (the one-hot clauses of its edges and its vertex clauses), on all 0/1
assignments of those variables. Passed for K4 (q = 2, 3, 5), the prism (q = 2, 3), K4 with charge (1,1,1,1)
(q = 3) and a path with vertices of degree 1 and 2 (q = 3).

Lemma 3.1 (substituted local evaluation) [by hand]. Let (T, V, U) be Xiao's local evaluation of F_{b,q}
through degree L [Xiao, Lemma 4.2]. Put T'_S = r_S(T). Then (T', V, U) is a local evaluation of
Count_q^N, N = 2qm + 1, through degree D' = floor(L / (3q)) with clause budget D0 = q + q^3, in the sense of
Definition 3.1', and dim U >= dim V / 2 is unchanged.
Proof. (1) A product of at most D' of the T'_S is a polynomial of degree at most L in the T, and r_S is
0/1-valued on the whole cube, so r_S^2 and r_S agree on the cube and products depend only on the set of
indices (polynomials of degree <= L agreeing on the cube act equally on U [349]). (2') For a disjointness
clause the violation polynomial is r_S r_S'; for a cover clause take the sub-clause of the sets S containing
u with r_S not identically 0: at most q edge blocks and at most q^3 vertex blocks. In both cases the
substituted violation polynomial h(x) depends on the variables of the edges at one vertex and vanishes at
every cube point satisfying the Tseitin clauses C_1..C_k at that vertex (T2). Then
h = h prod_j (1 - f_{C_j}) + h (1 - prod_j (1 - f_{C_j})): the first term vanishes on the whole cube, the
second is a combination of the f_{C_j} with polynomial coefficients on the left; both act as 0 on U, the
second because f_{C_j}(T) u = 0. All degrees are constants depending on q, below L for large b. QED.

Corollary 3.2 (conditional). Suppose Xiao's Lemma 4.1 holds for q (he states it for q = 2, 3). Then for
every prime p != q there is a constant C = C_{p,q} such that for all large b, with N = 3q b(b-1) + 1, every
refutation of Count_q^N of depth at most d and size S in the calculus of his Section 2.2 satisfies
(C log(S+2))^d >= b^(1/100), i.e. S >= exp(Omega_{p,q,d}(N^(1/(200d)))).
Proof. Lemma 3.1 and Proposition 3.2' with D = D' = floor(b^(1/100)/(3q)). QED.
Other N: if N' = N + qk, fixing k disjoint blocks to true and every set meeting them to false turns a
refutation of Count_q^{N'} into one of Count_q^N of no larger size and depth [by hand; standard]. Residues
other than 1 mod q, for prime q: a charge of total sum c != 0 is renamed to total sum 1 by multiplying flow
values by c^(-1) [by hand]. Xiao says his proof "works for every such charge" of total sum one; his Lean
development covers the unit charge only [Xiao, Sections 2.1 and 6].

## 4. All moduli q coprime to p
Width. The one-hot edge clause has width q, so Xiao's width-3 statement forces q <= 3. With Proposition 3.2'
(or already with his own (A.2) for a constant number of children, at degree cost (q+2)a) the width is no
obstacle [by hand].
Lemma 4.2 for general q. His proof uses: an element omega of order q in an extension of F_p, q invertible,
the character identities of Z/qZ, and omega^x != omega^y for x != y mod q [349]. All hold for every q >= 2
coprime to p, prime or not [by hand].
Lemma 4.1 for general q: where q enters [by hand; every step below was re-derived with q a general
integer >= 2, using the derivations of project 349, which were symbolic in q]. Coprimality with p is not
used in Lemma 4.1 at all; it is used only in Lemma 4.2.
 Step (Xiao, Section)                               Role of q                              General q
 4.1 potentials mod constants, min support,        values in Z/qZ only                    unchanged
     uniqueness of a representative of support
     < n/2
 5.1 path integration t(c), h_ij (5.1), change     arithmetic in Z/qZ                     unchanged
     of h under gradients by g_i0 - g_j0
 5.1 A(h)_ij = Z_ij zeta^(h_ij), zeta = e^(2 pi    zeta^h is a unit complex number; Z_ij   unchanged
     i/q); A(h) is GUE for fixed h                 has a rotation-invariant law
 5.1 conjugation by D_r = diag(zeta^(r_i));        r in (Z/qZ)^b; stabilizer of an edge    unchanged
     stabilizer = constants                        array on K_b is r_i = r_j for all i, j
 5.2 spectral event (5.2), (5.3)                   none (statement about one GUE matrix)   unchanged
 5.3 Lemma 5.1 (maximiser of the minimum over      none                                    unchanged
     deletions is b^(-1/10)-close to v)
 5.4 J_q(z) = |z| exp(i q arg z): invariant        Lipschitz constant 1 + 2q, from         constant
     under multiplication by zeta                  |u^q - v^q| <= q |u - v|                O_q(1)
 5.4 H(D_r w) = H(w), H(e^(i theta) w) =           exponent q; the rotation gamma(w) is    unchanged
     e^(i q theta) H(w)                            fixed up to a q-th root of unity
 5.4 E|H(w) - H(v)|^2 <= (1+2q)^2 b^(-1/5); tail   constant (1+2q)^2 in the exponent;      constants
     exp(-b^(1/10)/(1+2q)^2); union bound over      number of perturbations at most         O_q(1);
     perturbations                                 (1 + qm)^L = exp(O_q(L log b))          L log b =
                                                                                           o(b^(1/10))
 5.4 (5.6): rotation error = arg(H(w)/H(v)) / q    division by q helps                     unchanged
 5.4 rounding e^(i theta_i) w_i to the nearest     q sectors of half-width pi/q; expected  O_q(b^(1 -
     zeta^a; margin b^(-1/200)                     near-boundary count q b^(1-1/200)/pi    1/200))
 5.4 remaining root ambiguity                      shifts all labels by one element of     unchanged
                                                   Z/qZ: a constant, removed mod constants
 4.1 proof: changed vertices <= L b + o(b) b       none                                    unchanged
So for every fixed integer q >= 2 the statement of Lemma 4.1 follows by Xiao's proof with constants
depending on q, PROVIDED his proof is correct for q = 2, 3. "Sufficiently large b" now depends on q.
Conclusion (conditional): Theorem 1.1 and Corollary 3.2 hold for every q >= 2 coprime to p, with constants
depending on p and q. For Corollary 3.2 with composite q, passing to other residues of N needs the residue
to be a unit mod q.

## 5. Remark: relation to Pang's condition [sketch, NOT proved]
A degree-K pseudo-reduction operator R for F in the sense of Alekhnovich-Razborov (R linear on polynomials
of degree <= K, R(1) = 1, R kills axiom multiples, R(x R(g)) = R(x g) below degree K) [mem] gives operators
T_i v = R(x_i v) on V = R(polynomials of degree <= K) and a subspace U = R(polynomials of degree <= K - D)
satisfying (1) and (2) of Definition 3.1 through degree D. The half-dimension condition then asks that the
space of reduced polynomials grows by at most a factor 2 between degree K - D and K. For multilinear
monomials that happens only around degree n/2, which is the regime of Pang's Proposition 8.2 (a PC degree
bound within o(n) of n/2). I have not checked the details (the top degree, and the dimension of the image
of R), so this is a guide to why Xiao leaves that setting: in his group-algebra space the operators are
invertible shifts and nothing grows.

## 5a. Lean [Lean]
lean/WideClause.lean (Mathlib only; compiled with lake env lean, exit 0, no output besides the axiom lines;
no sorry). Abstract ring identities, WITHOUT the degree bookkeeping:
- SP350.wide_clause (axioms propext, Quot.sound): for an ideal I of a commutative ring, an element B and a
  list l: if (1 - B) * b is in I for every b in l and the product of the (1 - b) is in I, then 1 - B is in I.
  This is the initial-clause case of Proposition 3.2' with "vanishes at the common vector" replaced by
  membership in an ideal.
- SP350.one_sub_prod_mem_span and SP350.split_mem (axioms propext, Classical.choice, Quot.sound): 1 minus the
  product of the (1 - f) lies in the ideal generated by the f; hence h is in I when every f is in I and
  h times that product is in I. This is the splitting used in Lemma 3.1.
Not formalized: Xiao's Definition 3.1 and Proposition 3.2 themselves, the non-commutative setting (where
only left multiplication within the degree budget is allowed), the degree bounds, the substitution, the
counting-principle CNF. The Lean file checks the algebra of the two new steps and nothing else.

## 6. What is and is not claimed
- New relative to Xiao's paper: Proposition 3.2' (any width), the counting-principle corollary, the
  remark that q need not be 2 or 3. I have not searched the 2026 literature beyond one web search; someone
  may have noted these.
- Everything is conditional on his Lemma 4.1 and Proposition 3.2, and on the calculus of his Section 2.2
  being a fair form of AC0[p]-Frege.
- The corollary is for the CNF form of Count_q with one variable per q-subset; N grows like b^2 while the
  number of variables grows like N^q.

## 7. Outcome of the independent review (Opus, 18 Dec) and what changes
The coordinator's reviewer confirmed Sections 2, 3 and 4 and the script, given Xiao. Its points, with my own
check where I made one:
- Section 2: Xiao's own (A.2) already handles any constant width (cost w + 2a), so Tseitin with general q
  needs no new proposition. Proposition 3.2' is needed only for the wide cover clauses of Count_q. The "+1"
  in its bound is slack. [agreed; I had noted the first point in Section 4]
- Section 3, novelty: the substitution of Section 3 is the construction of BGIP Lemma 4. For q in {2,3} the
  corollary also follows from Theorem 1.1 alone by lifting BGIP's reduction to Frege proofs, at depth d + 2;
  the operator route keeps depth d. So the corollary is folklore-level given Xiao, and is to be presented
  as BGIP's reduction. [the lifted reduction is the reviewer's statement; I did not write it out]
- Other N, better than my restriction argument: extend the local evaluation, T'_S = I on k disjoint padding
  blocks and T'_S = 0 on every other set meeting the padding. [by hand, checked: property (1) holds since
  I and 0 commute with everything; a padding element's cover clause has the sub-clause {y_P} with violation
  1 - I = 0; a disjointness clause with a padding block has product 0.]
- Other residues: Lemma 4.2 never uses that the charge sums to 1, so a 0/1 charge with c ones gives
  N = 2qm + c for every c. [agreed from my 349 reading; computed: K4 with two ones passes for q = 3, 5.]
  With padding, every large N not divisible by q is covered.
- Section 4: confirmed as a reading with local re-derivations. Composite q mostly reduces to its prime
  factors, so the content is primes q >= 5.
- Status of the problem, as read by the reviewer and NOT by me: Count_q for AC0[p]-Frege with unrestricted
  MOD_p gates is listed as open in Buss's 2011 slides, in Krajicek's list, in Buss et al. 1996, and in
  Fleming-Pitassi, ECCC TR21-061, Section 6. Xiao's v1 does not mention counting principles [also my
  reading of the paper].
- Script: confirmed, including mutation tests by the reviewer. I added three instances: a charged vertex of
  degree 2 with q = 2, and K4 with two unit charges for q = 3 and q = 5. All ten instances pass.
