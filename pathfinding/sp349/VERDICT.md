# 349: independent check of Xiao, "Exponential Lower Bounds for AC0[p]-Frege on Tseitin Formulas"
arXiv 2612.22450 v1 (14 Dec 2026, single author, unrefereed; 16 pages). Read from papers/ (PDF text).

## Verdict
NO GAP FOUND. Sections 2, 3, 4 and Appendix A check out line by line by hand. Section 5 checks out;
its two random-matrix inputs were checked against the cited source on 18 Dec (Section 8). Appendix B (an alternative proof of the
spectral gap) and the Lean development were not checked. This is one reader's check of a three-day-old
preprint claiming a long-open result; it is not a certification. I would describe the status as
"unrefuted after an independent line-by-line read", not as "verified".

Labels: [paper] = statement read in the paper; [by hand] = I re-derived the step; [computed] = scripts/;
[mem] = my background knowledge, not looked up.

## 1. The exact theorem [paper]
Theorem 1.1. "Fix a prime p and take q in {2, 3} with q != p. The formulas F_{b,q} of Section 2 are explicit
unsatisfiable CNFs of width at most three with N = 3qb(b-1)/2 variables and O(N) clauses. There is a constant
C_p such that for all sufficiently large b and every integer d >= 1, each AC0[p]-Frege refutation of F_{b,q}
of depth at most d and size S satisfies (C_p log(S+2))^d >= b^(1/100)." Sentence after: "Here the rules are
those of Section 2.2 and size counts all nodes of the written formulas." So S >= exp(Omega_{p,d}(N^(1/(200d)))).
- Formula: Tseitin flow constraints mod q with unit charge at one vertex, one-hot variables x_{e,a}, on the
  graph G_b: b paths of b vertices, plus a cross edge (i,j) -> (j,i) for i < j; n = b^2 vertices, degree <= 3.
- System: Pang's unbounded-disjunction calculus (his Def. 8.1) with MOD_{p,j} gates: lines are formula trees;
  rules weakening, cut, merging/unmerging; axioms excluded middle and the MOD recurrence; depth counts
  disjunctions and MOD gates; size = total tree nodes of all lines. Syntactic, not semantic.
- Lean, as the paper describes it (Section 6; repository not opened): "We formalized the unit-charge case
  of Theorem 1.1"; for b >= 10^6000 the bound b < (48(p-1)(floor(log2 S)+2))^(100d); the formal proof
  "derives a sufficient spectral gap by Gaussian integration by parts for resolvents", so it follows the
  route of Appendix B and not the limit theorem cited in Section 5.2.
- AI use, as stated: "OpenAI Codex was used to assist in proving several auxiliary lemmas, performing formal
  verification, and editing parts of the manuscript".

## 2. Architecture
(a) Proposition 3.2 (generic; no Tseitin, no q): if a width-3 CNF has a "local evaluation through degree D"
    with dim U >= dim V / 2, then depth-d size-S refutations force
    D < 100(p+1) ((p-1) ceil(4 log(4S+4)))^d.
    A local evaluation (Def. 3.1) is: linear maps T_i on a space V over a field of characteristic p, one per
    variable, and a subspace U, such that on U products of at most D of the T_i depend only on the set of
    indices, and every clause's violation polynomial vanishes on U.
(b) Lemma 4.2: F_{b,q} has one with D = L = floor(b^(1/100)), given
(c) Lemma 4.1: an equivariant choice of vertex potentials s(c) for edge labelings c that is stable under
    changing at most L edge labels, for a 1 - o(1) fraction of c.
Type of argument: Razborov-Smolensky approximation of each disjunction by a product of t = O(log S) factors
1 - Q^(p-1), with errors measured by RANK on a space of operator-valued pseudo-solutions instead of by a
count of Boolean inputs. No random restriction, no switching lemma, no lifting.
Load-bearing new steps: (i) Lemma 3.4, rank reduction with non-commuting operators; (ii) the choice of one
subspace W of minimum growth (Section 3.1), which costs a factor r <= 2 because U is half of V; (iii) the
construction of the operators from stable potentials (Sections 4-5).
How the known obstacles are met:
- "No Boolean input satisfies all clauses": the approximants are evaluated on the operators T, and all
  clause violations vanish on U. Soundness is tracked on a single vector xi (Lemma 3.5).
- p vs q: p != q is used in exactly one place, the existence of an element omega of order q in an
  extension of F_p (proof of Lemma 4.2). The edge operators are shifts of labelings twisted by powers of
  omega; the vertex equations hold as operator identities prod X_e^(B_ve) = omega^(beta_v) on U. For q = p
  there is no such omega and the construction does not start.
- Why Tseitin: the unsatisfiability is a global parity; the twisted shifts satisfy every local equation and
  commute on U only in products of at most L distinct edges, so the global product is never formed.

## 3. Line-by-line check [by hand]
Section 3.
- Order-independence on U through degree D gives: polynomials of degree <= D agreeing on the cube act
  equally on U; an identity at a vector of U may be multiplied on the LEFT by a polynomial while the total
  degree stays <= D. Correct, and it is the device used everywhere.
- Lemma 3.3 (rank(F|Z) <= r rank(F|W)): correct. Y = ker(F|W); F M y = M F y = 0 by reordering on y in U;
  minimality of W gives dim MY >= r dim Y; subtract from dim Z = r dim W.
- Lemma 3.4: correct. I checked: commutation and idempotence of the G_i on Y = F_P W (degree h + 3a); zero
  common kernel; the inductive choice of coefficients (rank(M1|Y_j) >= rank(M0|Y_{j+1}) +
  (dim Y_j - dim Y_{j+1})/2, by rank-nullity for G_j on the image M1(Y_j), which contains M0(Y_{j+1}) inside
  ker G_j); F_P Q(T) W = M Y; the new kernel contains the old one and Q(T)W (degree h + (p+1)a, and
  Q - Q^p vanishes on the cube); the count R(P') <= R(P) - dim F_P Q(T) W.
  [computed] scripts/rank_half.py: the inner claim (some 0/1 combination has rank >= dim Y / 2) holds in
  all 1,450 random instances over F_2, F_3, F_5 by brute force over the coefficients.
- Section 3.3: degrees ((p-1)t)^j at depth j; (3/4)^t dim Z per disjunction; 2S (3/4)^t < 1 for
  t = ceil(4 log(4S+4)) (checked: (4S+4)^(-1.15) < 1/(2S)); a nonzero xi in W in all kernels exists. The
  telescoping identity B_A = sum_i V_i B_{A_i} is exact.
- Lemma 3.5 / Appendix A: I re-derived every rule: (A.1), exactness (A.2) for disjunctions of at most three
  children, input clauses, excluded middle, both weakenings, cut, merging and unmerging, the empty MOD
  axioms, the recurrence axiom and its four clause forms. Each holds; the largest degree used is 15a, within
  D >= 100(p+1)a. MOD gates are represented exactly (Fermat), only disjunctions are approximated.
Section 4.
- (4.4): from a good c, any word in the X_e using at most L distinct edges acts as
  omega^(beta . d_c(a)) v_[c+a]; the telescoping uses that a representative of support < n/2 is unique.
  Correct. Consequently the T_{e,a} act on U as the orthogonal idempotents of a commutative group algebra
  in any product of at most L distinct edges (property 1).
- (4.5) and the vertex clauses: d_c(a + B^T 1_v) = d_c(a) + 1_v, so the phase is omega^(beta_v); with
  X_e T_{e,a} = omega^a T_{e,a} the violation polynomial of a forbidden tuple is annihilated. Edge clauses
  vanish by the idempotent identities. Correct. dim U >= dim V / 2 follows from the 1 - o(1) good fraction.
Section 5.
- Equivariance (4.1): sign conventions checked: h_ij changes by g_i0 - g_j0, the rounded labels by g_i0,
  the path potentials by g - g_i0; they cancel. Correct on every input.
- A change of at most L edge labels changes h only in rows and columns of at most L centres. Correct.
- Lemma 5.1 (stability of the maximiser of the minimum over deletions): correct as a deterministic
  statement: the candidate v with I deleted has value >= lambda_1 - E_0 for the changed matrix; for a
  maximiser w, x = w with I deleted has x*Ax >= lambda_1 - E_0, and the gap gives 1 - |v*x|^2 <=
  E_0 (1 + b^(3/4)). [computed, floating point] the deletion loss ratio was at most 4.3 against the claimed 12.
- Phase fixing by H(w) = sum alpha_i J_q(w_i), the union bound over exp(O(L log b)) perturbations, and the
  rounding with random offsets: correct; exponents checked (L log b = o(b^(1/10)); argument error
  O(b^(-1/25)); exceptional coordinates o(b)).
- Averaging: fix Z good for most c, then fix the rounding randomness good for most c. Correct.

## 4. What I did not verify
- The two random-matrix inputs of Section 5.2: the edge-gap limit (cited to Ramirez-Rider-Virag, Thm 1.1 and
  Prop. 3.5) and the unitary invariance of the top eigenvector of the GUE. Both are standard [mem]; sources
  not opened. [computed, floating point, b = 100, 400, 1000] the event (5.2)-(5.3) held in 97 to 100 percent
  of samples (scripts/gue_check.py); this says nothing about the asymptotic regime the proof needs.
- Appendix B (direct proof of a gap b^(-0.77)): not checked.
- The Lean development: not opened (third-party code).
- That the system of Section 2.2 is equivalent to the usual AC0[p]-Frege up to polynomial size and constant
  depth. It is Pang's Definition 8.1, which follows Buss et al.; I checked by hand only that conjunction
  introduction is derivable, not the simulation.
- "Sufficiently large b" is astronomically large: several steps use Markov bounds with probabilities like
  b^(-1/100), and the paper's own formal statement starts at b >= 10^6000. The theorem is asymptotic.

## 5. Consistency with known results [by hand]
- AC0[q]-Frege refutes Tseitin mod q efficiently by counting [mem]. No conflict: for p = q there is no
  omega of order q in characteristic p.
- Resolution refutes Tseitin on G_b in size q^(O(b)) poly (treewidth about b) [mem; G_b has a K_b minor]. No
  conflict: the bound exp(b^(1/(100d))) is far below it, and the construction cannot take L above about
  b^(1/10) (its own exponents).
- Depth: at d of order log b the bound is constant, so there is no conflict with polynomial-size Frege
  proofs.
- Low-treewidth graphs: on a cycle no labeling is good even for L = 1 (two single-edge changes at
  distance above n/10 give potentials whose difference is an arc), so the method proves nothing there, as
  it must.
- Pang's Proposition 8.2 and the remark in ECCC TR26-316 that its hypothesis "is a form of SETH for PC":
  different sufficient condition; nothing here establishes PC degree near n/2.
- A consequence that could be used to test Proposition 3.2: a CNF of width 3 with polynomial-size
  resolution refutations cannot have a local evaluation with dim U >= dim V / 2 through degree above
  C_p log N. A construction of one (for instance for a graph ordering principle) would refute the
  proposition. I know of none.

## 6. Follow-ups and errata (17 Dec 2026)
arXiv listing: v1 only, "16 pages, 1 figure. Lean 4 formalization available". One web search found no
comment, erratum or follow-up.

## 7. Small remarks
- The AI-use statement says "reviewed by the authors"; the paper has one author.
- Proposition 3.2 is stated for width at most three; the width enters only through (A.2) and the degree
  count for input clauses.

## 8. Addendum (18 Dec): the two random-matrix inputs of Section 5.2, against the source
Source read: Ramirez, Rider, Virag, "Beta ensembles, stochastic Airy spectrum, and a diffusion",
arXiv math/0607331 v4 (papers/rrv.txt): the law (1.1), Theorem 1.1 and Proposition 3.5 with the surrounding
sentences.
- Law. (1.1) there is the density proportional to exp(-beta sum lambda_k^2 / 4) prod |lambda_j - lambda_k|^beta,
  and "When beta = 1, 2 or 4 this is the joint density of eigenvalues for the Gaussian orthogonal, unitary,
  or symplectic ensembles". Xiao's A has entries of mean square 1/b, so sqrt(b) A has matrix density
  proportional to exp(-tr M^2 / 2), which is (1.1) at beta = 2 [by hand]. Matches "The eigenvalues of
  sqrt(b) A have joint law (1.1) ... with parameter 2".
- Theorem 1.1 as printed: "With probability one, for each k >= 0 the set of eigenvalues of H_beta has a
  well-defined (k + 1)st lowest element Lambda_k. Moreover, let lambda_1 >= lambda_2 >= ... denote the
  eigenvalues of the Hermite beta-ensemble. Then the vector (n^(1/6) (2 sqrt(n) - lambda_l))_{l = 1..k}
  converges in distribution as n -> infinity to (Lambda_0, Lambda_1, ..., Lambda_{k-1})."
  With n = b and eigenvalues sqrt(b) lambda_l(A): n^(1/6)(2 sqrt(n) - sqrt(b) lambda_l(A)) =
  b^(2/3)(2 - lambda_l(A)) [by hand]. This is the convergence Xiao uses, for k = 2, jointly.
- Proposition 3.5 as printed: "The H_beta eigenvalues are a.s. distinct with no accumulation point." So
  Lambda_0 < Lambda_1 almost surely, and b^(2/3)(lambda_1 - lambda_2) converges in law to an almost surely
  positive variable; hence it exceeds b^(-1/12) with probability tending to one [by hand]. The gap
  b^(-3/4) of (5.2) follows. lambda_1 >= 1 and the norm bound follow from lambda_1 -> 2 and the symmetry
  A -> -A of the law [by hand].
- Top eigenvector. No source is needed: the density depends on tr(A^2) only, so the law is invariant under
  conjugation by every unitary; the spectrum is simple almost surely; hence the law of the top eigenline is
  invariant under the unitary group, which makes the moduli of its coordinates those of a normalized
  standard complex Gaussian vector [by hand].
Result: both inputs are used correctly. Section 5.2 no longer rests on anything I have not read, apart from
the refereed status of the cited theorem itself (J. AMS 2011 per Xiao's reference list). Appendix B and the
Lean development remain unread. The verdict is unchanged: no gap found.
