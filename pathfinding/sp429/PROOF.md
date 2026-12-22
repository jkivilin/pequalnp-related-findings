# SP429 PROOF: deterministic acceptance-probability estimation and an E^NP lower bound for C[M, F]

2026-12-22, executor claude-opus-5-5 (AI model), following PLAN.md. Version 3: revised after the planner's two review
rounds (REVIEW.md) and an independent review of v2; earlier versions are kept as PROOF-v1.md and PROOF-v2.md.
Status: proved by AI models, reviewed by AI models, not refereed; imports as listed in Section 3; novelty means
"not found in the literature searched" (Section 2).

Labels: [proved here] = argued in this file; [quoted: src, place] = imported verbatim (quotes are from the text
layer of the PDFs named in Section 3); [assumed] = used without a source statement that covers it exactly (each
one is listed again in Section 8).

## 0. Results

Notation: n = number of inputs, L = ceil(log2 n). Class C[M, F] is defined in Section 1.

**T1 (algorithm) [proved here, Section 4].** For all n >= n_*: there is a deterministic algorithm that, given k in
{1, 2, 3}, the truth table of h: {0,1}^k -> {0,1}, integers M_j, F_j >= 1, and circuits C_1, ..., C_k on n inputs with
C_j in C[M_j, F_j] (Section 1), integer weights of bit length at most W, and

        sqrt(M_j * F_j) <= n / L^5        for every j,

outputs a number p' with |p' - Pr_x[h(C_1(x), ..., C_k(x)) = 1]| <= 9/n, in time 2^(n - L^2) * poly(n, W).
For W = poly(n) this is 2^n / n^(Omega(log n)) = 2^n / n^omega(1). Special cases: XOR of two circuits (k = 2),
OR or AND of three circuits with negations (k = 3).
The threshold n_* is astronomically large: the inequalities of Section 4.5 need L >= 2^35, i.e. n > 2^(2^35 - 1),
and in addition 2^(n'/2) (n' about n - L^2) must exceed the "sufficiently large N" of Coppersmith's algorithm (Q2a),
which the source does not quantify. No attempt was made to optimise these constants.
The plan's hypothesis (sqrt(F) + L)(sqrt(M) + L) <= n / L^c implies this one for c = 5, since
(sqrt(F) + L)(sqrt(M) + L) >= sqrt(MF); no additive L terms are needed on this route.

**T2 (lower bound) [proved here, Section 6, by re-instantiating the argument of Bathie-Williams 2024, Section
3.2; the class-independent ingredients are quoted].** Let M, F: N -> N_{>=1} satisfy

        sqrt(M(m) * F(m)) <= m / ceil(log2 m)^6        for all sufficiently large m

(equivalently M(m) F(m) <= m^2 / ceil(log2 m)^12). Then there is a language in E^NP that, for infinitely many m,
has no circuit in C[M(m), F(m)] on m inputs. More precisely: one of the two languages L_1, L_2 in E^NP defined in
Section 6, which do not depend on M or F, is such a language.
M and F need not be monotone, time-constructible or even computable: L_1, L_2 and the nondeterministic algorithm
of Section 6 use only a syntactic class of circuit descriptions (TL, Section 5) and a syntactic test of the
fan-ins of a guessed description; M and F enter only through the assumption that small circuits exist and through
P4. The extra log factor (6 instead of 5) absorbs the change of input length from N to N + O(log N) inside the
proof. The proof applies T1 at input length about n, so it too works only above an astronomically large length;
the conclusion is an infinitely-often statement and no explicit length is claimed.

What is NOT claimed: no almost-everywhere or average-case version; no exact #SAT; no statement for threshold
(weighted) top or middle gates; no statement beyond M F <= m^2 / polylog(m); no derandomization of ACW16 Theorem 1.9
(Section 2). For MAJ top and threshold-type middle gates with M F below about n^(3/2) / log^3 n, Kane-Williams give
a stronger lower bound (Section 2).

## 1. The class C[M, F]

- An LTF on n inputs is l(x) = [sum_i w_i x_i >= theta]. Given as input, weights and theta are integers in binary
  (no loss: every LTF has an integer form with poly(n)-bit weights, Q3).
- A symmetric gate with m input wires computes f(number of wires carrying 1), f: {0..m} -> {0,1}. Wires may repeat
  (fan-in is counted with multiplicity).
- For integers M, F >= 1, a C[M, F] circuit on n inputs: bottom gates are LTFs of x (any fan-in, any weights);
  middle gates are symmetric gates with at most F wires, each from a bottom gate; one top gate, a symmetric gate
  with at most M wires, each from a middle gate. The algorithm of T1 first deletes middle gates not wired to the
  top and then bottom gates not wired to a remaining middle gate (poly time; the function is unchanged); after
  that there are at most M middle gates and at most S <= M F bottom gates. A gate with no wires computes a
  constant; this is allowed.
- C[1, F] is a symmetric gate over at most F LTFs, up to the top gate (fan-in one: identity, negation, constant):
  depth-two SYM o THR. C[M, 1] is a symmetric gate of at most M literals of LTFs; a negated LTF is an LTF, so this is
  again SYM o THR with at most M bottom gates.

## 2. Gates

### G1 (literature): nothing found that contains T2 or a stronger deterministic three-layer result.
Read at source: Kabanets-Lu, RANDOM 2018 (LIPIcs 116, 46:1-46:19): Theorems 1, 2 are zero-error RANDOMIZED #SAT for
constant-depth PTF circuits with at most n^(1+eps_d) wires; Theorem 3 is quantified derandomization (promise of
few minority inputs); Theorem 4 is a PRG for PTF circuits with at most s = n^(1/(alpha+1)) / (...) gates and seed
r = n^(2/(alpha+1)), useful only when the total gate count is below about n^(1/2). A C[M, F] circuit has up to M F
LTFs of fan-in n, i.e. up to about n^3 wires; none of these results reaches it. (Note: the file
rev427/dl_kl18 is Bajpai-Krishan-Kush-Limaye-Srinivasan 2018, not Kabanets-Lu; Kabanets-Lu was fetched fresh.)
Also read: Alman-Chan-Williams 2016 (ACW16; Theorems 1.1, 1.8, 1.9, Corollary 1.1, Section 3), Alman-Williams 2015
(Section 3), Williams 2014, Kane-Williams 2016 (Theorems 1.2, 1.3), Chen-Williams 2019, Bathie-Williams 2024,
Chen-Tal-Wang ECCC TR26-039 (abstract, introduction and Section 2; unrefereed). Web searches: SYM o SYM o THR;
depth-three threshold circuits with an E^NP lower bound; derandomization of ACW16 Theorem 1.9; recent arXiv
(2612.00720 is about SUM o ETHR and wire bounds, not this class).
Overlaps (partial, none contains T2):
- ACW16 Corollary 1.1 (E^NP not in AC0[d,m] o LTF o LTF[2^(n^eps), 2^(n^eps), n^(2-delta)]; statement read) contains
  C[M, F] only when M <= n^(eps') (a symmetric gate of M inputs is then a DNF of size 2^M) and M F <= n^(2-delta).
  T2 is new for M >= n^(Omega(1)) and for M F up to n^2 / polylog.
- Closest prior work: ACW16 Theorem 1.9 (pdf p. 6): "For all eps > 0 and integers d >= 1, there is a delta > 0 and a
  randomized satisfiability algorithm for MAJ o AC0 o LTF o AC0 o LTF circuits of depth d running in 2^(n - Omega(n^delta))
  time, on circuits with the following properties: - the top MAJ gate, along with every LTF on the middle layer,
  has O(n^(6/5 - eps)) fan-in, and - there are O(2^(n^delta)) many AND/OR gates (anywhere) and LTF gates at the bottom
  layer." T1 is a deterministic CAPP algorithm (not SAT) in a different but overlapping regime: symmetric top and middle gates
  instead of MAJ and LTF, no AC0 layers, at most M F <= n^2 / L^10 bottom LTFs instead of 2^(n^delta), and
  sqrt(M F) <= n / L^5 (so fan-ins up to n / L^5 each when balanced, up to n^2 / L^10 when the other is 1) instead of
  fan-ins O(n^(6/5 - eps)). The classes overlap, for example MAJ o MAJ o LTF with M, F <= n / L^5; neither
  contains the other syntactically. On the overlap T1 gives deterministic CAPP where ACW16 give randomized SAT. T1 does NOT derandomize Theorem 1.9, which ACW16 call
  "extremely interesting" (pdf p. 6).
- Kane-Williams 2016 Theorem 1.3 (pdf p. 3): "There is no MAJ o LTF o LTF circuit of o(n^(3/2) / log^3 n) gates or
  o(n^(5/2) / log^(7/2) n) wires that computes B_n." (B_n is "a new function in P", KW abstract.) A C[M, F] circuit
  whose top gate is MAJ and whose middle gates are thresholds [|z| >= t] or their negations is a MAJ o LTF o LTF
  circuit with at most 1 + M + M F gates. For such circuits KW is stronger than T2 (a function in P, not E^NP)
  whenever 1 + M + M F = o(n^(3/2) / log^3 n). So T2's own region is M F between about n^(3/2) / log^3 n and
  m^2 / polylog(m), for E^NP, plus the circuits with general symmetric top or middle gates, which Theorem 1.3 as
  stated does not cover (writing f(w) = f(0) + sum_{t in J_f} +-[w >= t] over the integers turns a symmetric gate into
  threshold gates only at the cost of an extra layer).
- Chen-Tal-Wang (unrefereed) are depth two. Tamaki (ECCC TR16-100) was not read (ECCC was down on 2026-12-22);
  CTW footnote 3 (pdf p. 4, read) says "[Tam16]'s lower bound also holds for n^(2-eps)-size SYM o SYM circuits".
  C[M, F] contains a SYM o SYM circuit with M_0 top wires and bottom fan-in n only as C[M_0, n], so T2 covers
  SYM o SYM only for M_0 <= m / polylog(m): no overlap with that bound.
Search coverage is not exhaustive; this is "not found", not "does not exist".

### G2 (transfer): passes; no missing property.
Bathie-Williams 2024 (BW24, LIPIcs ITCS 2024) Section 3.3 lists what the proof of their Theorem 3.7 uses (Q4i).
For C[M, F] the uses are re-checked one by one in Sections 5 and 6:
- negation of the output and OR of three copies: not needed as closure properties, because T1 handles any
  h(C_1, C_2, C_3) directly (k = 3);
- variable projections: C[M, F] is closed under fixing inputs to constants (Section 5, P2);
- PARITY below the bound: every parity of a subset of N inputs is in C[1, N], and T1 accepts C[1, N] circuits
  (sqrt(1 * N) <= N / L^5); the lower-bound class itself need not contain parity (Section 5, P3);
- implicit uses, made explicit here: poly-size descriptions in a decidable syntactic class (for guessing and for
  the E^NP search) and poly-time evaluation, from the weight bound Q3 (Section 5, P1); and the hypothesis is
  applied at input length N + O(log N) while the algorithm runs on N inputs, which is why T2 asks for
  ceil(log2 m)^6 where T1 has L^5.
CTW's Lemma 3.8 (XOR_2 version, via a 2-query PCPP) is unrefereed and is NOT used.

## 3. Imported statements (verbatim, with location)

Q1. Probabilistic polynomials for thresholds. Only Q1a is used as a statement; Q1b and Q1c are the sources of the
construction in Lemma 4.2, which is proved here in full. ACW16 Theorem 1.1 is NOT used.
 AW15 = Alman, Williams, "Probabilistic Polynomials and Hamming Nearest Neighbors", FOCS 2015; read: arXiv:1507.05106v1.
 ACW16 = Alman, Chan, Williams, "Polynomial Representations of Threshold Functions and Algorithmic Applications",
 FOCS 2016; read: arXiv:1608.04355v1.
 (a) AW15 Lemma 3.1, pdf p. 5: "For any integers n, r, k with n >= k + r and any integers c1, ..., cr, there is a
     multivariate polynomial p : {0,1}^n -> Z of degree r - 1 with integer coefficients such that p(x) = ci for all
     x in {0,1}^n with Hamming weight |x| = k + i." Its proof (pdf pp. 5-6, read in full) takes "p(x1, ..., xn) =
     sum_{i=0}^{r-1} ai * (sum_{alpha in {0,1}^n, |alpha| = i} prod_{j=1}^n xj^alphaj)", so that p(x) = sum_i C(|x|, i) ai,
     and solves M (a0, ..., a_{r-1})^T = (c1, ..., cr)^T for the matrix M with entries C(k + l, i) (l = 1..r,
     i = 0..r-1); "By Lemma 3.2 (proved below), M always has determinant 1."
 (b) AW15, pdf pp. 6-7 (the recursion): "Sm,theta,delta,eps(x) := (1 - Mm,theta+delta,eps(x)) * Mm,theta-delta,eps(x)" and
     "Mn,theta,eps(x) := An,theta,2a(x) * Sn/10,theta,a/sqrt(n),eps/4(x~) + Mn/10,theta,eps/4(x~) * (1 - Sn/10,theta,a/sqrt(n),eps/4(x~))";
     and pdf p. 9: "every one of the THtheta probabilistic polynomials will give the correct answer as long as
     ||x|/n - |x~|/(n/10)| < a/sqrt(n) at each of the log10(n) layers of recursion (this is a property only of the
     sampling, and independent of theta)."
 (c) ACW16 Section 3, pdf p. 8: "In [AW15], x~ was a sample of n/10 bits of x, chosen independently at random. Here,
     we pick x~ to be a sample of n/10 bits chosen k-wise independently".
Q2. Rectangular matrix multiplication.
 (a) Williams 2014 (STOC 2014; Theory of Computing 14(17), 2018; read: arXiv:1401.2444v1), Lemma 2.3, pdf p. 7:
     "For all sufficiently large N, and alpha <= .172, multiplication of an N x N^alpha matrix with an N^alpha x N
     matrix can be done in N^2 * poly(log N) arithmetic operations, over any field with O(2^poly(log N))
     elements." (Proof in its Appendix A.)
 (b) ACW16 Lemma 2.1, pdf p. 6: "(Coppersmith [Cop82]). For all sufficiently large N, multiplication of an
     N x N^.172 matrix with an N^.172 x N matrix can be done in O(N^2 log^2 N) arithmetic operations over any field."
Q3. Weights. Williams 2014, Section 2, pdf p. 6: "Without loss of generality, we can assume that the weights of all
     threshold gates in C have absolute value at most 2^(bn log2 n) [MTT61, Mur71]. (Every THR function is equivalent
     to one with weights of bit-complexity at most bn log2 n.)" (The text layer does not show whether "log2 n" is
     log_2 n or log^2 n; either reading gives poly(n) bits, which is all that is used.)
Q4. BW24 = Bathie, Williams, "Towards Stronger Depth Lower Bounds", ITCS 2024, LIPIcs 287, 10:1-10:24 (read).
 (a) 10:11, proof of Lemma 3.4: "Let L in NTIME[2^n] be an arbitrary unary language. Our goal is to show that a
     nontrivial Gap-Circuit-Sat algorithm, combined with small circuits for E^NP, would allow us to
     nondeterministically decide L in o(2^n) time, contradicting the Nondeterministic Time Hierarchy theorem [4]."
     and (10:11) "Indeed, we start by assuming that E^NP does have formulas of size n^(3+eps). We will eventually show
     that every unary language L in NTIME[2^n] ... can then be solved in nondeterministic time o(2^n), contradicting
     the Nondeterministic Time Hierarchy Theorem (which holds for unary languages as well)."
 (b) 10:11: "Following prior work [57, 7, 14], we can choose a succinct PCP verifier V for L, with proofs of length
     2^n * n^k, randomness n + k log n, and for each choice of randomness, the verifier's q = O(1) queries can be
     computed by a fixed n^k-size circuit C_n which takes in the n + k log n bits of randomness as input, and outputs
     q strings of length n + k log n corresponding to the indices of the proof bits for each query, along with sign
     bits (whether the outcome of the query should be negated, or not). The verifier accepts on a given random string
     if and only if the OR of the q queries is true, and the n^k-size circuit C_n implementing the verifier can be
     constructed in poly(n^k) time."
 (c) 10:11: "there exists a 2^O(n)-time algorithm with a SAT oracle (a.k.a. an E^NP algorithm) that on input (1^n, i)
     outputs the i-th bit of such a proof pi: this follows by a standard reduction from search-to-decision [57],
     augmented with exhaustive search over all random strings of length n + k log n to verify that the probability
     that V accepts pi is 1."
 (d) 10:11, eq. (1): "C_check(r) = OR_{i=1}^q (F_n(C_n^(i)(r)) XOR S_n^(i)(r))", and 10:12: "If 1^n in L, then there
     is a choice of F_n of n^(3+eps) size such that C_check is true on all inputs r." "If 1^n not in L, then for every
     choice of F_n, C_check is false on at least a 1 - beta fraction of its possible inputs r, where beta in (0, 1)
     is determined by the soundness probability of the PCP protocol."
 (e) 10:12: "To line this up with our Gap-SAT formulation, we work with the negation of C_check" ... "D(y) :=
     not C_check(Dec(y)), where Dec is the decoder for the aforementioned error-correcting code." ... "Claim 3.5. Let
     x in {0,1}^n and let y = Enc(x). Then: If x is a satisfying assignment of C_check, then y is delta_ECC-far from
     any satisfying assignment of D. ... If x is a non-satisfying assignment of C_check, then y satisfies D." Proof:
     "For any string z that has relative distance at most delta_ECC from y, we have Dec(z) = x by the definition of an
     ECC with decoding distance delta_ECC." (From this point BW's C_check denotes the NEGATED check; Section 6 avoids
     the renaming by working with A_e = the un-negated check and D_e := A_e o Dec.)
 (f) 10:13, the E^NP procedure: "First, use a SAT oracle to construct the lexicographically first formula F_n of size
     n^(3+eps) which is a witness for our original PCP verifier for L (if 1^n in L, then F_n exists). Then, build the
     circuit C_check using F_n, evaluate y = Enc(x), and construct the proof pi(x) for (C_check, x) in polynomial
     time (which can be done by the construction of the PCP of Proximity). Finally, output the i-th bit of the proof
     pi(x)."
 (g) 10:14: "Each G_i is an OR of 3 formulas, some of which are parities over a subset of the bits of x, and some of
     which are copies of T_j(x) for some j." and "By averaging, there must be some i* such that G_i*(x) has at most a
     beta + s fraction of SAT assignments."
 (h) 10:14, Theorem 3.7: "Let eps > 0. Suppose for every beta > 0, there is a Gap-Formula-SAT algorithm for
     O(n^(3+eps))-size formulas that runs in 2^n / n^omega(1) time, and distinguishes unsatisfiable formulas from those
     with at least a beta-fraction of satisfying assignments. Then E^NP does not have O(n^(3+eps))-size formulas."
 (i) 10:14-10:15, Section 3.3: "It is easy to see that the proof of Theorem 3.7 can be generalized to other circuit
     classes, beyond just DeMorgan formulas. The properties we used of DeMorgan formulas are that they are: closed
     under negation of their output, closed under variable projections (replacing variables with constants or their
     negations), closed under the OR of three copies, and PARITY has subcubic-size DeMorgan formulas - below the
     size bound of our DeMorgan formulas."
Q5. CW19 = Chen, Williams, "Stronger Connections Between Circuit Analysis and Circuit Lower Bounds, via PCPs of
Proximity", CCC 2019, LIPIcs (read).
 (a) Definition 20, 19:15: "If (x, y) in L, there is a proof pi such that V(x) accepts oracle y o pi with probability
     1. If y is delta(|x|)-far from L(x) := {z : (x, z) in L}, then for all proofs pi, V(x) accepts oracle y o pi with
     probability at most s(|x|). V(x) tosses r(|x|) random coins, and makes at most q(|x|) non-adaptive queries."
 (b) Lemma 24, 19:15: "(3-query PCPP with perfect completeness). For any constant delta > 0 there is a constant
     0 < s < 1, such that there is a PCP of proximity system for Circuit-Eval with proximity delta, soundness s,
     random bits r = O(log n), and query complexity q = 3. Moreover, the system satisfies two additional
     properties: (1) Given the random coins, the verifier simply computes an OR on these 3 queried bits or their
     negations, and accepts iff the OR is true. (2) Given the pair (C, w) in Circuit-Eval, we can construct a proof
     pi in poly(|C| + |w|) time that makes V(C) accept with probability 1."
 (c) Lemma 26, 19:16: "([43]). There is a constant delta > 0 such that there is a constant-rate linear error
     correcting code ECC with minimum relative distance delta, an efficient encoder Enc and an efficient decoder Dec
     recovering error up to c1 * delta, where c1 is a universal constant."
Q6. [assumed: classical theorem, not quoted] Bertrand's postulate: for every integer m >= 1 there is a prime p with
     m <= p <= 2m.
Q7. [assumed: classical theorem, not read at source] Nondeterministic time hierarchy (Seiferas-Fischer-Meyer 1978,
     Zak 1983) in the form: for time-constructible f, g with f(n + 1) = o(g(n)) there is a unary language in
     NTIME[g(n)] \ NTIME[f(n)]. BW24 (Q4a) use it for unary languages and cite Arora-Barak's textbook (their [4]).

## 4. Proof of T1 [proved here unless a line says otherwise]

### 4.1 Symmetric gates and thresholds as F_2 polynomials
Lemma 4.1. For f: {0..m} -> {0,1} let J_f = {t in 1..m : f(t) != f(t-1)}. For every z in {0,1}^m,
f(|z|) = f(0) + sum_{t in J_f} [|z| >= t]  (mod 2).
Proof. The sum counts the t in J_f with t <= |z|, i.e. the changes of f along 0, 1, ..., |z|; their parity is
f(|z|) XOR f(0). QED

Lemma 4.2a (kw-wise independent positions). Let p be a prime, 1 <= kw <= p, and let (alpha_nu)_{nu in I} be distinct
elements of F_p (I finite). For rho = (rho_0, ..., rho_{kw-1}) uniform in F_p^kw put i_nu := sum_l rho_l alpha_nu^l. Then
any kw of the i_nu are independent and each is uniform on F_p.
Proof. Extend any set of at most kw indices to kw distinct points (possible as kw <= p; marginals of a uniform vector
are uniform). For distinct points the map rho -> (i_{nu_1}, ..., i_{nu_kw}) is linear with an invertible Vandermonde
matrix, hence a bijection of F_p^kw, so it maps the uniform distribution to the uniform distribution. QED

Lemma 4.2b (kw-th moment tail). Let kw >= 2 be even and Y_1, ..., Y_m in {0,1} random variables such that any kw of
them are independent and Pr[Y_t = 1] = w for all t. Then Pr[|sum_t Y_t - m w| >= sqrt(8 kw m)] <= 2^(-kw).
Proof. Put Z_t = Y_t - w (|Z_t| <= 1, E Z_t = 0). E[(sum_t Z_t)^kw] = sum over tuples (t_1..t_kw) in [m]^kw of
E[Z_{t_1} ... Z_{t_kw}]. A tuple has at most kw distinct indices, so the factors for distinct indices are independent;
the expectation is 0 if some index occurs exactly once, and has absolute value <= 1 otherwise. Tuples in which every
occurring index occurs at least twice use at most kw/2 distinct indices. If m >= kw/2 they all lie in U^kw for some
(kw/2)-subset U of [m], so there are at most C(m, kw/2) (kw/2)^kw <= (m^(kw/2) / (kw/2)!) (kw/2)^kw <= (e kw m / 2)^(kw/2)
of them (using h! >= (h/e)^h); if m < kw/2 there are at most m^kw <= (e kw m / 2)^(kw/2). As kw is even, Markov's
inequality on (sum_t Z_t)^kw gives Pr[|sum Z_t| >= sqrt(8 kw m)] <= (e kw m / 2)^(kw/2) / (8 kw m)^(kw/2) = (e/16)^(kw/2)
<= 2^(-kw). QED

Lemma 4.2 (threshold polynomials with a small seed). Let p be a prime, kw >= 2 even, and t an integer. There is a
family (P^{p,t}_rho)_{rho in F_p^kw} of multilinear polynomials over F_2 in x = (x_1, ..., x_p) such that
 (i)   deg P^{p,t}_rho <= 190 sqrt(kw p) for every rho;
 (ii)  for every x in {0,1}^p: Pr_{rho uniform in F_p^kw}[P^{p,t}_rho(x) != [|x| >= t]] <= (1 + log_16 p) 2^(-kw);
 (iii) given (p, kw, t, rho), the monomial list of P^{p,t}_rho is computed in time poly(p) * T^2, where
       T := sum_{i <= 190 sqrt(kw p)} C(p, i) <= (p + 1)^(190 sqrt(kw p)).
This is the recursion of AW15 (Q1b) with kw-wise independent sampling as in ACW16 (Q1c), changed in one point: all
levels are prefixes of ONE kw-wise independent sequence of positions, so that each level is compared with the
original weight and no independence between levels is needed.
Construction. Put n_0 := p, n_j := floor(p / 16^j), and J := the least j >= 0 with n_j <= 36100 kw. If J >= 1, then
p > 36100 kw >= kw and n_1 <= p, so Lemma 4.2a applies with I = [n_1] and alpha_nu := nu - 1; identify F_p with the
positions 1..p and let x^(j) := (x_{i_1}, ..., x_{i_{n_j}}) for 1 <= j <= J, x^(0) := x, and v_j := |x^(j)| / n_j.
For 1 <= j <= J let delta_j := ceil(sqrt(32 kw n_j)) / n_j (rational). For rational theta define polynomials P_j(theta)
by downward recursion:
 - P_J(theta)(x) := A(x^(J)), where A is the polynomial of Q1a for the window of all weights 0..n_J (Q1a with
   n = n_J, Q1a's k = -1, r = n_J + 1, c_i = [i - 1 >= theta n_J]) with coefficients reduced mod 2;
 - for j < J: N_{j+1}(theta) := (1 - P_{j+1}(theta + delta_{j+1})) * P_{j+1}(theta - delta_{j+1}), and
   P_j(theta) := A_{j,theta}(x^(j)) * N_{j+1}(theta) + P_{j+1}(theta) * (1 - N_{j+1}(theta)),
   where A_{j,theta} is the polynomial of Q1a, coefficients reduced mod 2, for the consecutive integer weights u in
   [0, n_j] with theta - 2 delta_{j+1} < u / n_j < theta + 2 delta_{j+1} and values c = [u >= theta n_j] (A := 0 if
   there are none);
 all products taken over F_2 and multilinearised in x. Put P^{p,t}_rho := P_0(t / p) (rho enters through the i_nu).
 Reducing mod 2 is valid: an integer polynomial with values c_i in {0,1} on the window has, mod 2, the same values.
(ii) Fix x and put w := |x| / p = v_0. If J = 0 the polynomial is exact. Otherwise, for 1 <= j <= J, |x^(j)| =
sum_{nu <= n_j} x_{i_nu}, and the summands are kw-wise independent with mean w (Lemma 4.2a). By Lemma 4.2b and a union
bound, with probability >= 1 - J 2^(-kw) all events H_j: | |x^(j)| - n_j w | < sqrt(8 kw n_j) (1 <= j <= J) hold.
On them |v_j - w| < sqrt(8kw / n_j) for j >= 1 and v_0 = w, so for 0 <= j < J, as n_j >= n_{j+1},
|v_{j+1} - v_j| < 2 sqrt(8kw / n_{j+1}) <= delta_{j+1}. Claim: then P_j(theta)(x) = [v_j >= theta] for every j and every
rational theta. Downward induction; j = J is exact. Step j < J: by induction N_{j+1}(theta) =
[theta - delta_{j+1} <= v_{j+1} < theta + delta_{j+1}]. If N = 1, then |v_j - theta| < 2 delta_{j+1}, so the weight
|x^(j)| lies in the window of A_{j,theta}, and P_j(theta) = A_{j,theta}(x^(j)) = [v_j >= theta]. If N = 0 and
v_{j+1} >= theta + delta_{j+1}, then v_j > theta and P_j(theta) = P_{j+1}(theta) = 1 = [v_j >= theta]; if N = 0 and
v_{j+1} < theta - delta_{j+1}, then v_j < theta and both are 0. (This is the case analysis behind the AW15 sentence
in Q1b.) With j = 0, theta = t/p: P^{p,t}_rho(x) = [|x| >= t]. Finally J <= 1 + log_16 p (as n_{J-1} >= 1 when J >= 1).
(i) Let D_j be the maximum over theta of deg P_j(theta). Claim D_j <= 190 sqrt(kw n_j). For j = J: D_J <= n_J <=
190 sqrt(kw n_J) as n_J <= 36100 kw. For j < J: n_j > 36100 kw, and n_{j+1} >= 4511 (for j + 1 < J by minimality of J,
for j + 1 = J since n_J >= floor((36100kw + 1)/16)), so 16 n_{j+1} <= n_j <= 16 n_{j+1} + 15 <= 17 n_{j+1}. The
window of A_{j,theta} is an open interval of length 4 delta_{j+1} n_j, so A_{j,theta} has degree at most
4 delta_{j+1} n_j <= 4 sqrt(32kw) n_j / sqrt(n_{j+1}) + 4 n_j / n_{j+1} <= 4 sqrt(544 kw n_j) + 68 <= 94.3 sqrt(kw n_j)
(using n_j / sqrt(n_{j+1}) <= sqrt(17 n_j) and 68 <= sqrt(kw n_j)). Hence D_j <= 2 D_{j+1} + max(94.3 sqrt(kw n_j),
D_{j+1}) <= (2 * 190 / 4 + 94.3) sqrt(kw n_j) <= 190 sqrt(kw n_j), using sqrt(n_{j+1}) <= sqrt(n_j) / 4.
(iii) The positions i_nu: poly(p). The thresholds needed at level j form a set of at most 3^j rationals of poly(p)
bits (theta and theta +- delta_{j+1} at each level), and 3^J <= 3 p^(log_16 3) <= 3p. Each A: solve the r x r system
mod 2 (M mod 2 is invertible over F_2 because det M = 1), then expand sum_{i : a_i odd} e_i(x^(j)) into at most
sum_{i < r} C(n_j, i) <= T monomials of x. Every polynomial handled is multilinear of degree <= 190 sqrt(kw p) in p
variables, so has at most T monomials, and one product costs poly(p) T^2. In all poly(p) T^2. QED

Parameters for T1. Fix eps0 := n^(-3) and kw := the least even integer >= log2(n^3 L); for L >= 8, kw <= 3L + log2 L + 2 <=
4L. For m >= 1 let p(m) be the least prime >= m (p(m) <= 2m by Q6; found by trial division), Omega_m := F_{p(m)}^kw,
and for rho in Omega_m and 0 <= t <= m let P^{m,t}_rho := P^{p(m),t}_rho of Lemma 4.2. For m <= n^2 (all m used
below), with D_m := 190 sqrt(kw p(m)):
 - D_m <= 190 sqrt(8 m L) <= 538 sqrt(m L);
 - for every u in {0,1}^m: Pr_{rho in Omega_m}[P^{m,t}_rho(u, 0^(p(m) - m)) != [|u| >= t]] <= L 2^(-kw) <= eps0
   (1 + log_16 p(m) <= 1 + (2L + 1)/4 <= L), using that padding with zeros keeps the weight;
 - log2 |Omega_m| = kw log2 p(m) <= 4L (2L + 1) <= 12 L^2.

### 4.2 The polynomial for h(C_1, ..., C_k)
Let y = (y_1, ..., y_S) be the values of all bottom gates of all k circuits (S <= sum_j M_j F_j). For circuit j and
its middle gate g with m_g <= F_j wires, symmetric function f_g and wire vector z_g(y) in {0,1}^(m_g), and seed
rho_j in Omega_{F_j}, define over F_2
  Mid_{g,rho_j}(y) = f_g(0) + sum_{t in J_{f_g}} P^{F_j,t}_{rho_j}(z_g(y), 0^(p(F_j) - m_g)).
For the top gate of C_j with m_j <= M_j wires, function f_j, wire vector u_j in {0,1}^(m_j) of middle values, and
seed rho'_j in Omega_{M_j}:
  Top_{j,rho'_j}(u_j) = f_j(0) + sum_{t in J_{f_j}} P^{M_j,t}_{rho'_j}(u_j, 0^(p(M_j) - m_j)).
With seed rho = (rho_1, rho'_1, ..., rho_k, rho'_k) in Omega = prod_j (Omega_{F_j} x Omega_{M_j}) let
  Q_rho(y) = htilde(Top_{1,rho'_1}(Mid_{.,rho_1}(y)), ..., Top_{k,rho'_k}(Mid_{.,rho_k}(y))),
where htilde is the multilinear F_2 polynomial equal to h on {0,1}^k (degree <= k). Substituting constants and
multilinearising over Boolean y never raises degree, so
  deg Q_rho <= d := sum_j D_{M_j} D_{F_j}.

Lemma 4.3 (error). For every x, with y(x) the true bottom values and H(x) = h(C_1(x), ..., C_k(x)):
Pr_{rho in Omega}[Q_rho(y(x)) != H(x)] <= eta := eps0 * sum_j (M_j F_j + M_j).
Proof. Fix x. Let u be the true middle values. For each j consider the events "P^{F_j,t}_{rho_j}(z_g(y(x)), 0...)
!= [|z_g(y(x))| >= t]" for all (g, t), t in J_{f_g}, evaluated at the TRUE z_g(y(x)), and "P^{M_j,t}_{rho'_j}(u_j, 0...)
!= [|u_j| >= t]" for t in J_{f_j}, evaluated at the TRUE u_j. Each concerns one fixed point and has probability <= eps0
(Section 4.1); there are at most sum_g |J_{f_g}| + |J_{f_j}| <= M_j F_j + M_j of them for circuit j. Off their union:
by Lemma 4.1 every Mid_{g,rho_j}(y(x)) = u_g; then Top_{j,rho'_j} is evaluated at the true u_j, so by Lemma 4.1 it
equals C_j(x); hence Q_rho(y(x)) = h(C(x)) = H(x). Union bound. QED
(The same seed is used for all thresholds and gates of one layer of one circuit; only fixed points enter the union
bound, so no independence between these uses is needed.)
Consequence: |E_rho Pr_x[Q_rho(y(x)) = 1] - Pr_x[H(x) = 1]| <= eta.

### 4.3 Summing seeds inside one polynomial (modulus amplification)
Lemma 4.4. For K >= 1 let T_K(X) = sum_{j=0}^{K-1} C(K-1+j, j) X^j and A_K(X) = 1 - (1-X)^K T_K(X) in Z[X]
(degree <= 2K - 1). For every integer a: A_K(a) = 0 mod 2^K if a is even and A_K(a) = 1 mod 2^K if a is odd.
Proof. In Z[[X]], (1-X)^(-K) = sum_{j>=0} C(K-1+j, j) X^j = T_K + X^K U with U in Z[[X]]. Multiplying by (1-X)^K:
1 = (1-X)^K T_K + X^K (1-X)^K U, so A_K = X^K W with W = (1-X)^K U in Z[[X]]; as A_K is a polynomial of degree
<= 2K - 1, W is an integer polynomial. a even: A_K(a) = a^K W(a) = 0 mod 2^K. a odd: (1-a)^K = 0 mod 2^K, so
A_K(a) = 1 mod 2^K. QED
(Same role as Beigel-Tarui's polynomial, CTW Lemma 3.12; proved here so no unrefereed statement is used.)

### 4.4 Bucketing a threshold comparison
Lemma 4.5. Let alpha_1..alpha_N, beta_1..beta_N be integers and B <= 2N. Sort the 2N pairs (alpha_a, 1), (beta_b, 0)
lexicographically (equal pairs in any order) and cut the sorted list into B consecutive blocks of at most
ceil(2N/B) pairs; let pi(a), sigma(b) be the block indices of (alpha_a, 1), (beta_b, 0). Then
 (i) if pi(a) != sigma(b), then [alpha_a >= beta_b] = [sigma(b) < pi(a)];
 (ii) the fraction of pairs (a, b) in [N]^2 with pi(a) = sigma(b) is at most 2/B + 1/N.
Proof. (i) If sigma(b) < pi(a), (beta_b, 0) precedes (alpha_a, 1), so (beta_b, 0) <=lex (alpha_a, 1), hence
beta_b <= alpha_a. If sigma(b) > pi(a), (alpha_a, 1) <=lex (beta_b, 0); the pairs differ in the second coordinate,
so the order is strict, which forces alpha_a < beta_b (alpha_a = beta_b would need 1 < 0). (ii) With A_e, B_e the
numbers of a's and b's in block e, A_e + B_e <= ceil(2N/B), so sum_e A_e B_e <= N ceil(2N/B); divide by N^2. QED
Remark. A rectangle decomposition of [sigma < pi] needs about B terms: [sigma < pi] = sum_{e=1}^B [pi = e][sigma < e],
and no shorter one exists, since the B x B matrix [sigma < pi] has rank B - 1 while a sum of r rectangles has rank
<= r. The B^(degree) factor below pays for this.

Answer to the plan's question "which published theorem gives exact column counts for polynomials with at most
2^(delta n) monomials in threshold gates": none was found that can be imported as stated.
- Williams 2014, after Theorem 1.1 (arXiv v1 pdf p. 2): "More generally, such a circuit of size s can be evaluated
  on all inputs in 2^n * poly(log s, n) + 2^(O(log s)^c) time, for some c >= 1 depending on the depth of the circuit
  and the modulus m of its MODm gates." Useless for size 2^(n / polylog n).
- Williams 2014 Theorem 3.1 / 1.5 evaluates THR o THR (a weighted sum of single thresholds), not sums of products.
- ACW16 Lemma 7.1 (weight reduction for products of thresholds) has the right shape but is not used here.
So the batch step is proved here (4.4-4.5) from Coppersmith's rectangular multiplication (Q2) and Matousek-style
bucketing (the idea of Williams 2014's proof of Theorem 3.1). What it gives is not exact counts: the counts are
exact on all clean points, and the dirty points (fraction <= S(2/B + 1/N)) contribute an additive error. It applies
when (number of monomials) * B^(degree) * (number of summed polynomials) <= N^0.172 = 2^(0.086 n').

### 4.5 The algorithm
Parameters: kappa in {L^2, L^2 + 1} with n' := n - kappa even; N := 2^(n'/2); x = (v, w), v in {0,1}^kappa,
w = (a, b) in {0,1}^(n'/2) x {0,1}^(n'/2); Lambda := Omega x {0,1}^kappa; K := floor(log2 |Lambda|) + 1 (so 2^K >
|Lambda|); B := S * n.
1. For each bottom LTF l_i and each v: l_i(v, a, b) = [alpha_{i,v}(a) >= beta_{i,v}(b)] with alpha_{i,v}(a) =
   (weights on a) . a and beta_{i,v}(b) = theta_i - (weights on v) . v - (weights on b) . b. Apply Lemma 4.5 to get
   pi_{i,v}, sigma_{i,v}; set ytilde_{i,v}(a, b) := [sigma_{i,v}(b) < pi_{i,v}(a)].
2. For each rho: build the P^{m,t} of Section 4.1 (Lemma 4.2(iii)) and Q_rho (Section 4.2) as a monomial list over
   F_2; read its coefficients as 0/1 integers (Qhat_rho, an integer polynomial with Qhat_rho(y) = Q_rho(y) mod 2 on
   Boolean y); compute Phi_rho := multilinearisation of A_K(Qhat_rho) with coefficients reduced into [0, 2^K). On
   Boolean y, Phi_rho(y) = [Q_rho(y) = 1] mod 2^K by Lemma 4.4. deg Phi_rho <= D := (2K - 1) d.
3. Matrices: for each lambda = (rho, v), each monomial T of Phi_rho (coefficient c != 0) and each e in [B]^T:
   U[a, (lambda, T, e)] = c * prod_{i in T} [pi_{i,v}(a) = e_i],   V[(lambda, T, e), b] = prod_{i in T} [sigma_{i,v}(b) < e_i].
   Summing over e gives c * prod_{i in T} ytilde_{i,v}(a, b), so (U V)[a, b] = sum_{(rho, v)} Phi_rho(ytilde_{.,v}(a, b)).
   Inner dimension r <= |Lambda| * sum_{t <= D} C(S, t) B^t <= |Lambda| (S B + 1)^D.
4. Compute U V over F_p*, p* a prime with r 2^K < p* <= 2 r 2^K + 2 (exists by Q6; found by trial division), so
   the integer entries (in [0, r 2^K)) are recovered exactly; use Q2a with zero padding to inner dimension
   floor(N^0.172) (needs r <= N^0.172, checked below; p* <= 2^(n') = N^2, so the field size is allowed).
5. Vtilde(w) := (U V)[a, b] mod 2^K. Output p' := sum_w Vtilde(w) / (|Omega| 2^n).

Correctness. Since every ytilde is Boolean, Vtilde(w) = #{(rho, v) : Q_rho(ytilde_{.,v}(w)) = 1} exactly (the count is
< 2^K). Let V(w) be the same count with the true values y(v, w). Then sum_w V(w) / (|Omega| 2^n) =
E_rho Pr_x[Q_rho(y(x)) = 1], within eta of the target (Lemma 4.3). Call (v, w) dirty if pi_{i,v}(a) = sigma_{i,v}(b)
for some i. For clean (v, w), ytilde_{.,v}(w) = y(v, w) (Lemma 4.5(i)), so |Vtilde(w) - V(w)| <= |Omega| * #{v : (v, w)
dirty}, and |p' - target| <= eta + Pr_{(v,w)}[dirty] <= eta + S (2/B + 1/N) (Lemma 4.5(ii), union over i, for each v).
With eps0 = n^(-3), sum_j (M_j F_j + M_j) <= 6 n^2 / L^10 and B = S n: eta <= 6/n and S(2/B + 1/N) <= 2/n + 3n^2/N <= 3/n.
Total error <= 9/n.

Degrees and sizes (n >= n_*; all logs base 2; M_j, F_j <= n^2 / L^10 since both are >= 1):
- D_{M_j} D_{F_j} <= 538^2 L sqrt(M_j F_j) <= 538^2 n / L^4, so d <= 3 * 538^2 n / L^4 <= 2^20 n / L^4.
- log2 |Omega| <= 6 * 12 L^2 = 72 L^2, so K <= log2 |Lambda| + 1 <= 72 L^2 + L^2 + 2 <= 74 L^2.
- D <= 2 K d <= 148 * 2^20 n / L^2 <= 2^28 n / L^2.
- S <= 3n^2 and B <= 3n^3, so log2(S B + 1) <= 5L + 4 <= 6L, and
  log2 r <= 74 L^2 + D * 6L <= 74 L^2 + 2^31 n / L.
  For L >= 2^35 this is at most n/16 + 74 L^2 < 0.086 (n - L^2 - 1) <= 0.086 n' = log2 N^0.172. So step 4 applies.
Time.
- Step 4: N^2 poly(log N) field operations on O(n)-bit numbers: 2^(n') poly(n). Step 5: 2^(n') poly(n).
- Step 1: 2^kappa S lists of 2N numbers of poly(n, W) bits: 2^(n'/2 + kappa) poly(n, W).
- Step 3: N r poly(n) <= N^1.172 poly(n).
- Step 2: the P^{m,t}_rho have at most T_m <= (2m + 1)^(D_m) monomials, log2 T_m <= 538 sqrt(mL) (2L + 2) =
  O(n / L^3.5); Lemma 4.2(iii) builds each in poly(n) T_m^2 time, and |Omega| * poly(n) of them are needed. Every
  polynomial in the composition and amplification has at most max((S + 1)^D, T_m) monomials, and log2 of this is
  at most 0.086 n' + O(n / L^3.5) (bound on log2 r above); per rho there are at most poly(n) * max_m (T_m D_m) * 2K
  products, each costing poly(n) times the square of that count. In all
  2^(72 L^2 + O(n / L^3.5) + 0.172 n') poly(n) <= N^0.4 for n >= n_*.
Total: 2^(n - kappa) poly(n, W) <= 2^(n - L^2) poly(n, W). QED (T1)

Note on the constant: c = 5 is what this accounting gives; any exponent > 4 works with n_* adjusted, because the
losses on top of sqrt(M F) are L (sqrt(kw) ~ sqrt(L) in each of the two symmetric layers) x L^2 (amplifier degree K,
from the seed length kw log p and kappa) x L (log of the monomial and bucket counts).

## 5. Properties of C[M, F] used by the transfer [proved here]
P1 (syntactic class TL, descriptions, evaluation). A three-layer description on m inputs lists bottom LTFs
(integer weights and threshold in binary), middle gates (each a list of wire indices into the bottom list, with
repetition, and the truth table of its symmetric function) and the top gate (wire indices into the middle list and
truth table), in a fixed self-delimiting binary encoding. Its fan-ins are M' := the number of top wires and
F' := the largest number of wires of a middle gate. Let beta(m) := m^5 and let TL(m) be the set of strings of length
exactly beta(m) that consist of such a well-formed encoding (wire indices in range, truth tables of length fan-in
plus one) that is also normalised: M' >= 1, every middle gate has at least one wire and is wired to the top, and
every bottom gate is wired to some middle gate (so F' >= 1, there are at most M' middle gates and at most M' F'
bottom gates); and M' F' <= m^2; followed by padding 10...0. Then:
 (a) membership in TL(m) and the fan-ins of a member are decidable in poly(m) time; every e in TL(m) defines a
     function E_e: {0,1}^m -> {0,1}; and there is a Boolean circuit U_m(e, x) of size poly(m), built in poly(m)
     time, that outputs E_e(x) for e in TL(m) (iterated addition and comparison of at most m + 1 integers of at most
     beta(m) bits, and symmetric functions of at most beta(m) wires given by truth tables, have poly-size circuits).
 (b) There is m_1 (depending on the constant b of Q3) such that for m >= m_1, every C[M, F] circuit on m inputs with
     M F <= m^2 computes the same function as E_e for some e in TL(m) with fan-ins 1 <= M' <= M, 1 <= F' <= F: delete
     unwired gates as in Section 1; if the top has no wires, give it one wire to a middle gate with one wire from
     the constant LTF [0 >= 1] and keep its constant value; give every middle gate without wires one wire from that
     LTF with the same constant value (both keep M' <= M, F' <= F as M, F >= 1); keep the rest of the wiring and
     replace each LTF by an equivalent one with weights as in Q3. Length: at most m^2 bottom gates with m + 1
     numbers of O(m log^2 m) bits each, plus O(m^2 log m) bits of wires and truth tables: O(m^4 log^2 m) <= m^5.
P2 (projections). Fixing some inputs of a C[M, F] circuit to constants gives a C[M, F] circuit on the remaining
inputs: each LTF becomes an LTF with shifted threshold; middle and top gates and fan-ins are unchanged. The same
holds for descriptions in TL, with thresholds growing by O(log m) bits.
P3 (parity). For P subset of [N], x -> XOR_{i in P} x_i is in C[1, N]: bottom gates [x_i >= 1] (i in P), one middle
gate = parity of its |P| wires (for P empty: one wire from the constant LTF [0 >= 1], f = 0), top = identity.
Also parity of N bits is in C[M, F] whenever M F >= N (blocks of size <= F, top = parity of the block parities);
T2 does not need this, because T1 accepts mixed classes.
P4 (length change). If sqrt(M(m) F(m)) <= m / ceil(log2 m)^6 and N <= m <= 2N with ceil(log2 N) >= 2, then
sqrt(M(m) F(m)) <= 2N / ceil(log2 N)^6 <= N / ceil(log2 N)^5.

## 6. Proof of T2 [proved here, re-instantiating BW24 Section 3.2 for C[M, F]]
Write k0 for the exponent of the succinct PCP (Q4b; "k" there), N_x(n) := n + ceil(k0 log2 n) for its randomness
length, and L_x := ceil(log2 N_x). The map n -> N_x(n) is strictly increasing, so n is determined by N_x(n) and is
found from it in poly(n) time. Below we define two languages L_1, L_2 in E^NP; neither depends on M or F. We show:
if both have circuits in C[M(m), F(m)] on m inputs for all sufficiently large m, then a language that is not in
NTIME[2^n / n^10] is in NTIME[2^n / n^10]. Hence one of L_1, L_2 has, for infinitely many m, no such circuit, which is T2.

Step 1 (hard language, PCP). Let L be a unary language in NTIME[2^n] but not in NTIME[2^n / n^10] (Q7 with
g(n) = 2^n, f(n) = 2^n / n^10: f(n + 1) = 2 * 2^n / (n + 1)^10 = o(2^n); BW24 use the same theorem for unary
languages, Q4a). Take the succinct PCP verifier V of Q4b: proofs of length 2^n n^k0, randomness
x in {0,1}^(N_x), q = O(1) queries computed by a poly-size circuit, acceptance = OR of the q (signed) queried bits;
soundness: if 1^n not in L, every proof is accepted on at most a beta fraction of x, for a constant beta < 1 (Q4d).

Step 2 (first E^NP language). L_1: on an input i of length l, if l = N_x(n) for some n, read i as a binary number and
output bit i of the lexicographically first proof that V accepts on 1^n with probability 1; output 0 if there is no
such proof or if i >= 2^n n^k0 (the proof length; V never queries such i). If l is not of this form, output 0. L_1 is in E^NP (Q4c). By the assumption, for large n there is a circuit E_n in C[M(N_x), F(N_x)] on N_x
inputs computing L_1 at length N_x; if 1^n in L its truth table is a proof accepted with probability 1. Since
M(N_x) F(N_x) <= N_x^2 for large n, by P1(b) E_n computes the same function as E_e for some e in TL(N_x).

Step 3 (check circuit). For e in TL(N_x) let A_e(x) := OR_{i=1}^q (E_e(C_n^(i)(x)) XOR S_n^(i)(x)) (Q4d, there called
C_check). By P1(a), A_e is a Boolean circuit of size poly(n), built in poly(n) time, and A(e, x) := A_e(x) is a
poly(n)-size circuit in both arguments. A_e = 1 on all x iff the truth table of E_e is a proof accepted by V with
probability 1. Properties (Q4d): if 1^n in L and e is as in Step 2, then A_e = 1 on all x; if 1^n not in L, then
Pr_x[A_e(x) = 1] <= beta for every e (indeed for every function in place of E_e).

Step 4 (code). Take Enc, Dec from Q5c (Enc linear: each code bit is a parity of a subset of the bits of x; Dec
corrects a delta_ECC := c1 delta fraction of errors). Define D_e(z) := A_e(Dec(z)), the circuit A(e, Dec(z)) with e
hardwired, so all D_e (e in TL(N_x)) have the same size.
Claim (BW24 Claim 3.5, Q4e, with the output of C_check renamed to A_e): if A_e(x) = 1 then D_e(Enc(x)) = 1; if
A_e(x) = 0 then Enc(x) is delta_ECC-far from every z with D_e(z) = 1. Proof: any z within relative distance
delta_ECC of Enc(x) has Dec(z) = x, so D_e(z) = A_e(x); and D_e(Enc(x)) = A_e(Dec(Enc(x))) = A_e(x).

Step 5 (PCPP). Take the 3-query PCPP of Q5b for Circuit-Eval with proximity delta_PCP < delta_ECC and soundness s.
For the circuit D_e it has mu = 2^O(log n) = poly(n) random strings, giving constraints H_1, ..., H_mu, each an OR of
3 literals over bits of (z, pi); the proof length lambda(n) = poly(n) is the same for all e. Completeness with the
poly-time prover (Q5b(2)): if D_e(z) = 1 the prover's pi satisfies all H_i. Soundness (Q5a, Q5b): if z is
delta_PCP-far from D_e^(-1)(1), every pi satisfies at most an s fraction of the H_i.

Step 6 (second E^NP language). Let c_2 be a constant with lambda(n) <= 2^(c_2 ceil(log2 n)) for all n >= 2, and
l_2(n) := N_x(n) + c_2 ceil(log2 n) (strictly increasing). L_2: on an input of length l = l_2(n), read it as (x, i)
with x in {0,1}^(N_x), i a c_2 ceil(log2 n)-bit index; compute E*_n := the lexicographically first e in TL(N_x) with
A_e(x') = 1 for all x' in {0,1}^(N_x); build D := D_{E*_n}; run the PCPP prover on (D, Enc(x)); output bit i of its
output pi(x) (0 if i >= lambda(n) or if there is no such e). On lengths not of the form l_2(n), output 0.
L_2 is in E^NP: E*_n is found bit by bit with beta(N_x) = poly(n) oracle queries "is there e in TL(N_x) extending
this prefix with A(e, x') = 1 for all x'", each a SAT instance of size 2^O(n) (the TL-membership circuit of P1(a)
and the 2^(N_x) circuits A(., x') with x' fixed, listed explicitly); the rest takes poly(n) time (this is Q4f with
formulas replaced by TL descriptions). If 1^n in L, the e of Step 2 qualifies, so E*_n exists.
By the assumption, for large n there is a circuit Tc in C[M(l_2), F(l_2)] on l_2 inputs computing L_2 at length l_2.
As M(l_2) F(l_2) <= l_2^2, by P1(b) it computes the same function as E_tau for some tau in TL(l_2) whose fan-ins
satisfy M_tau <= M(l_2), F_tau <= F(l_2); as N_x <= l_2 <= 2 N_x, P4 gives sqrt(M_tau F_tau) <= N_x / L_x^5.

Step 7 (the nondeterministic algorithm on input 1^n; it uses neither M nor F).
 (a) Guess e in {0,1}^(beta(N_x)) and tau in {0,1}^(beta(l_2)): poly(n) bits. Reject unless e in TL(N_x), tau in
     TL(l_2), and the fan-ins of tau pass the syntactic test M_tau F_tau L_x^10 <= N_x^2 (poly(n) time, P1(a)).
     As tau is normalised (P1), M_tau, F_tau >= 1, every gate of tau is wired, and tau is a C[M_tau, F_tau]
     circuit; so the test bounds exactly the parameters that T1's hypothesis names.
 (b) Build A_e, D_e and H_1, ..., H_mu in poly(n) time.
 (c) For each i: H_i is an OR of 3 literals; replace each queried bit of z = Enc(x) by its parity circuit (in
     C[1, N_x], P3) and each queried proof bit pi_j by tau_j(x) := E_tau(x, j), i.e. tau with its last
     c_2 ceil(log2 n) inputs fixed to j (in C[M_tau, F_tau] on N_x inputs, P2). This gives
     G_i(x) = h_i(D_{i,1}(x), D_{i,2}(x), D_{i,3}(x)) with h_i an OR of literals (this matches Q4g).
 (d) Run T1 with k = 3 on each G_i, obtaining estimates e_i; accept iff e_i >= 1 - gamma/2 for all i, where
     gamma := (1 - beta)(1 - s) > 0.
 T1 applies to every guess that passed (a) (N_x inputs, N_x >= n_* for large n): sqrt(1 * N_x) <= N_x / L_x^5 for the
 parity circuits; sqrt(M_tau F_tau) <= N_x / L_x^5 by the test; weights have at most beta(l_2) + O(log n) = poly(n)
 bits.
 Completeness: if 1^n in L, the branch e = E*_n, tau = the description of Tc from Step 6 passes (a) (Step 6), has
 A_e = 1 everywhere, so D_e(Enc(x)) = 1 for every x (Step 4), the prover's pi(x) satisfies all H_i, and
 tau_j(x) = pi(x)_j; hence every G_i is 1 on all x and every e_i >= 1 - 9/N_x >= 1 - gamma/2.
 Soundness: if 1^n not in L, for every guess that passes (a): on at least a (1 - beta) fraction of x, A_e(x) = 0, so
 Enc(x) is delta_ECC-far, hence delta_PCP-far, from D_e^(-1)(1), so whatever E_tau(x, .) is, at most an s fraction of i
 have G_i(x) = 1. So E_{x,i}[G_i(x)] <= beta + (1 - beta) s = 1 - gamma, some i* has Pr_x[G_i*(x) = 1] <= 1 - gamma,
 and e_i* <= 1 - gamma + 9/N_x < 1 - gamma/2: reject. (BW24 write beta + s and then take beta small, Q4g; the sharper
 bound avoids amplifying the PCP.)
 Time: poly(n) + mu * 2^(N_x - L_x^2) poly(n) <= 2^n * n^c3 / 2^(L_x^2) for a constant c3 (as 2^(N_x) <= 2 n^k0 2^n),
 which is at most 2^n / n^10 once L_x^2 >= (c3 + 10) log2 n; the finitely many smaller n are answered from a table.
So L is in NTIME[2^n / n^10], a contradiction. QED (T2)
Where M and F are used: only in the assumption (Steps 2 and 6) and in P1(b), P4, to show that the honest guesses
exist and pass the test of Step 7(a). L_1, L_2 and the algorithm of Step 7 are defined without them.

What this proof takes from BW24 without re-deriving: the existence and properties of the succinct PCP (Q4b, Q4d),
the E^NP search-to-decision for L_1 (Q4c), the hierarchy theorem (Q4a). What it takes from CW19: Lemma 24 and
Lemma 26 (statements read; their proofs, in CW19 Appendix A and [43], not read).

## 7. Sanity checks
(a) M = 1 (and F = 1). C[1, F] is SYM o THR with at most F bottom gates; C[M, 1] is SYM o THR with at most M bottom
gates. T1/T2 give, for both: CAPP for h of three such circuits with F <= n^2 / L^10, and E^NP not in SYM o THR with
m^2 / ceil(log2 m)^12 gates (infinitely often). Compared only with statements read:
- ACW16 Corollary 1.1 (statement read, proof not checked) gives n^(2-delta) for every fixed delta > 0 (Section 2).
- Chen-Tal-Wang TR26-039 (unrefereed; abstract, introduction, Section 2 read): their Theorem 1.1 gives n^(2.5-eps)
  for THR o THR and SYM o THR; they describe the earlier bounds of [Tam16] and [ACW16] as "lower bounds against
  THR o THR circuits with n^(2-eps) size" (pdf p. 3) and their algorithms as handling "sub-quadratic-size SYM o THR
  circuits" (Section 2.1), and Section 2.1 sketches the method used here (an F_2 probabilistic polynomial of degree
  about sqrt(size) with polylog(m) random bits for the SYM gate, modulus amplification, batch evaluation).
- Tamaki TR16-100: NOT read. A search-engine summary of its abstract gave the form n^2 / log^b n; that is
  unverified and is not used.
So the M = 1 case does not exceed CTW's (unrefereed) bound and is reached by the method CTW describe for [ACW16,
Tam16]. It is stronger than the n^(2-eps) statements read, by a factor smaller than n^eps for every eps > 0; the
transfer used here needs only a 2^n / n^omega(1) algorithm (Q4h), which the 2^(n - L^2) running time of T1
provides. Whether it matches Tamaki's bound is not checked; this sanity check is "consistent with what was read",
not "agrees with Tamaki".
(b) Parity: in C[1, n], and in C[M, F] whenever M F >= n (P3). The transfer only needs the C[1, N] form.
(c) Known upper bounds: no theorem known to us places E^NP in a class of the form C[M, F] with M F <= m^2 / polylog;
there are 2^poly(m) such circuits on m inputs. A nearby marker: Andreev's function (in P) has MAJ o MAJ o MAJ
circuits of O(n) gates (Kane-Williams Theorem 1.2: "The function A_n has (uniform) depth-3 MAJ o MAJ o MAJ (i.e. TC0_3)
circuits of O(n) gates"), i.e. it lies in C[O(n), O(n)] (M F = O(n^2)) when its wires have bounded multiplicity
(not checked). This does not contradict T2 (different function, and M F above the range), but it shows that the
range of T2 stops within a polylog factor of where an explicit function in P already has such circuits.

## 8. Not checked at source / open gaps
- [assumed] Bertrand's postulate (Q6) and the nondeterministic time hierarchy in the unary form Q7: classical
  theorems, not quoted from a source (BW24's citation of Q7 is quoted in Q4a).
- Lemma 4.2 is proved here; it uses only Q1a (AW15 Lemma 3.1, statement and proof read, including the determinant
  Lemma 3.2). ACW16 Theorem 1.1 and its F_2 form are no longer used. The toy scripts listed below check the case
  analysis, the tuple count and the F_2 window interpolation numerically; they are checks, not proofs.
- Coppersmith's algorithm: Williams 2014 Lemma 2.3 statement read; Appendix A not checked. Its "sufficiently large N"
  is not quantified, so n_* in T1 is not explicit (Section 0).
- Q3 (weights) is Williams 2014's statement of [MTT61, Mur71]; the originals were not read.
- BW24: the succinct PCP of [57, 7, 14] and the search-to-decision step are imported as BW state them; BW call their
  exposition "not entirely self-contained". The full version (ECCC TR23-184) was not read (ECCC unavailable).
- CW19 Lemma 24 and Lemma 26: statements read, proofs not.
- Williams 2014 was read in its arXiv v1 form; lemma numbers in the STOC / Theory of Computing versions may differ.
  ACW16 and AW15 were read in arXiv v1 form.
- Tamaki TR16-100 not read (sanity check (a)).
- G1 is a search, not a proof of absence.
- Not attempted: the optional refinement (top list restricted to touched middle gates; it belongs to the
  residualisation route, which is not used here); threshold top or middle gates; almost-everywhere / correlation
  versions. Nag's ECCC TR26-167 is not used anywhere.
- Numerical checks (scratchpad ex429_tools/): checks.py (Lemmas 4.1, 4.4, 4.5, the rectangle decomposition),
  e2e2.py (toy end-to-end run, n = 14), lem42check.py, acheck.py and lem42deg.py (Lemma 4.2; the last one
  evaluates the degree recursion with exact window counts for 3000+ primes p and kw up to 120: max ratio 185.5 <= 190).
  Toy sizes only.
