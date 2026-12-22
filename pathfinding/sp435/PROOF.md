# SP435 PROOF: weighted top and middle gates in sp429's three-layer class (ASSEMBLES KNOWN TOOLS)

2026-12-22/23, executor claude-opus-5-5 (AI model), following PLAN.md (planner: Fable). Version 2: revised after the
planner's review (REVIEW.md) and an independent Opus xhigh review (no fatal error found); v1 is kept as PROOF-v1.md.
Version 3: three wording fixes from the v2 diff check (PROOF-v2.md kept). AI-generated, AI-reviewed (planner +
independent), not refereed. Assembles known tools: the ACW16 digit decomposition,
small-seed probabilistic polynomials (AW15/ACW16), Williams' batch evaluation, the CW19/BW24 transfer. It rests on sp429
(PROOF.md v3 in pequalnp-related-findings/pathfinding/sp429/, reviewed by AI models, not refereed), whose lemmas are
imported by quotation. It tests no new idea. Its lower bound is an E^NP statement that cannot reach NP by this method
(sp442).

Labels: [proved here] = argued in this file; [quoted: src, place] = imported verbatim; [assumed] = used without a source
statement that covers it exactly (listed again in Section 8); [checked by script] = numerical toy check, not a proof.
Notation: n inputs, L := ceil(log2 n), logs base 2. "LTF" = linear threshold function [sum_i w_i e_i >= theta], integer
w_i, theta, in binary.

## 0. Results

Class TTT[M, F] [definition]. Integers M, F >= 1. Bottom gates: LTFs of x (any fan-in, any weights). Middle gates:
LTFs with at most F wires, each from a bottom gate. One top gate: an LTF with at most M wires, each from a middle gate.
Wires may repeat (fan-in counted with multiplicity). As in sp429 Section 1, unwired gates are deleted first (the function
is unchanged), after which there are at most M middle and at most M F bottom gates.

**T1 (algorithm) [proved here, Section 4].** For every delta in (0, 1) there is n_0(delta) such that for all n >= n_0:
there is a deterministic algorithm that, given k in {1, 2, 3}, the truth table of h: {0,1}^k -> {0,1}, and circuits
C_1, ..., C_k on n inputs with C_j in TTT[M_j, F_j],

        M_j * F_j <= n^(2 - delta)   for every j,

and all weights and thresholds of bit length at most W, where 1 <= W <= 2^(L^2), outputs p' with
|p' - Pr_x[h(C_1(x), ..., C_k(x)) = 1]| <= 1/n, in time 2^(n - n^(delta/8)) * poly(n, W).
This is additive-error estimation of the acceptance probability (CAPP), not exact satisfiability.

**T2 (lower bound) [proved here, Section 6, by re-instantiating sp429 Section 6].** There are two languages L1', L2' in
E^NP (defined in Section 6; they depend on nothing below) such that: for every delta in (0, 1) and all functions
M, F: N -> N_{>=1} with M(m) F(m) <= m^(2 - delta) for all sufficiently large m, one of L1', L2' has, for infinitely
many m, no circuit in TTT[M(m), F(m)] on m inputs. M and F need not be computable.

What is NOT claimed: no almost-everywhere or average-case version; no exact #SAT or SAT; nothing beyond M F <= m^(2-delta)
for a fixed delta > 0; not a wire bound; not NP; no derandomization of ACW16 Theorem 1.9. The constant n_0(delta) is not
explicit: Section 4.F needs n^(delta/4) > 2^(16/delta + O(1)) L^7, so n_0 is about 2^(Theta(1/delta^2)) (log2 n_0 at least
about 64/delta^2); it also inherits the unquantified "sufficiently large N" of Coppersmith's algorithm through sp429.

## 1. Scoping (from PLAN.md's header; statements of others as read by sp429 / sp441 / sp445, not re-read here)
Already covered by others, NOT claimed as new:
 - top fan-in M <= n^eps for small eps: ACW16 Corollary 1.1 (statement re-read here, arXiv v1 pdf p. 4, text l.272-276:
   "For every d > 0, m > 1, and delta in (0, 1), there is an eps > 0 such that the class E^NP does not have non-uniform
   circuits in AC0[d, m] o LTF o LTF[2^(n^eps), 2^(n^eps), n^(2-delta)]."); a top LTF of fan-in M <= n^(O(eps)) is a DNF
   of size 2^M, so it fits. T2 is incomparable to Corollary 1.1, not an extension of it: Corollary 1.1 allows
   2^(n^eps) middle LTFs of unbounded fan-in under an AC0[m] top of size 2^(n^eps); T2 allows an arbitrary-weight LTF
   top of fan-in up to n^(2-delta), but at most M middle gates and M F <= n^(2-delta) middle wires;
 - majority-type top: Kane-Williams Theorem 1.3 (quoted in sp429 Section 2: "There is no MAJ o LTF o LTF circuit of
   o(n^(3/2) / log^3 n) gates or o(n^(5/2) / log^(7/2) n) wires that computes B_n", B_n in P; by sp445 the argument does
   not depend on which symmetric top is used). It covers every such circuit with few GATES (top, middle, distinct
   bottom gates; bottom gates may be shared, so M F can be far above n^1.5) OR few WIRES (e.g. n^1.6 bottom gates of
   fan-in n^0.8);
 - either fan-in 1 (M = 1 or F = 1): the class is THR o THR with at most n^(2-delta) bottom gates; there T2 is implied by
   ACW16 Corollary 1.1 and weaker than Tamaki TR16-100 (per the sp437 executor's reading of an archived copy, its
   Theorem 1.2 concerns "depth 2 circuits with O(n^2/log^c n) gates"; not read here; Chen-Tal-Wang's slides attribute
   n^(2-eps) to Tamaki for THR o THR, unverified) and Chen-Tal-Wang TR26-039 (n^(2.5-eps), unrefereed);
 - majority top, small middle fan-in, unweighted bottoms: Hastad-Goldmann Theorem 5.
 - [by hand] sp429 T2 covers TTT circuits whose top and middle weights are small: a middle LTF with total absolute
   weight A_mid is a symmetric gate of A_mid wires after pushing negations into the bottom LTFs (a negated LTF is an
   LTF; a bottom gate feeding several middle gates is duplicated, which keeps the wire count), and a top LTF with
   total weight A_top is a symmetric gate of A_top wires (a negated middle LTF is an LTF); sp429 then needs
   A_top * A_mid <= m^2 / polylog, with only a polylog loss.
Possibly new (not found in the literature searched, Section 2): arbitrary-weight top with M > n^eps; and, under a
majority-type top, arbitrary-weight middle gates in circuits with at least about n^1.5 / log^3 n GATES AND at least
about n^2.5 / log^3.5 n WIRES (the gate condition forces M F >~ n^1.5 / log^3 n), with M F <= n^(2 - delta). E^NP only,
infinitely often, worst case.
Compared with sp429 the price for arbitrary weights is n^delta instead of polylog(n).

## 2. Gates

### G3 (literature, about 1 minute wall clock, 21:50-21:51 UTC; TR20-010 read at source in v2): does not fire.
Six web searches and one failed page fetch ("LTF o LTF o LTF", "THR o THR o THR", depth-three threshold circuits
satisfiability, E^NP depth three threshold, 2016-2026; Tamaki depth-3; deterministic CAPP for three threshold layers). Found only: depth-two
results (Tamaki TR16-100, as cited in Section 1; Chen-Tal-Wang TR26-039; ACW16), Kane-Williams 2016 (MAJ o LTF o LTF, function
in P), Chen-Santhanam-Srinivasan (wire-bounded depth d), and ECCC TR20-010. No algorithm or E^NP bound for three
threshold layers with this fan-in structure was found. A search is not a proof of absence.
TR20-010 = L. Chen, H. Ren, "Strong Average-Case Circuit Lower Bounds from Non-trivial Derandomization" (February 2020).
ECCC was down; in v2 it was read from an archived copy (web.archive.org, fetched 2026-12-22 22:11 UTC by the planner's
session; papers/tr20-010/). Theorem 1.13, pdf p. 5 (text l.304-305) [quoted: Chen-Ren]: "If there is a 2^n / n^(omega(1))
time CAPP algorithm for poly(n)-size MAJ o MAJ circuits. Then NEXP is not in MAJ o MAJ o MAJ." (the text layer renders
"not a subset" as "6⊂"). It is conditional, and there is no implication either way with this file: T1 does not give CAPP
for poly(n)-size MAJ o MAJ (it needs at most n^(2-delta) bottom gates per circuit), and its conclusion (NEXP against
polynomial-size depth three with a majority top) neither implies nor follows from T2 (E^NP against arbitrary weights with
M F <= m^(2-delta)) as far as seen here. Chen-Ren note (pdf p. 5, l.307-308) that "MAJ o MAJ o MAJ is actually
equivalent to MAJ o THR o THR (since MAJ o MAJ = MAJ o THR [GHR92])", so their conclusion covers arbitrary-weight
middle and bottom gates under a majority top, at polynomial size.

### G1: its literal condition holds for ACW16 Theorem 1.8's Step 4; the route below does not use that step.
Read at source (ACW16 = Alman, Chan, Williams, FOCS 2016, arXiv:1608.04355v1, text layer of the PDF; superscripts
restored from the layout of the text layer).
 - Theorem 7.1, pdf p. 19 (text l.1147-1150) [quoted]: "Every LTF can be computed by polynomial-size AC0 o MAJ circuits.
   Furthermore, the circuits can be constructed in polynomial time given the weights of the LTF, and the fan-in of each
   MAJ gate can be made n^(1+eps), for every desired eps > 0, and the circuit has depth O(log(1/eps))."
   What its proof (Section 7.2, pp. 19-20) does, as recorded for the plan's Route step 1: weights are first bounded by
   2^(b n log2 n) ("By standard facts about LTFs"); each weight is cut into blocks of ell = eps log n bits; each bit of
   the t = 1 + 1/eps numbers y_i is "a SYM gate of fan-in at most n * ell * 2^ell <= O~(n^(1+eps))"; the t numbers are
   added by AC0 circuits of poly(n) size (unbounded fan-in AND/OR) "and fixed depth independent of t"; each SYM gate
   becomes OR o AND o MAJ; size poly(W, t) <= n^b. The construction uses the weights' bit length W (number of blocks).
   Theorem 7.1 is not imported here: Lemmas 4.A and 4.C below prove what is needed from scratch, and ACW16 Lemma 7.1
   is not used anywhere in this file.
 - Proof of Theorem 1.8, Step 4, pdf pp. 21-22 (text l.1311-1324) [quoted]: "4. Apply Beigel-Tarui to the top of the
   circuit, and distribute. It is very important to observe that we cannot apply Beigel-Tarui (Theorem 7.2) to the
   entire circuit C'', as its total size is 2^(Omega(n^(1-delta/8) log n)), and the quasi-polynomial blowup of
   Beigel-Tarui would generate a huge circuit of size Omega(2^n), rendering our conversion intractable. However, the top
   MAJ o ACC0 part is still small. Invoking the depth reduction lemma of Beigel and Tarui (Theorem 7.2 above), we can
   replace the MAJ o ACC0 part in C'' of size 2^(O(n^eps log n)) (even though it has 2^(O(n^eps log n)) inputs from the
   XOR layer!) with a SYM o AND circuit of size 2^(n^(a eps)) for a constant a >= 1, where each AND has fan-in at most
   n^(a eps), and a depends only on the (constant) depth d and (constant) modulus m of the ACC0 subcircuit."
 - Finding: Step 4 uses exactly the property named in G1: the part above the XOR layer is an ACC0 circuit of size
   2^(O(n^eps log n)), so Beigel-Tarui turns it into SYM o AND with AND fan-in n^(a eps). A threshold top of fan-in
   M > n^(O(eps)) written as AC0 o MAJ[M^(1+eps)] puts majorities of fan-in n^(Omega(1)) into that part; it is then not
   an ACC0 circuit of size 2^(n^(O(eps))) (unless M is tiny), and Step 4 cannot be followed. So Theorem 1.8's proof
   cannot be followed past its Step 3 for this class.
 - Why the work continued (the planner may overrule this): G1's stated risk is an n^(Omega(1)) degree overhead per
   layer. The plan's Route steps 3 and 5 already replace Theorem 1.8's tools by sp429's (Lemma 4.2 polynomials, the batch
   step). sp429's architecture never takes a majority vote over seeds and never depth-reduces: every symmetric gate
   becomes a polynomial, and the seeds are summed exactly (modulus amplification). In that architecture the AC0 blocks of
   the gate replacement are only "is a sum of t = O(1/gamma) numbers at least theta?", which has an explicit F_2
   probabilistic polynomial of degree (tau + 2) 2^(t-1), tau = O(L^2), with a seed of O(L^2) bits (Lemma 4.C). The
   overhead is a constant 4^t times polylog(n); no n^(Omega(1)) loss occurs beyond the fan-in loss f^(1+gamma) of the
   gate replacement itself. The planner accepted continuing (REVIEW.md: the gate "was worded for one route only").

### G2: does not fire.
The bound reached is M F <= n^(2 - delta) for every delta > 0, for arbitrary-weight top and middle gates. This reaches
circuits outside Kane-Williams' theorem (those with many gates and many wires, Section 1), and arbitrary-weight tops
are handled in the whole range.

## 3. Imports

From sp429 PROOF.md v3 (pathfinding/sp429/PROOF.md; AI-reviewed, not refereed) [quoted: sp429]:
 I1 (sp429 Lemma 4.1, Section 4.1): "For f: {0..m} -> {0,1} let J_f = {t in 1..m : f(t) != f(t-1)}. For every z in
    {0,1}^m, f(|z|) = f(0) + sum_{t in J_f} [|z| >= t]  (mod 2)."
 I2 (sp429 Lemma 4.2, Section 4.1): "Let p be a prime, kw >= 2 even, and t an integer. There is a family
    (P^{p,t}_rho)_{rho in F_p^kw} of multilinear polynomials over F_2 in x = (x_1, ..., x_p) such that
    (i) deg P^{p,t}_rho <= 190 sqrt(kw p) for every rho;
    (ii) for every x in {0,1}^p: Pr_{rho uniform in F_p^kw}[P^{p,t}_rho(x) != [|x| >= t]] <= (1 + log_16 p) 2^(-kw);
    (iii) given (p, kw, t, rho), the monomial list of P^{p,t}_rho is computed in time poly(p) * T^2, where
    T := sum_{i <= 190 sqrt(kw p)} C(p, i) <= (p + 1)^(190 sqrt(kw p))."
    (sp429 proves it from AW15 Lemma 3.1, quoted there as Q1a.)
 I3 (sp429 Lemma 4.4, Section 4.3): "For K >= 1 let T_K(X) = sum_{j=0}^{K-1} C(K-1+j, j) X^j and A_K(X) = 1 - (1-X)^K
    T_K(X) in Z[X] (degree <= 2K - 1). For every integer a: A_K(a) = 0 mod 2^K if a is even and A_K(a) = 1 mod 2^K if
    a is odd."
 I4 (sp429 Lemma 4.5, Section 4.4): "Let alpha_1..alpha_N, beta_1..beta_N be integers and B <= 2N. Sort the 2N pairs
    (alpha_a, 1), (beta_b, 0) lexicographically (equal pairs in any order) and cut the sorted list into B consecutive
    blocks of at most ceil(2N/B) pairs; let pi(a), sigma(b) be the block indices of (alpha_a, 1), (beta_b, 0). Then
    (i) if pi(a) != sigma(b), then [alpha_a >= beta_b] = [sigma(b) < pi(a)]; (ii) the fraction of pairs (a, b) in
    [N]^2 with pi(a) = sigma(b) is at most 2/B + 1/N."
 I5 (sp429 Section 4.5, the algorithm, steps 1-5 and "Correctness"): re-instantiated in Section 4.F below with the
    polynomial Q_rho of this file; its own imports are Williams 2014 Lemma 2.3 (Coppersmith; sp429 Q2a: "For all
    sufficiently large N, and alpha <= .172, multiplication of an N x N^alpha matrix with an N^alpha x N matrix can be
    done in N^2 * poly(log N) arithmetic operations, over any field with O(2^poly(log N)) elements.") and Bertrand's
    postulate (sp429 Q6, assumed there).
 I6 (sp429 Section 6, proof of T2) with its imports Q4 (Bathie-Williams ITCS 2024, Section 3.2-3.3), Q5 (Chen-Williams
    CCC 2019, Lemmas 24, 26), Q7 (nondeterministic time hierarchy, assumed there): re-instantiated in Section 6.
 I7 (weights; sp429 Q3, Williams 2014, Section 2, pdf p. 6): "Without loss of generality, we can assume that the weights
    of all threshold gates in C have absolute value at most 2^(bn log2 n) [MTT61, Mur71]. (Every THR function is
    equivalent to one with weights of bit-complexity at most bn log2 n.)" (Used only in Section 5, P1'(b).)
 A1 [assumed: classical] For every l >= 1 there is an irreducible polynomial of degree l over F_2.
ACW16 Theorem 7.1 (quoted in Section 2) is the source of the idea of Lemma 4.A; it is not used as a premise.

## 4. Proof of T1 [proved here unless a line says otherwise]

### 4.A Digit decomposition of one LTF [proved here]
Lemma 4.A. Let lam(e) = [sum_{i=1}^f w_i e_i >= theta] (e in {0,1}^f) with integers |w_i| < 2^W (W >= 1), theta, and
let ell >= 1 be an integer. Put u_i(e) := e_i if w_i >= 0 and u_i(e) := 1 - e_i if w_i < 0; a_i := |w_i|;
theta' := theta + sum_{i : w_i < 0} a_i; m := ceil(W / ell); a_{i,k} := floor(a_i / 2^(k ell)) mod 2^ell (0 <= k < m);
t := the least integer t >= 1 with 2^((t-1) ell) >= f; for k < m let z_k(e) be the vector that lists u_i(e) exactly
a_{i,k} times (i = 1..f), of length m_k := sum_i a_{i,k} <= f (2^ell - 1); S_k := |z_k(e)|; and for j < t
        Y_j(e) := sum_{k<m} (floor(S_k / 2^(j ell)) mod 2^ell) * 2^((k+j) ell).
Put R' := (m + t) ell + t. Then for every e:
 (i)   lam(e) = [sum_{j<t} Y_j(e) >= theta'];
 (ii)  bit r of Y_j(e) equals bit (j ell + b) of S_k(e) if r = (k + j) ell + b with 0 <= k < m, 0 <= b < ell, and is
       0 otherwise;
 (iii) Y_j(e) < 2^R' and sum_j Y_j(e) <= sum_i a_i < 2^R'.
Proof. sum_i w_i e_i = sum_i a_i u_i - sum_{w_i<0} a_i, which gives (i) once sum_i a_i u_i = sum_j Y_j. Since
a_i = sum_{k<m} a_{i,k} 2^(k ell) (a_i < 2^W <= 2^(m ell)), sum_i a_i u_i = sum_k 2^(k ell) S_k. Each S_k <= f (2^ell - 1)
< f 2^ell <= 2^(t ell), so S_k = sum_{j<t} T_{k,j} 2^(j ell) with digits T_{k,j} := floor(S_k / 2^(j ell)) mod 2^ell.
Hence sum_k 2^(k ell) S_k = sum_j sum_k T_{k,j} 2^((k+j) ell) = sum_j Y_j. For fixed j the summands of Y_j occupy the
disjoint bit ranges [(k+j) ell, (k+j+1) ell), which gives (ii) and Y_j < 2^((m+t-1) ell) <= 2^R'. Finally
sum_j Y_j(e) = sum_i a_i u_i(e) <= sum_i a_i <= f (2^W - 1) < f 2^W <= 2^((t-1) ell) 2^(m ell) <= 2^R', using
f <= 2^((t-1) ell) (definition of t) and W <= m ell; this is the bound that gives c >= 1 in Lemma 4.D. QED
Remarks [proved here]. Each bit of Y_j is a symmetric function of the wire vector z_k of fan-in m_k <= f (2^ell - 1).
If ell := max(1, ceil(gamma log2 f)) for some gamma in (0, 1], then 2^ell <= 2 f^gamma, so m_k < 2 f^(1+gamma), and
t <= 1 + ceil(log2 f / ell) <= 1 + ceil(1/gamma).
[checked by script] toy435.py: (i)-(ii) on 63538 pairs (random LTF with f <= 6, W <= 9, ell <= 3; input e).

### 4.B Small-bias strings and a one-sided OR test [proved here, given A1]
Let l >= 1, pi an irreducible polynomial of degree l over F_2 (A1; found deterministically by trial division in time
2^(O(l))), GF(2^l) := F_2[X]/(pi), and bin: GF(2^l) -> F_2^l the coefficient vector (an F_2-linear bijection). For
(alpha, beta) in GF(2^l)^2 and N >= 1 let sigma(alpha, beta) in {0,1}^N have entries sigma_j := <bin(alpha^j), bin(beta)>
(j = 0..N-1; inner product over F_2).
Lemma 4.B. (i) For every nonzero c in F_2^N: 0 <= E_{alpha,beta}[(-1)^(sum_j c_j sigma_j)] <= (N-1)/2^l.
(ii) Let N = tau R and split sigma into tau consecutive blocks sigma_1, ..., sigma_tau of length R. For every nonzero
v in F_2^R: Pr_{alpha,beta}[<sigma_s, v> = 0 for all s] <= 2^(-tau) + (N-1)/2^l.
Proof. (i) By linearity of bin, sum_j c_j sigma_j = <bin(p_c(alpha)), bin(beta)> with p_c(X) := sum_j c_j X^j, a nonzero
polynomial over GF(2^l) of degree <= N - 1. If p_c(alpha) != 0, bin(p_c(alpha)) != 0 and the expectation over the
uniform bin(beta) is 0; if p_c(alpha) = 0 it is 1. So the expectation is Pr_alpha[p_c(alpha) = 0] in [0, (N-1)/2^l].
(ii) The indicator is prod_s (1 + (-1)^<sigma_s, v>)/2 = 2^(-tau) sum_{T subset [tau]} (-1)^(sum_{s in T} <sigma_s, v>).
For T nonempty the exponent is <c_T, sigma> with c_T := v placed in the blocks s in T, a nonzero vector; by (i) its
expectation is at most (N-1)/2^l. Hence the probability is at most 2^(-tau) (1 + (2^tau - 1)(N-1)/2^l). QED
[checked by script] (i) by full enumeration for l in {3, 4}, N in {2, 5, 9}, all c (the bound is attained); (ii) for
l = 4 and (tau, R) in {(1,4), (2,3), (3,2)}, all v.

### 4.C The comparison block as an F_2 probabilistic polynomial [proved here]
Lemma 4.C. Let t, R, tau >= 1, c an integer with 0 <= c < 2^R, and s = (s_1, ..., s_tau), s_q in {0,1}^R. In the
variables Y_{j,r} (j < t, r < R; put Y_{j,R} := 0) define F_2 polynomials for positions r = 0..R:
  P^(0)_r := Y_{0,r}, Q^(0)_r := bit r of c; for j = 1..t-1: P^(j)_r := P^(j-1)_r + Q^(j-1)_r + Y_{j,r},
  Q^(j)_0 := 0, Q^(j)_{r+1} := P^(j-1)_r Q^(j-1)_r + Q^(j-1)_r Y_{j,r} + Y_{j,r} P^(j-1)_r (r < R);
  D := P^(t-1), E := Q^(t-1);
  Gamma_s := D_R + E_R + sum_{i<R} D_i E_i prod_{q=1}^{tau} (1 + sum_{i<j<R} s_{q,j} (1 + D_j + E_j)).
 (i) deg Gamma_s <= (tau + 2) 2^(t-1).
 (ii) Let Y_0, ..., Y_{t-1} be integers in [0, 2^R) with X := Y_0 + ... + Y_{t-1} + c < 2^(R+1), and Y_{j,r} their bits.
      If s = sigma(alpha, beta) of Section 4.B with N = tau R (blocks of length R), then
      Pr_{alpha,beta}[Gamma_s(Y) != [X >= 2^R]] <= R (2^(-tau) + (N-1)/2^l), and the bad event is contained in the
      union of R events, one per i < R, each of probability <= 2^(-tau) + (N-1)/2^l.
Proof. (i) By induction the bits of P^(j), Q^(j) have degree <= 2^j (P^(0) degree 1, Q^(0) constant; a sum keeps the
maximum, the three products double it). The term of i has degree <= 2 * 2^(t-1) + tau * 2^(t-1).
(ii) Carry-save: for bits a, b, y, a + b + y = (a XOR b XOR y) + 2 MAJ(a, b, y), and MAJ(a,b,y) = ab + by + ya over F_2.
At a Boolean point let P^(j), Q^(j) also denote the integers with these bits (positions 0..R). Claim:
P^(j) + Q^(j) = c + Y_0 + ... + Y_j. For j = 0 this holds (c, Y_0 < 2^R). Step: summing the bit identity with weights
2^r over r = 0..R gives P^(j-1) + Q^(j-1) + Y_j = P^(j) + Q^(j) + 2^(R+1) MAJ_R, where MAJ_R is the majority at position
R, which the definition drops. All terms are >= 0 and the left side is a partial sum of X < 2^(R+1), so MAJ_R = 0 and the
claim follows. Hence D + E = X. Schoolbook addition gives bit R of X = D_R XOR E_R XOR carry_R, with carry_R = [(D mod 2^R) + (E mod 2^R)
>= 2^R]. Unrolling carry_{r+1} = g_r OR (p_r AND carry_r), carry_0 = 0, with g_r := D_r E_r and p_r := D_r XOR E_r:
carry_R = 1 iff some i < R has g_i = 1 and p_j = 1 for all i < j < R. At most one i qualifies (for i < i' both
qualifying, p_{i'} = 1 and g_{i'} = 1, but g and p exclude each other), so over F_2
carry_R = sum_{i<R} D_i E_i prod_{i<j<R} (D_j + E_j). For fixed i let v^(i) in F_2^R have entries 1 + D_j + E_j for
i < j < R and 0 elsewhere; prod_{i<j<R}(D_j + E_j) = [v^(i) = 0], and prod_q (1 + <s_q, v^(i)>) equals 1 iff all
<s_q, v^(i)> are 0. If v^(i) = 0 both are 1. If v^(i) != 0 the exact value is 0 and the approximation is wrong only on
the event "all tau parities of v^(i) vanish", of probability <= 2^(-tau) + (N-1)/2^l (Lemma 4.B(ii)). Off the union of
these R events Gamma_s(Y) = D_R + E_R + carry_R = [X >= 2^R]. QED
[checked by script] toy435.py: symbolic expansion over F_2 for (t, R, tau) in {(1,4,2), (2,3,2), (2,4,1), (3,3,1)}, all
c, all seeds of GF(2^4): the degree bound (i) and the exact carry-lookahead formula on every promise input; the error
bound (ii) over the full seed space of GF(2^7) for (1,3,3), (2,3,3), (3,2,3) (max errors 0.209, 0.135, 0 against bounds
0.5625, 0.5625, 0.328).

### 4.D The polynomial of one LTF gate [proved here]
Fix an LTF lam of fan-in f as in Lemma 4.A, ell >= 1, a prime p >= f (2^ell - 1), kw >= 2 even, tau >= 1, l >= 1, and a
length R* >= R'. If theta' <= 0 then lam is the constant 1, if theta' > sum_i a_i the constant 0; its polynomial is that
constant and it has no events. Otherwise 1 <= theta' <= sum_i a_i < 2^R', so c := 2^R' - theta' lies in [1, 2^R'), and
by Lemma 4.A(i),(iii), X := sum_j Y_j + c < 2^(R'+1) and lam(e) = [X >= 2^R'].
For rho in F_p^kw and (alpha, beta) in GF(2^l)^2 let s be the first R' entries of each of the tau blocks of
sigma(alpha, beta) in {0,1}^(tau R*). Define, as F_2 polynomials in e (with u_i = e_i or 1 + e_i):
  Yhat_{j, (k+j) ell + b} := sum_{t' in J_{jell+b}} P^{p,t'}_rho(z_k(e), 0^(p - m_k))  (k < m, b < ell), other bits 0,
where J_r := {t' in 1..m_k : bit r of t' != bit r of t' - 1} (I1 with the function w -> bit r of w, which is 0 at w = 0);
  Lam_{rho,alpha,beta}(e) := Gamma_s(Yhat(e)) with Gamma of Lemma 4.C for (t, R', c).
Lemma 4.D. (i) deg Lam <= (tau + 2) 2^(t-1) * 190 sqrt(kw p).
(ii) For every e in {0,1}^f: Lam_{rho,alpha,beta}(e) = lam(e) unless one of the following events occurs: the
"threshold events" P^{p,t'}_rho(z_k(e), 0...) != [|z_k(e)| >= t'] (k < m, 1 <= t' <= m_k), each of probability
<= (1 + log_16 p) 2^(-kw) over rho (I2(ii)), or one of the R' "carry events" of Lemma 4.C(ii) at the point Y(e), each of
probability <= 2^(-tau) + (tau R* - 1)/2^l over (alpha, beta). Every event depends only on the true point z_k(e) or
Y(e) and one seed.
Proof. (i): substitution of the degree-<=190 sqrt(kw p) polynomials Yhat into Gamma (Lemma 4.C(i)); literals have
degree 1. (ii): off the threshold events, I1 gives Yhat(e) = Y(e) bit by bit (Lemma 4.A(ii)); then Lemma 4.C(ii)
applies (Lemma 4.B(ii) with N = tau R*: a vector v supported in the first R' positions of each block is still a
vector in F_2^(R*), and the proof of 4.B(ii) is unchanged). QED

### 4.E The polynomial for h(C_1, ..., C_k) and its error [proved here]
Parameters (n large; delta in (0,1) fixed): gamma := delta/8; kw := the least even integer >= L^2 + 8L + log2 L + 1;
tau := L^2 + 8L + 1; for m >= 1, ell(m) := max(1, ceil(gamma log2 m)), m'' := m (2^ell(m) - 1), p(m'') := the least prime
>= m'' (<= 2 m'' by Bertrand, I5), Omega_{m''} := F_{p(m'')}^kw. For circuit j the middle layer uses ell := ell(F_j) and
p := p(F''_j) for all its middle gates, the top uses ell(M_j) and p(M''_j); each layer has one R*: the largest R' of its
gates; l := the least integer with 2^l >= (tau R*_max) 2^(L^2 + 8L + 1), where R*_max is the largest R* of all layers.
Bottom values y = (y_1, ..., y_S) (S <= sum_j M_j F_j). For circuit j, seeds rho_j in Omega_{F''_j}, rho'_j in
Omega_{M''_j}, (alpha_j, beta_j), (alpha'_j, beta'_j) in GF(2^l)^2; middle gate g: Mid_g(y) := Lam^(g)_{rho_j, alpha_j,
beta_j}(its wire vector of y's); top: Top_j := Lam^(top_j)_{rho'_j, alpha'_j, beta'_j}(its wire vector of Mid's). With
seed omega = all of these, in Omega := prod_j (Omega_{F''_j} x Omega_{M''_j} x GF(2^l)^4):
        Q_omega(y) := htilde(Top_1, ..., Top_k)   (htilde: the multilinear F_2 polynomial of h).
Every gate fits Lemma 4.D: a middle gate of fan-in f <= F_j has m_k <= f (2^ell - 1) <= F''_j <= p, and the same for the
top with M_j.
Lemma 4.E (error). For every x: Pr_omega[Q_omega(y(x)) != h(C_1(x), ..., C_k(x))] <= eta <= 1/(2n).
Proof. Fix x. List the events of Lemma 4.D for every gate, with the TRUE inputs of that gate (bottom values for middle
gates, true middle values for the top). Off their union, bottom-up: every Mid_g(y(x)) is the true value, so every top
gate is evaluated at its true inputs and returns C_j(x), and Q = h(C(x)). Count, with f <= n^2 (M_j, F_j <= n^(2-delta)),
2^ell <= 2 n^2, W <= 2^(L^2): per gate at most m * 2 f^(1+gamma) <= W * 2n^4 threshold events and R' <= (W + 2/gamma + 3)
(2L + 1) + 2/gamma + 2 <= W n carry events (n large); at most 3(n^2 + 1) gates; so at most 12 W n^6 <= 2^(L^2 + 6L + 4)
events. Each has probability <= 2^(-(L^2 + 8L)): threshold events since 1 + log_16 p <= L + 1 <= 2^(log2 L + 1)
(p <= 2 m'' < 4 n^2) and the choice of kw; carry events since 2^(-tau) + (tau R*_max)/2^l <= 2 * 2^(-(L^2 + 8L + 1)). Union
bound: eta <= 2^(4 - 2L) <= 16/n^2 <= 1/(2n) for n >= 32. (Seeds are shared by all gates of one layer; only fixed
points enter the union bound, so no independence between uses is needed, as in sp429 Lemma 4.3.) QED
Degree [proved here]. With t <= 1 + ceil(1/gamma) <= 2 + 8/delta, p(m'') <= 2 m'' < 4 m^(1+gamma), kw <= 2L^2 and
tau + 2 <= 2L^2 (L >= 10), Lemma 4.D(i) gives for a gate of fan-in bound m (= F_j or M_j):
  degree in its inputs <= (tau + 2) 2^(t-1) * 190 * 2 sqrt(kw) m^((1+gamma)/2) <= c_delta L^3 m^((1+gamma)/2),
  c_delta := 380 * 2 * sqrt(2) * 2^(1 + 8/delta).
Composition multiplies the two layers and htilde adds over circuits:
  d := deg Q_omega <= 3 c_delta^2 L^6 max_j (M_j F_j)^((1+gamma)/2) <= 3 c_delta^2 L^6 n^((2-delta)(1+delta/8)/2)
     <= 3 c_delta^2 L^6 n^(1 - 3delta/8).
Seed length: log2 |Omega_{m''}| = kw log2 p <= 2L^2 (4L + 2) <= 9 L^3, 2l <= 2(L^2 + 8L + 2 + log2(tau R*_max)) <= 6 L^2
(log2 R*_max <= L^2 + 2L, as R' <= W n); so log2 |Omega| <= 3 (18 L^3 + 12 L^2) <= 57 L^3.
[checked by script] toy435.py: three random THR o THR o THR circuits (n = 6, M = F = 3, middle weights up to 3000, top
up to 50000, ell = 1, tau = 8, l = 16, symmetric parts exact as Lemma 4.2 is for p <= 36100 kw, 600 random seeds):
max per-input seed error 0.010 / 0.008 / 0.022 against union bounds 0.88 / 0.89 / 0.85; seed-averaged acceptance
0.9975 / 0.7797 / 0.4718 against true 1.0 / 0.7812 / 0.4688. Monte Carlo over seeds; toy sizes only.

### 4.F The algorithm (sp429 Section 4.5, re-instantiated) [proved here, using I3-I5]
Parameters: kappa in {ceil(n^(delta/8)), ceil(n^(delta/8)) + 1} with n' := n - kappa even; N := 2^(n'/2); x = (v, a, b)
with v in {0,1}^kappa, a, b in {0,1}^(n'/2); Lambda := Omega x {0,1}^kappa; K := floor(log2 |Lambda|) + 1; B := 8 S n.
Steps 1-5 are those of sp429 Section 4.5 verbatim, with Q_rho replaced by Q_omega of Section 4.E: (1) bucket every bottom
LTF for every v by I4, ytilde_{i,v}(a,b) := [sigma_{i,v}(b) < pi_{i,v}(a)]; (2) for every omega build Q_omega as a
monomial list over F_2, read it as a 0/1 integer polynomial Qhat, and Phi_omega := multilinearisation of A_K(Qhat)
(I3) with coefficients in [0, 2^K), so Phi_omega(y) = [Q_omega(y) = 1] mod 2^K on Boolean y, deg Phi_omega <=
D := (2K - 1) d; (3) the matrices U[a, (lambda, T, e)] = c_T prod_{i in T} [pi_{i,v}(a) = e_i] and
V[(lambda, T, e), b] = prod_{i in T} [sigma_{i,v}(b) < e_i], inner dimension r <= |Lambda| (S B + 1)^D; (4) U V over a
prime field F_{p*} with r 2^K < p* <= 2 r 2^K + 2 by Q2a (I5) with zero padding to inner dimension floor(N^0.172);
(5) Vtilde(w) := (U V)[a, b] mod 2^K and p' := sum_w Vtilde(w) / (|Omega| 2^n).
Correctness (as in sp429): Vtilde(w) counts exactly the (omega, v) with Q_omega(ytilde_{., v}(w)) = 1; on clean points
(no bucket collision) ytilde = y (I4(i)); so |p' - target| <= eta + Pr[dirty] <= 1/(2n) + S (2/B + 1/N) by Lemma 4.E and
I4(ii). With B = 8 S n: S (2/B + 1/N) = 1/(4n) + S/N <= 1/(2n), as S <= 3 n^2 and N = 2^(n'/2). Total <= 1/n.
The hypothesis B <= 2N of I4 holds: B <= 24 n^3 <= 2N.
Sizes (n >= n_0(delta)):
 - K <= 57 L^3 + kappa + 2 <= 2 n^(delta/8); D <= 2 K d <= 12 c_delta^2 L^6 n^(1 - delta/4);
 - S B + 1 <= 72 n^5 + 1, so log2(S B + 1) <= 6L; log2 r <= log2 |Lambda| + 6 L D <= 2 n^(delta/8) + 72 c_delta^2 L^7
   n^(1 - delta/4) < 0.086 n' = log2 N^0.172 for large n. So step 4 applies (and p* <= N^2 is an allowed field size).
Time:
 - steps 4, 5: 2^(n') poly(n); step 1: 2^(kappa + n'/2) poly(n, W); step 3: N^1.172 poly(n);
 - step 2, for one omega (then a factor |Omega| <= 2^(57 L^3)); O_delta hides constants such as c_delta = 2^(O(1/delta)):
   (a) gate decompositions: poly(n, W) each; finding pi: 2^(O(l)) = 2^(O(L^2)).
   (b) each gate polynomial Lam in the gate's own inputs: the threshold polynomials have at most
       T <= (p + 1)^(190 sqrt(kw p)) monomials in the wire vector, p < 4 n^(2 - 3delta/4), so log2 T = O(L^2 n^(1-3delta/8)),
       built in poly(p) T^2 time (I2(iii)). Identifying repeated wires and substituting the literals u_i = 1 + e_i of
       negative weights expands a monomial of degree j into at most 2^j monomials (at most 2^(190 sqrt(kw p)) T terms);
       evaluating Gamma takes poly(n, W) further additions and products (Lemma 4.C, R' <= W n). With m the layer's
       fan-in bound (F_j or M_j, <= n^(2-delta)), which fixes p and hence the degree (Lemma 4.D(i)), every polynomial
       met is multilinear in the f <= m inputs of degree <= d_g := c_delta L^3 m^((1+gamma)/2) <= c_delta L^3
       n^(1-3delta/8), so has at most (m + 1)^(d_g) monomials; a product costs poly of the square of that. In all 2^(O_delta(L^4
       n^(1-3delta/8))) per gate, poly(n) gates.
   (c) composition: the top polynomial of circuit j, written in its middle inputs, has at most (M_j + 1)^(d_top)
       monomials (d_top <= c_delta L^3 n^(1-3delta/8)), each a product of at most d_top polynomials Mid_g(y): at most
       d_top (M_j + 1)^(d_top) = 2^(O_delta(L^4 n^(1-3delta/8))) products of polynomials in y; htilde and the
       amplification A_K add poly(n) + 2K products. Every polynomial in y formed here has degree <= D, so at most
       (S + 1)^D monomials, log2 <= D log2(S + 1) <= 6 L D <= 0.086 n'; one product costs poly(n, W) (S + 1)^(2D) <=
       2^(0.172 n') poly(n, W).
   In all: 2^(57 L^3 + O_delta(L^4 n^(1-3delta/8)) + 0.172 n') poly(n, W) <= N^0.4 poly(W) for large n, because
   L^4 n^(1-3delta/8) = o(n') and N^0.4 = 2^(0.2 n').
Total: 2^(n - kappa) poly(n, W) <= 2^(n - n^(delta/8)) poly(n, W). QED (T1)

## 5. Properties of TTT[M, F] used by the transfer [proved here; P1'-P4' replace sp429's P1-P4]
P1' (descriptions). A description on m inputs lists the bottom LTFs (weights and threshold in binary), the middle gates
(each a list of (wire index into the bottom list, weight) pairs and a threshold) and the top gate (a list of (wire
index into the middle list, weight) pairs and a threshold), in a fixed self-delimiting binary encoding. M' := number of
top wires, F' := largest number of wires of a middle gate. beta(m) := m^5. TL'(m) := the strings of length exactly
beta(m) consisting of a well-formed, normalised description (M' >= 1, every middle gate has >= 1 wire and is wired to
the top, every bottom gate is wired to a middle gate) with M' F' <= m^2, followed by padding 10...0.
 (a) Membership in TL'(m) and the fan-ins are decidable in poly(m) time; there is a poly(m)-size Boolean circuit
     U'_m(e, x) = E_e(x) for e in TL'(m), built in poly(m) time (iterated addition and comparison of at most m^2 + 1
     integers of at most beta(m) bits have poly-size circuits).
 (b) There is m_1 (depending on b of I7) such that for m >= m_1 every TTT[M, F] circuit on m inputs with M F <= m^2
     computes the same function as E_e for some e in TL'(m) with 1 <= M' <= M, 1 <= F' <= F: delete unwired gates;
     if the top has no wires give it one wire, of weight 0, to a middle gate with one wire, of weight 0, from the
     constant LTF [0 >= 1], keeping the thresholds (so the constants are kept); give every wireless middle gate one
     weight-0 wire from that LTF; replace every LTF (bottom, middle, top), as a function on its own wire cube, by an
     equivalent one with weights as in I7 (the circuit's function is unchanged, since every gate sees a point of its
     cube). Length: bottom <= m^2 gates of m + 1 numbers of O(m log^2 m) bits; middle <= M' F' <= m^2 wires with
     weights of O(F' log^2 F') = O(m^2 log^2 m) bits (F' <= m^2); top <= m^2 weights of O(m^2 log^2 m) bits; indices
     O(log m) bits: O(m^4 log^2 m) <= m^5 for large m (either reading of "log2 n" in I7).
P2' (projections). Fixing inputs to constants turns bottom LTFs into LTFs (threshold shifted); middle and top gates and
fan-ins are unchanged; for descriptions in TL' the thresholds grow by O(log m) bits.
P3' (parity). For P subset [N] with |P| >= 1, x -> XOR_{i in P} x_i is in TTT[1, |P|]: bottom gates
[sum_{i in P} x_i >= s] (s = 1..|P|), one middle gate [sum_{s} (-1)^(s+1) y_s >= 1] (the sum is 1 if |x_P| is odd and 0
if even), top [u >= 1]. For P empty: bottom [0 >= 1], middle [y >= 1], top [u >= 1]. Here M F <= N <= N^(2 - delta/2).
P4' (length change). If M(m) F(m) <= m^(2 - delta) and N <= m <= 2N with N^(delta/2) >= 4, then M(m) F(m) <=
4 N^(2 - delta) <= N^(2 - delta/2).

## 6. Proof of T2 [proved here: sp429 Section 6 (I6) with the following replacements; everything else verbatim]
 - Class and descriptions: C[M, F] -> TTT[M, F]; TL -> TL' (P1'); P1, P2, P3, P4 -> P1', P2', P3', P4'. The two
   languages L1', L2' are sp429's L_1, L_2 with TL replaced by TL'; they depend neither on delta nor on M, F.
 - WLOG delta = a0/b0 is rational: for irrational delta pick a rational delta' in (0, delta); the hypothesis holds for
   delta' and the conclusion has the same form.
 - Step 2 and Step 6: the assumed circuits have M F <= m^(2-delta) <= m^2, so P1'(b) applies; in Step 6, P4' gives
   M_tau F_tau <= N_x^(2 - delta/2) for the description tau of the circuit for L2' (N_x <= l_2 <= 2 N_x).
 - Step 7(a): the syntactic test becomes (M_tau F_tau)^(2 b0) <= N_x^(4 b0 - a0) (integer arithmetic, poly(n) time),
   i.e. M_tau F_tau <= N_x^(2 - delta/2). A guess that passes is a TTT[M_tau, F_tau] circuit with M_tau F_tau <=
   N_x^(2 - delta/2).
 - Step 7(c)-(d): queried code bits become parity circuits in TTT[1, N_x] (P3'), proof bits become tau with its last
   inputs fixed (P2'); T1 is applied with delta/2 in place of delta, k = 3, N_x inputs, weights of beta(l_2) + O(log n) =
   poly(n) <= 2^(L_x^2) bits. Its error 1/N_x replaces 9/N_x: completeness e_i >= 1 - 1/N_x >= 1 - gamma_pcp/2;
   soundness e_i* <= 1 - gamma_pcp + 1/N_x < 1 - gamma_pcp/2 (gamma_pcp := (1 - beta)(1 - s) as in sp429).
 - Time of Step 7: poly(n) + mu * 2^(N_x - N_x^(delta/16)) poly(n) <= 2^n n^(c3) 2^(-n^(delta/16)) <= 2^n / n^10 for
   large n (2^(N_x) <= 2 n^(k0) 2^n); finitely many n from a table.
So L (unary, in NTIME[2^n] \ NTIME[2^n / n^10]) would be in NTIME[2^n / n^10]: contradiction. QED (T2)
M and F enter only through the assumption, P1'(b) and P4' (as in sp429).

## 7. Sanity checks
(a) M = 1 or F = 1: TTT is then THR o THR with at most n^(2-delta) bottom gates; T2 gives n^(2-delta), which is implied by
    ACW16 Corollary 1.1 (a larger class at the same size) and weaker than sp429's n^2 / polylog for SYM o THR, Tamaki's
    O(n^2 / log^c n) (as cited in Section 1) and Chen-Tal-Wang's (unrefereed) n^(2.5-eps). Consistent with everything read.
(b) Parity of N bits is in TTT[1, N] (P3'); T2's hard languages are not parity.
(c) Kane-Williams Theorem 1.2 (quoted in sp429 Section 7(c)): Andreev's function has MAJ o MAJ o MAJ circuits of O(n)
    gates, i.e. M F up to O(n^2) when the wires are counted with multiplicity: just outside the range of T2, no conflict.
(d) Degree budget: the only polynomial losses are the factor (M F)^(gamma/2) <= n^(delta/8) from the symmetric fan-in
    f^(1+gamma), and the amplifier degree K ~ kappa ~ n^(delta/8) from the traded variables; together n^(delta/4) against
    the room n^(delta/2) / polylog left by sqrt(M F) <= n^(1 - delta/2). Constants: 4^t <= 2^(4 + 16/delta) and polylog
    factors.

## 8. Not checked at source / open
 - [assumed] A1 (irreducible polynomials of every degree over F_2). Inherited from sp429: Bertrand's postulate, the
   nondeterministic time hierarchy in unary form, Coppersmith's threshold N (unquantified), the proofs (not the
   statements) of the BW24 and CW19 imports, the original weight-bound papers behind I7.
 - sp429 itself is AI-reviewed, not refereed; its Lemma 4.2, Lemma 4.5 and Section 6 are used here as quoted.
 - Reviews: the planner's (REVIEW.md, no error found) and an independent Opus xhigh review (no fatal error found;
   its toy rerun was byte-identical). v2 applies the latter's fixes: the missing line in Lemma 4.A(iii), the product
   count of Section 4.F step 2, G3 (TR20-010 read), the gate-count scoping in Section 1, the size of n_0.
 - G1: the literal condition holds for ACW16 Theorem 1.8's Step 4; the route here avoids that step; the planner
   accepted continuing.
 - ACW16 Lemma 7.1 is not used anywhere; ACW16 Theorem 7.1 is not used as a premise.
 - Toy checks: toy435.py (run by run435.sh through fate, 18 s wall clock, 32 MB); output in toy435.out. Toy sizes only.
 - Not attempted: polylog instead of n^delta loss (would need a gate replacement with fan-in f * polylog(f), which the
   digit method does not give for t = O(1)); SAT instead of CAPP; more than three circuits in T1 (sp429's follow-up note
   suggests the same change works, not checked here).
