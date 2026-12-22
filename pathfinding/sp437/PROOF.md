# SP437 PROOF: n^3 / polylog wires for SYM o THR against E^NP (infinitely often, worst case), on sp429's pipeline

Status: We re-derive the weakest form of an unrefereed claim by Nag (ECCC TR26-167) using a different, standard
transfer (Bathie-Williams / Chen-Williams), on sp429's estimation pipeline. The algorithmic ideas are Nag's. Not a
new lower bound. For majority tops, exponential bounds have been known since Nisan (1994). AI-proved, AI-reviewed,
not refereed.

Version 2, 2026-12-22, executor claude-opus-5-5 (AI model), following PLAN.md (with its addendum) and PRECHECK.md
(input only); revised after an independent AI review (Opus, xhigh; no blocking error found); version 1 is kept as
PROOF-v1.md. Base: side-project429_workdir/PROOF.md version 3 (sp429; AI-proved, AI-reviewed, not refereed), used
only where a line says so.

Labels: [proved here] = argued in this file; [quoted: src, place] = imported, statement copied verbatim from the
place named; [assumed] = used without a source statement that covers it exactly (all listed again in Section 8).

PRIOR CLAIM THAT IS STRONGER (repeated in every statement below): Nag, ECCC TR26-167 (unrefereed, single author,
AI-assisted by its own disclosure) claims, for SYM o THR, an ALMOST-EVERYWHERE CORRELATION lower bound at
b n^3 / log^10 n wires for a language in E^NP (and n^3 / log^12 n for THR o THR). Nag's claim, if correct, IMPLIES
the "in particular" form of T2w: Nag counts the same simple-edge wires (input-to-bottom plus top incidences, each
bottom occurrence separately) after deleting zero-weight inputs and propagating constants (TR26-167, Section 2,
quoted in Section 1 item 4), so W_Nag(C) <= W(C) as counted here, and m^3 / log^11 m <= b m^3 / log^10 m for large m.
T2w is WEAKER (infinitely often, worst case, log^11). The proof here is independent of Nag in its text and in its
transfer only; it confirms none of Nag's almost-everywhere or correlation claims. It is not a new lower bound.
Credit: ALL the algorithmic ideas are Nag's: the touching selection (E1), the exact residualisation (E2), the one-hot
counting list, and the per-offset tables selected by a column scan (TR26-167, Sections 1.4, A.2-A.4 and A.3.1, as
summarised in sp417/NAG.md). They are re-proved here; no statement of Nag is used anywhere.
Scope: simple-edge SYM o THR contains MAJ o LTF. For majority tops Nisan (1994) gives 2^Omega(n) gates for inner
product mod 2 (IP2, in P), Section 1 item 3; so T2w is informative only for symmetric tops that are not majority
(nor, by padding with constant bottom gates and, for the negation, negating the bottom LTFs, a single count threshold [N >= t] or its negation). With a parity top,
IP2 has a SYM o THR circuit with 3n wires (Section 7(f)).

## 0. Results

Notation: n inputs, L := ceil(log2 n), x = (x_1..x_n).
Model (simple-edge SYM o THR) [definition]. A circuit C has bottom gates i = 1..m (m >= 0), gate i an LTF
X_i(x) = [sum_{t in S_i} a_{i,t} x_t >= theta_i] with a listed support S_i (subset of [n], each input listed at
most once, integer weights, possibly zero), each wired ONCE to the top gate, and a top function
s: {0..m} -> {0,1}; C(x) = s(sum_i X_i(x)). Wires: W(C) := sum_i |S_i| + m (input-to-bottom plus top incidences).
m = 0 is allowed: C is the constant s(0). Two bottom gates may compute the same LTF; each pays its own wires.

**T1w (algorithm) [proved here, Section 4].** For all n >= n_*: a deterministic algorithm, given k in {1, 2, 3},
the truth table of h: {0,1}^k -> {0,1} and SYM o THR circuits C_1..C_k on n inputs with integer weights of bit
length <= l_w and

        W(C_j) <= n^3 / L^10        for every j,

outputs p' with |p' - Pr_x[h(C_1(x), .., C_k(x)) = 1]| <= 3/n, in time 2^(n - L^2) poly(n, l_w).
n_*: the inequalities of Section 4.5 need L >= 2^46 with Lemma S (L >= 2^50 with sp429's Lemmas 4.1/4.2 instead,
Remark 4.6), i.e. n > 2^(2^46 - 1) with Lemma S (n > 2^(2^50 - 1) without it), and N = 2^(n'/2), n' ~ n - L^2, must exceed
the unquantified "sufficiently large N" of Coppersmith's algorithm (Q2a). Not optimised.
(Nag TR26-167, unrefereed, claims stronger estimators: conjunctions of four circuits, n^3/log^5 n wires at fixed
accuracy and n^3/log^7 n at inverse-polynomial accuracy, per sp417/NAG.md.)

**T2w (lower bound) [proved here, Section 6, re-instantiating sp429 Section 6 (itself BW24 Section 3.2)].** Let
Wf: N -> N satisfy Wf(m) <= m^3 / ceil(log2 m)^11 for all sufficiently large m. Then one of two languages L_1, L_2
in E^NP (Section 6; they do not depend on Wf) has, for infinitely many m, no SYM o THR circuit on m inputs with at
most Wf(m) wires. In particular: E^NP is not contained in SYM o THR with m^3 / ceil(log2 m)^11 wires (infinitely
often, worst case).
This is WEAKER than Nag's unrefereed claim (ECCC TR26-167: almost everywhere, correlation 1/2 + n^(-c),
b n^3 / log^10 n wires), which implies its "in particular" form (see the box above). For majority (or single
count-threshold) tops it is far weaker than Nisan's exponential bound for IP2 in P; it is informative only for the
other symmetric tops.
Where the wire bound comes from: E1 + E2 (Section 4.1-4.2) leave at most about kappa W / n non-constant coordinates
of each symmetric top per column; the counting polynomial can then be sp429's Lemma 4.1 + 4.2 (Remark 4.6) or the
optional Lemma S (Section 3), which only improves constants.

Not claimed: almost everywhere, average case or correlation versions; threshold top gate; anything new for
majority tops; NP or any class below
E^NP; anything beyond n^3 / polylog wires; any gate bound beyond the n^2.5 of Chen-Tal-Wang (a wire bound W gives
only W / (n + 1) gates).

## 1. G1 (literature gate): NOT triggered

1. Tamaki, ECCC TR16-100 (2016). ECCC is down today (maintenance page); the PDF was read from the Wayback Machine
   snapshot of https://eccc.weizmann.ac.il/report/2016/100/download/ (timestamp 20260211235936; 16 pages; sha256
   d56179edaf4310085e4c8f2d53deff806d694aebea2f9db4248b9e3cbc3a09a8; scratchpad ex437/dl_tam16/). Unrefereed (ECCC);
   no revision listed on the archived report page.
   [quoted: Tamaki TR16-100, Theorem 1.2, printed p. 1] "There exist a language L in E^NP and a constant c > 0 such
   that any family of depth 2 circuits with O(n^2 / log^c n) gates, where each gate is either symmetric or linear
   threshold, cannot compute L."
   [quoted: same, printed p. 1] "Note that a depth 2 linear threshold circuit with m gates may have O(mn) wires."
   [quoted: same, Section 5, printed p. 10] "In this section, we give a proof sketch of Theorem 1.2." It uses
   Ben-Sasson-Viola, whose conclusion there reads "L_n not in C_n holds for infinitely many n".
   So: GATES, depth two with symmetric or threshold gates anywhere (top included), E^NP, infinitely often. A gate
   bound G gives no wire bound above G (W >= G), so it does not give n^3 / polylog wires. Not triggered.
2. Chen-Tal-Wang, ECCC TR26-039 (text in side-project411_workdir/papers/user-supplied; published at STOC 2026
   according to Nag's revision note, not verified). [quoted: TR26-039, Theorem 1.1, p. 2] "For every constant
   eps in (0, 1), there is a function f in E^NP that cannot be computed by n^(2.5-eps)-size THR o THR circuits. The
   same holds for SYM o THR." "wire" occurs in the paper only inside its constructions (lines 447-1567 of the text
   copy); no wire lower bound is claimed. Size n^(2.5-eps) implies only n^(2.5-eps) wires. Not triggered.
3. Refereed bounds above n^2.5 wires at depth two. For MAJORITY tops: exponential, since Nisan (1994).
   [quoted: Kane-Williams, arXiv 1511.07860v1, "A Short History of Low-Depth Threshold Lower Bounds", p. 7; line 363
   of rev427/dl_kw16/paper.txt] "Hajnal et al. [HMP+ 93] proved the first size lower bounds for LTF o LTF circuits,
   showing that the inner product modulo 2 (a.k.a. IP2) requires 2^Omega(n) size when the weights of each LTF are
   small (polynomial in the input length). ... Nisan [Nis94] elegantly applied communication complexity ideas to
   extend the exponential lower bound to MAJ o LTF circuits; that is, the lower bound holds even if the weights of
   the LTFs on the hidden layer are arbitrary." (Nisan's paper itself not read.) Simple-edge SYM o THR contains
   MAJ o LTF, and a top [N >= t] over m bottom gates is MAJ over at most 2m + 1 gates after adding constant bottom
   gates [proved here: add 2t - m constant-0 gates or m - 2t constant-1 gates, plus one constant-1 gate if MAJ means strict majority; a negated top [N < t] becomes [N' >= m - t + 1] after negating every bottom LTF]. So for these tops IP2 (in P) needs
   2^Omega(n) gates, hence wires; T2w adds nothing there. For general symmetric tops (e.g. parity, which computes
   IP2 with 3n wires) and for threshold tops: nothing above n^2.5 wires found.
   - Kane-Williams (STOC 2016; arXiv 1511.07860v1, abstract): Andreev's function (linear time) "cannot be computed
     on a (1/2 + eps)-fraction of n-bit inputs by depth-two linear threshold circuits of o(eps^3 n^(3/2) / log^3 n)
     gates, nor can it be computed with o(eps^3 n^(5/2) / log^(7/2) n) wires" [quoted]; Theorem 1.3 the same scale
     for MAJ o LTF o LTF and a function B_n in P.
   - Alman-Chan-Williams (FOCS 2016; arXiv 1608.04355v1, p. 4) [quoted: Corollary 1.1] "For every d > 0, m > 1, and
     delta in (0, 1), there is an eps > 0 such that the class E^NP does not have non-uniform circuits in AC0[d, m] o
     LTF o LTF[2^(n^eps), 2^(n^eps), n^(2-delta)]." Bottom-layer GATES n^(2-delta): no wire bound above that.
   - Kabanets-Kane-Lu (STOC 2017, ECCC TR17-026): NOT read at source (ECCC down). Per Nag TR26-167 p. 4 and a search
     summary: n^(3/2 + 1/d) / log^O(d^2) n wires against degree-d PTF gates for a P-time function; d = 1 is the
     n^2.5 scale.
   - Searches (2026-12-22): "wire lower bound depth-two threshold circuits n^3 E^NP symmetric", "\"wire lower
     bounds\" \"threshold circuits\" 2026", a query on Nag's TR26-167, the
     Kabanets-Kane-Lu title. Hits beyond the above: arXiv 2612.00720 (Tomar, unrefereed; cites Nag for "near-cubic
     wire bounds against SYM o THR"); arXiv 2612.00239 (parity, depth d); a preprints.org survey (unrefereed, not
     read). Search coverage is not exhaustive: "not found", not "does not exist".
4. Nag, ECCC TR26-167 (unrefereed). [quoted: TR26-167 (August 2026 copy, side-project347_workdir/papers), abstract]
   "For every fixed c > 0, there is one language F_c and positive constants b_S,c and b_T,c such that, at every
   sufficiently large input length n, no SYM o THR circuit with at most b_S,c n^3 / log^10 n wires and no THR o THR
   circuit with at most b_T,c n^3 / log^12 n wires has agreement at least 1/2 + n^-c with (F_c)_n." Revision 1
   (25 Sep 2026, stored ECCC page) has the same statement. Its wire count [quoted: TR26-167, Section 2, p. 8]:
   "Physical wires count input-to-bottom incidences and top incidences in a strictly layered simple-edge
   presentation. Parallel uses are explicit occurrences, zero-weight inputs and zero top coefficients are deleted,
   and constants are propagated before the resource is measured." T2w is weaker than this claim and implied by it.
Outcome: neither Tamaki's statement nor any refereed result found gives n^3 / polylog wires for E^NP against
SYM o THR with general symmetric tops; for majority tops much more is known (Nisan, item 3). Proceed, with the
claim restricted accordingly.

## 2. Imported statements

From sp429 PROOF.md v3 (side-project429_workdir/PROOF.md; AI-proved and AI-reviewed, NOT refereed; quoted
verbatim, place = its section):
 S1 [quoted: sp429 Lemma 4.2a] "Let p be a prime, 1 <= kw <= p, and let (alpha_nu)_{nu in I} be distinct elements of
    F_p (I finite). For rho = (rho_0, ..., rho_{kw-1}) uniform in F_p^kw put i_nu := sum_l rho_l alpha_nu^l. Then any kw
    of the i_nu are independent and each is uniform on F_p."
 S2 [quoted: sp429 Lemma 4.4] "For K >= 1 let T_K(X) = sum_{j=0}^{K-1} C(K-1+j, j) X^j and A_K(X) = 1 - (1-X)^K T_K(X)
    in Z[X] (degree <= 2K - 1). For every integer a: A_K(a) = 0 mod 2^K if a is even and A_K(a) = 1 mod 2^K if a
    is odd."
 S3 [quoted: sp429 Lemma 4.5] "Let alpha_1..alpha_N, beta_1..beta_N be integers and B <= 2N. Sort the 2N pairs
    (alpha_a, 1), (beta_b, 0) lexicographically (equal pairs in any order) and cut the sorted list into B
    consecutive blocks of at most ceil(2N/B) pairs; let pi(a), sigma(b) be the block indices of (alpha_a, 1),
    (beta_b, 0). Then (i) if pi(a) != sigma(b), then [alpha_a >= beta_b] = [sigma(b) < pi(a)]; (ii) the fraction of
    pairs (a, b) in [N]^2 with pi(a) = sigma(b) is at most 2/B + 1/N."
 S4 [quoted: sp429 Section 4.5, Steps 3-5] "3. Matrices: for each lambda = (rho, v), each monomial T of Phi_rho
    (coefficient c != 0) and each e in [B]^T: U[a, (lambda, T, e)] = c * prod_{i in T} [pi_{i,v}(a) = e_i],
    V[(lambda, T, e), b] = prod_{i in T} [sigma_{i,v}(b) < e_i]. Summing over e gives c * prod_{i in T}
    ytilde_{i,v}(a, b), so (U V)[a, b] = sum_{(rho, v)} Phi_rho(ytilde_{.,v}(a, b)). Inner dimension r <= |Lambda| *
    sum_{t <= D} C(S, t) B^t <= |Lambda| (S B + 1)^D. 4. Compute U V over F_p*, p* a prime with r 2^K < p* <= 2 r 2^K
    + 2 (exists by Q6; found by trial division), so the integer entries (in [0, r 2^K)) are recovered exactly; use
    Q2a with zero padding to inner dimension floor(N^0.172) (needs r <= N^0.172, checked below; p* <= 2^(n') = N^2,
    so the field size is allowed). 5. Vtilde(w) := (U V)[a, b] mod 2^K."
 S5 [quoted: sp429 Section 6, Steps 1-7] used in Section 6 below; the class-dependent lines are replaced there and
    every replacement is listed.
External statements, as quoted verbatim with locations in sp429 Section 3 (Q-numbers are sp429's):
 Q2a [quoted: Williams 2014, arXiv 1401.2444v1, Lemma 2.3, pdf p. 7; re-located by me at line 417 of the text copy
    ex429/dl_wil14/paper.txt] "For all sufficiently large N, and alpha <= .172, multiplication of an N x N^alpha
    matrix with an N^alpha x N matrix can be done in N^2 * poly(log N) arithmetic operations, over any field with
    O(2^poly(log N)) elements."
 Q3 [quoted: Williams 2014, Section 2, pdf p. 6; re-located at lines 295-297] "Without loss of generality, we can
    assume that the weights of all threshold gates in C have absolute value at most 2^(bn log2 n) [MTT61, Mur71].
    (Every THR function is equivalent to one with weights of bit-complexity at most bn log2 n.)"
 Q4 (BW24 = Bathie-Williams, ITCS 2024, LIPIcs 287) a-i, Q5 (CW19 = Chen-Williams, CCC 2019) a-c: exactly as in sp429
    Section 3 (verbatim quotes with page numbers there; BW24 Theorem 3.7 and Section 3.3 re-located by me at lines
    800-813 of ex429/dl_bw24_lipics/paper.txt). They enter only through S5.
 Q6 [assumed] Bertrand's postulate. Q7 [assumed] the nondeterministic time hierarchy for unary languages in the
    form of sp429 Q7 (BW24 use it, Q4a).

## 3. Lemma S: one-hot counting polynomials (optional refinement) [proved here]
Not needed for T1w/T2w (Remark 4.6: sp429's Lemmas 4.1 and 4.2 suffice, with n_* about L >= 2^50 instead of
2^46). It is kept because it is checked (the independent review checked Lemmas S and T line by line and found
them correct), it has better constants, and it needs no union bound over thresholds.

Lemma W (window polynomials). Let a >= 0, Lw >= 0 be integers and f: {a, .., a+Lw} -> F_2. There are unique
c_0..c_Lw in F_2 such that for every finite set U of variables and every y in {0,1}^U with a <= |y| <= a + Lw:
sum_{i <= Lw} c_i e_i(y) = f(|y|), where e_i(y) = sum_{T subset U, |T| = i} prod_{t in T} y_t. Degree <= Lw.
Proof. e_i(y) counts the i-subsets of the support of y, so e_i(y) = C(|y|, i) mod 2. We need sum_i c_i C(a+u, i) =
f(a+u) mod 2 for u = 0..Lw. By Vandermonde's identity C(a+u, i) = sum_l C(u, l) C(a, i-l), so the matrix
(C(a+u, i))_{u,i} equals Up * Lo with Up_{u,l} = C(u, l) (lower unitriangular) and Lo_{l,i} = C(a, i-l) (upper
unitriangular, C(a, 0) = 1); its determinant is 1, so it is invertible over F_2. QED
(This is the F_2 form of AW15 Lemma 3.1 with its Lemma 3.2, which sp429 quotes as Q1a; proved here directly.)

Lemma T (variance-sensitive kk-th moment tail). Let kk >= 2 be even and Y_1..Y_m in {0,1} with any kk of them
independent and Pr[Y_t = 1] = q for all t; mu := m q. Then
  E[(sum_t Y_t - mu)^kk] <= (kk/2) (e mu kk/2 + kk^2/4)^(kk/2),
and for every delta > 0 with delta^2 >= 16 (e mu kk/2 + kk^2/4): Pr[|sum_t Y_t - mu| >= delta] <= (kk/2) 4^(-kk)
<= 2^(-kk-1). In particular, if mu <= mubar then delta := 5 sqrt(kk mubar) + 2 kk qualifies (25 >= 8e).
Proof. Z_t := Y_t - q: |Z_t| <= 1, E Z_t = 0, E Z_t^2 = q(1-q) <= q, so |E Z_t^a| <= E Z_t^2 <= q for a >= 2.
E[(sum Z_t)^kk] = sum over tuples (t_1..t_kk) in [m]^kk of E[prod_l Z_{t_l}]. A tuple has at most kk distinct
indices, whose Z's are independent, so its term is the product over its distinct indices of E Z^(multiplicity):
zero if some multiplicity is 1; otherwise every multiplicity is >= 2, there are j <= kk/2 distinct indices, and the
term is at most q^j in absolute value. Tuples with exactly j distinct indices: at most C(m, j) j^kk. Hence
E <= sum_{j=1}^{kk/2} C(m, j) j^kk q^j <= sum_j (mu^j / j!) j^kk <= sum_j (e mu)^j j^(kk-j)       (j! >= (j/e)^j)
  <= sum_j (e mu)^j (kk/2)^(kk-j) = (kk/2)^kk sum_{j=1}^{kk/2} rr^j,   rr := 2 e mu / kk.
If rr >= 1 the sum is <= (kk/2) rr^(kk/2), giving (kk/2) (e mu kk/2)^(kk/2); if rr < 1 it is <= (kk/2), giving
(kk/2)(kk/2)^kk = (kk/2)(kk^2/4)^(kk/2). Both are <= (kk/2)(e mu kk/2 + kk^2/4)^(kk/2). As kk is even, Markov on
(sum Z)^kk gives Pr[|sum Z| >= delta] <= (kk/2) ((e mu kk/2 + kk^2/4)/delta^2)^(kk/2) <= (kk/2) 16^(-kk/2), and
(kk/2) 4^(-kk) <= 2^(-kk-1) as kk <= 2^kk. For the last claim: (5 sqrt(kk mubar) + 2kk)^2 >= 25 kk mu + 4 kk^2 >=
16 (e mu kk/2 + kk^2/4). QED
(The bound is monotone in mu, so a threshold fixed from an upper bound mubar is valid for every lighter input:
this is what lets the levels below be set from R instead of the unknown weight. The refereed reference the plan
names, Schmidt-Siegel-Srinivasan 1995, was not looked up; the lemma is proved here instead.)

Lemma S (one-hot counting polynomials for inputs of weight <= R). Let p be a prime, kk >= 2 even with kk <= p, R an integer with
0 <= R <= p, and phi: {0..R} -> F_2 any function. For each rho in F_p^kk there is a multilinear polynomial
P^phi_rho over F_2 in variables (x_i)_{i in F_p} such that
 (i)   deg P^phi_rho <= min(R, 250 sqrt(kk R) + 380 kk), and <= min(R, 105 sqrt(kk R) + 126 kk) if kk >= 16;
 (ii)  for every x in {0,1}^p with |x| <= R there is a set Bad_x of seeds, NOT depending on phi, with
       |Bad_x| / p^kk <= J 2^(-kk-1), where J = 0 if R <= kk and J <= 1 + log_16(2R/kk) <= 1 + log_16 p otherwise,
       such that P^phi_rho(x) = phi(|x|) for every rho not in Bad_x and every phi;
 (iii) given (p, kk, R, phi, rho), the monomial list of P^phi_rho is computed in time poly(p) T^2, where
       T := sum_{i <= Dmax} C(p, i) and Dmax is the degree bound of (i).
Compared with the plan's target: (ii) is stronger than (1 + log_16 p) 2^(1-k) and holds for every phi at once (so
no union bound over the thresholds of a symmetric function is needed); the degree recursion is additive per level
(D_j <= D_(j+1) + window_j), not 2 D_(j+1) + window_j, because one-hot exact-weight indicators replace the
threshold recursion of sp429 Lemma 4.2.

Construction. Write H_rho(i) := sum_{l < kk} rho_l i^l in F_p, read as an integer in {0..p-1}.
 - n_j := ceil(p / 16^j) (j >= 0; n_0 = p), R_j := R n_j / p (rational), J := the least j >= 0 with R_j <= kk.
 - U_j := {i in F_p : H_rho(i) < n_j} (U_0 = F_p; U_0 contains U_1 contains ...), w_j(x) := sum_{i in U_j} x_i.
 - delta_0 := 0, delta_j := 5 sqrt(kk R_j) + 2 kk (1 <= j <= J); V_0 := R, V_j := min(R, ceil(R_j + delta_j) - 1).
 - lambda_j := n_j / n_(j+1), Delta_j := delta_j + lambda_j delta_(j+1) (0 <= j < J);
   I_j(u) := {y in Z : 0 <= y <= V_j, |y - lambda_j u| < Delta_j}, a set of consecutive integers (maybe empty).
 - Win(U; I; f) := the polynomial of Lemma W in the variables (x_i)_{i in U} for the window I and the function f
   (0 if I is empty).
 Case A (exact): if R <= Drec (the degree bound of the recursion below, computable from p, kk, R), in particular
 if J = 0: P^phi_rho := Win(F_p; {0..R}; phi). Degree <= R, exact for all |x| <= R, Bad_x := empty.
 Case B (recursion), J >= 1:
   E_J(v) := Win(U_J; {0..V_J}; y -> [y = v])                                for v in {0..V_J};
   E_j(v) := sum_{u=0}^{V_(j+1)} E_(j+1)(u) * Win(U_j; I_j(u); y -> [y = v])   for 1 <= j < J, v in {0..V_j};
   P^phi_rho := sum_{u=0}^{V_1} E_1(u) * Win(F_p; I_0(u); phi);
 products over F_2, multilinearised (x_i^2 = x_i).
Proof of (ii). Fix x with |x| <= R; put mu_j := |x| n_j / p (<= R_j; mu_0 = w_0 = |x|). Let Good_x be the event
"|w_j - mu_j| < delta_j for all 1 <= j <= J" and Bad_x its complement (in Case A, Bad_x is empty).
 Probability. For 1 <= j <= J, w_j = sum_{i in supp x} [H_rho(i) < n_j]. By S1 (with kw = kk <= p, the alpha's = the
 elements of supp x) the values H_rho(i) are kk-wise independent and uniform on F_p, so the summands are kk-wise
 independent Bernoulli(n_j / p) with mean sum mu_j <= R_j. Lemma T with mubar = R_j: Pr[|w_j - mu_j| >= delta_j] <=
 2^(-kk-1). Union over j: Pr[Bad_x] <= J 2^(-kk-1). Bad_x is defined without phi.
 Bound on J: if R / 16^j <= kk - 1 then R_j <= R (p/16^j + 1)/p <= R/16^j + 1 <= kk; so J <= ceil(log_16(R/(kk-1)))
 <= 1 + log_16(2R/kk) when R > kk, and R <= p gives J <= 1 + log_16 p.
 Two facts on Good_x: (a) 0 <= w_j <= V_j for all j (w_j <= |x| <= R, and w_j < mu_j + delta_j <= R_j + delta_j);
 (b) w_j in I_j(w_(j+1)) for 0 <= j < J: lambda_j mu_(j+1) = mu_j, so |w_j - lambda_j w_(j+1)| <= |w_j - mu_j| +
 lambda_j |mu_(j+1) - w_(j+1)| < delta_j + lambda_j delta_(j+1) = Delta_j (for j = 0 the first term is 0 and the
 second is strict), together with (a).
 Claim: on Good_x, E_j(v)(x) = [w_j = v] for all 1 <= j <= J and v in {0..V_j}. Downward induction. j = J: by (a)
 w_J is in {0..V_J}, so Lemma W applies. j < J: by induction exactly one u in {0..V_(j+1)}, namely u = w_(j+1) (in
 range by (a)), has E_(j+1)(u)(x) = 1, so E_j(v)(x) = Win(U_j; I_j(w_(j+1)); [. = v])(x); by (b) w_j lies in that
 window, so Lemma W gives [w_j = v].
 Output: likewise P^phi_rho(x) = Win(F_p; I_0(w_1); phi)(x) = phi(w_0) = phi(|x|), as w_0 lies in I_0(w_1)
 (subset of {0..R}, where phi is defined). This holds for every phi.
Proof of (i). In Case A the degree is R <= Drec. In Case B, by induction deg E_J <= V_J, deg E_j <= deg E_(j+1) +
max_u (|I_j(u)| - 1), deg P <= deg E_1 + max_u (|I_0(u)| - 1), and |I_j(u)| <= min(ceil(2 Delta_j), V_j + 1); so
   deg P <= Drec := V_J + sum_{j=0}^{J-1} min(ceil(2 Delta_j) - 1, V_j),
and in both cases deg P <= min(R, Drec). Bounds on Drec:
 - V_J <= R_J + delta_J <= kk + 5 kk + 2 kk = 8 kk (R_J <= kk).
 - lambda_j < lambda* := 16 kk / (kk - 1) for j < J: by minimality of J, kk < R_j < R/16^j + 1, so 16^j < R/(kk-1)
   <= p/(kk-1); and n_(j+1) >= p/16^(j+1), n_j <= p/16^j + 1 give lambda_j <= 16 (1 + 16^j/p) < lambda*.
 - sum_{j<J} 2 Delta_j <= 2 (1 + lambda*) sum_{j=1}^J delta_j, and as R_j <= R/16^j + 1,
   sum_{j=1}^J delta_j <= (5/3) sqrt(kk R) + J (5 sqrt(kk) + 2kk) <= (5/3) sqrt(kk R) + gam kk J,
   gam := 5/sqrt(2) + 2 <= 5.54 (kk >= 2), gam := 5/4 + 2 = 3.25 (kk >= 16).
 - kk J <= kk + kk log_16(2R/kk) <= kk + 0.3753 sqrt(kk R) (ln y <= (2/e) sqrt(y) for y >= 1).
 Hence Drec <= 8 kk + 2(1 + lambda*) [(5/3 + 0.3753 gam) sqrt(kk R) + gam kk]:
 kk >= 2 (lambda* <= 32): <= 247.2 sqrt(kk R) + 373.4 kk; kk >= 16 (lambda* <= 256/15): <= 104.3 sqrt(kk R) + 125.5 kk.
Proof of (iii). n_j, R_j, J, the windows: poly(p) arithmetic (delta_j only needs comparisons with integers; any
rational upper approximation of delta_j works, as only "delta_j >= 5 sqrt(kk R_j) + 2kk" is used). Each Win: solve
an (Lw+1) x (Lw+1) system over F_2 and expand at most T monomials. There are at most (p+1)^2 products per level and
at most 1 + log_16 p levels; every polynomial handled is multilinear of degree <= Dmax in p variables, so has at
most T monomials, and a product costs poly(p) T^2. QED

Toy checks (tiny python, all in checks/, outputs checks/*.out; measured run times: lemS 8 s, tailcheck 66 s,
degtable <1 s, monocheck 1 s; e2e (Section 4) about 6 s):
 - lemS.py (exact evaluation of P^phi_rho(x), via e_i(y) = C(|y|, i) mod 2, exhaustive over ALL x with |x| <= R,
   grouped by level-weight profile; 40 random seeds per row; phi = all thresholds [|x| >= t], t = 0..R+1, plus 3
   random phi). Lemma's parameters (ratio 16): p in {17, 31, 61}, kk in {2, 4}, R in {6..12}: 0 wrong outputs on
   Good_x, Bad_x never occurred. To exercise the windows (at these p the lemma's windows cover everything), the
   same code with ratio 2, 3 or 4 and delta scaled by 1/10 or 1/20 (the induction holds for any positive deltas):
   Bad_x fractions 0.22-0.56, and still 0 wrong outputs on Good_x, e.g. "61 2 12 2 1/10 | 3 22(min with R: 12) |
   40 90844607586920 46818551670280 0 0.4846". Part B, all seeds: max Pr_rho[Bad_x] = 0.00107 (p = 61, kk = 2) vs
   bound 0.125; 0 for p = 17.
 - monocheck.py: explicit monomial lists built by the recursion (p = 11, 13; ratio 2, 3; delta/10; J = 2) agree with
   the exact evaluation on all x with |x| <= R (12 cases, 0 mismatches, 0 wrong on Good_x); degrees 0-11 vs computed
   bound 10-12.
 - tailcheck.py: EXACT kk-wise samples (all rho in F_p^kk; p in {17, 31, 61} with kk = 2, p = 17 with kk = 4, p = 13
   with kk = 6; |X| in {kk, 2kk, p/2, p}; densities 1/p .. 1/2): max ratio E[(w - mu)^kk] / bound = 0.3116 (<= 1
   required); Pr[|w - mu| >= 5 sqrt(kk mu) + 2kk] <= 0.0073 vs bound (kk/2) 4^-kk = 0.0625 (kk = 2), 0 for kk >= 4.
   (Its last column, the least t with empirical tail <= 2^(-kk-1), prints the sentinel 1e9 when no attained
   deviation qualifies; those rows have tail 0 at delta.)
 - degtable.py: Drec from its recursion for 1488 (p, kk, R), p up to 2^61 - 1, kk up to 200: max Drec / (250
   sqrt(kkR) + 380 kk) = 0.2267, max Drec / (105 sqrt(kkR) + 126 kk) = 0.5397 (kk >= 16); Drec / sqrt(kk R) tends to
   about 56.7 for large R/kk. The additive kk term does not break the cap (plan's kill condition not met).

## 4. Proof of T1w [proved here unless a line says otherwise]

### 4.1 E1: touching selection
Lemma E1. Let S_1..S_M be subsets of [n] (repetitions allowed) with sum_g |S_g| = Sig, and 1 <= kappa <= n. A set
I subset [n] with |I| = kappa and #{g : S_g meets I} <= kappa Sig / n is found deterministically in poly(n, M) time.
Proof. For uniform random I of size kappa, Pr[S meets I] <= sum_{t in S} Pr[t in I] = kappa |S| / n; sum over g.
Conditional expectations: after choosing a set Ch (|Ch| < kappa), with r := kappa - |Ch| and Rest := [n] minus Ch,
let Phi(Ch) := sum_g ( [S_g meets Ch] + [S_g misses Ch] (1 - C(|Rest minus S_g|, r) / C(|Rest|, r)) ), the expected
count when the remaining r elements form a uniform r-subset of Rest. Picking a uniform element t of that r-subset,
t is uniform on Rest and the other r - 1 form a uniform (r-1)-subset of Rest minus {t}; so Phi(Ch) is the average
of Phi(Ch + t) over t in Rest, and some t has Phi(Ch + t) <= Phi(Ch). After kappa steps Phi is the actual count,
<= Phi(empty) <= kappa Sig / n. Exact rational arithmetic with binomials of numbers <= n. QED
Remark (simpler E1) [proved here]. Let occ(t) := #{g : t in S_g}; sum_t occ(t) = Sig. The kappa inputs with the
smallest occ have total occurrence <= kappa Sig / n (the average of the kappa smallest values is at most the
overall average), and the number of sets meeting I is at most sum_{t in I} occ(t). So taking those kappa inputs
works as well, in O(n log n + Sig) time; the conditional-expectation version is kept only because it was checked.

### 4.2 E2: exact residualisation
Fix I (|I| = kappa); write x = (v, w), v = x_I. For a bottom gate i write X_i(v, w) = [A_i(v) + B_i(w) >= theta_i]
(A_i: the terms of S_i inside I). Put mu_i := sum_{t in S_i, t in I} min(0, a_{i,t}) = min_v A_i(v) and
C_i(w) := [B_i(w) >= theta_i - mu_i], Z_i := X_i - C_i.
Lemma E2. (a) C_i(w) = 1 iff X_i(v, w) = 1 for all v; hence C_i <= X_i, Z_i in {0,1} and Z_i = X_i XOR C_i.
(b) If X_i(., w) is constant, Z_i(., w) = 0. (c) If S_i misses I (untouched), Z_i = 0 everywhere.
(d) For circuit C_j with gate set G_j, touched set Touch_j := {i in G_j : S_i meets I} and R_j := |Touch_j|:
    sum_{i in G_j} X_i(v, w) = F_j(w) + c_j(v, w), F_j(w) := sum_{i in G_j} C_i(w) in {0..m_j},
    c_j(v, w) := sum_{i in Touch_j} Z_i(v, w) in {0..R_j}.
Proof. (a) X_i(., w) = 1 for all v iff min_v A_i(v) + B_i(w) >= theta_i. (b) constant 1: C_i = 1 = X_i; constant
0: C_i = 0 by (a). (c) X_i does not depend on v, so (b). (d) X_i = C_i + Z_i, and Z_i = 0 off Touch_j by (c). QED
Hence C_j(x) = s_j(F_j(w) + c_j(v, w)) with c_j <= R_j.

### 4.3 One polynomial per offset, and its error
Parameters (n >= n_*, L >= 2^46): kappa in {L^2, L^2 + 1} with n' := n - kappa even; N := 2^(n'/2);
w = (a, b) in {0,1}^(n'/2) x {0,1}^(n'/2); kk := the least even integer >= 3L + log2 L + 1 (so 16 <= kk <= 4L).
I from E1 applied to the supports of all bottom gates of all k circuits (Sig <= W_tot := sum_j W(C_j) <= 3 n^3/L^10),
so sum_j R_j <= kappa W_tot / n <= 4 n^2 / L^8.
For circuit j: list Touch_j as i_0, .., i_(R_j - 1); p_j := the least prime >= max(R_j, kk) (p_j <= 2 max(R_j, kk) <=
8 n^2 by Q6; trial division); Omega := prod_j F_{p_j}^kk; for f in {0..m_j} let phi_{j,f}(c) := s_j(f + c) (s_j := 0
above m_j) for c in {0..R_j}, and for rho_j in F_{p_j}^kk let P_{j,f,rho_j} := P^{phi_{j,f}}_{rho_j} of Lemma S
(p = p_j, R = R_j) in the variables z_{j,t} (t in F_{p_j}), where z_{j,t} := Z_{i_t} for t < R_j and z_{j,t} := 0
otherwise. For rho = (rho_1..rho_k) in Omega and an offset vector f = (f_1..f_k):
   Q_{rho,f} := htilde(P_{1,f_1,rho_1}, .., P_{k,f_k,rho_k}),  then substitute z_{j,t} = X_{i_t} + C_{i_t} (over F_2),
a multilinear F_2 polynomial in the ATOMS X_i(v, a, b), C_i(a, b) (i in Touch := union of the Touch_j; at most
na := 2 |Touch| atoms), of degree d <= sum_j deg P_j (htilde: the multilinear polynomial of h, each monomial a
product of distinct arguments; the substitution is linear).
Lemma 4.3w (error). For every x = (v, w), with F(w) := (F_1(w), .., F_k(w)) and the true atoms y(x):
Pr_{rho in Omega}[Q_{rho,F(w)}(y(x)) != h(C_1(x), .., C_k(x))] <= eta := sum_j J_j 2^(-kk-1) <= n^(-3).
Proof. At the true atoms z_j = (Z_{i_t}(x))_t padded with zeros has weight c_j(x) <= R_j (E2(d)). If rho_j is not in
Bad_{z_j} (Lemma S(ii)), P_{j,F_j(w),rho_j}(z_j) = phi_{j,F_j(w)}(c_j(x)) = s_j(F_j(w) + c_j(x)) = C_j(x). Union over
j <= 3: eta <= 3 L 2^(-kk-1) (J_j <= 1 + log_16(2 R_j/kk) <= L) <= 3 L 2^(-3L - log2 L - 2) <= 2^(-3L) <= n^(-3). QED
(No union bound over offsets or thresholds: the offset is fixed by w, and Bad_z does not depend on phi.)

### 4.4 The algorithm
 0. If m_j = 0, C_j is the constant s_j(0) (handled by the same steps: R_j = 0, offset range {0}, P constant).
    Compute I by E1, the sets Touch_j, the primes p_j, kk, K := floor(log2 |Lambda|) + 1 with Lambda := Omega x {0,1}^kappa.
 1. Buckets (S3) with B := max(na, 1) n: for each touched i and each v, the comparison X_i(v, a, b) =
    [alpha_{i,v}(a) >= beta_{i,v}(b)] (alpha = weights on a dot a; beta = theta_i - weights on v dot v - weights on b
    dot b); for each touched i the comparison C_i(a, b) = [alpha'_i(a) >= beta'_i(b)] (alpha' = weights on a dot a;
    beta' = theta_i - mu_i - weights on b dot b). Bucketed atoms ytilde := [sigma(b) < pi(a)].
 2. For each rho and each offset vector f in prod_j {0..m_j}: build Q_{rho,f} (Lemma S(iii), substitution,
    htilde); Phi_{rho,f} := multilinearisation of A_K(Qhat_{rho,f}) (S2) with coefficients in [0, 2^K); degree
    D' <= (2K - 1) d.
 3-5. For each f, run S4 with Phi_{rho,f} in place of Phi_rho and the atoms in place of the bottom gates (the
    atoms C_i have v-independent buckets): Vtilde_f(w) := (U V)[a, b] mod 2^K.
 6. For each column w compute F(w) directly (sum over all bottom gates of C_i(w)); output
    p' := sum_w Vtilde_{F(w)}(w) / (|Omega| 2^n).
Correctness. All bucketed atoms are Boolean, so by S2 Vtilde_f(w) = #{(rho, v) : Q_{rho,f}(ytilde(v, w)) = 1}
exactly (the count is < 2^K). Call (v, w) dirty if some touched atom's buckets collide. On clean (v, w) the bucketed
atoms are the true ones (S3(i)). Hence |p' - E_rho Pr_x[Q_{rho,F(w)}(y(x)) = 1]| <= Pr_(v,w)[dirty] <= na (2/B + 1/N)
(S3(ii), union over atoms, for each v) <= 2/n + n^2/N, and by Lemma 4.3w the expectation is within eta <= n^(-3) of
the target. Total error <= n^(-3) + 2/n + n^2 / 2^(n'/2) <= 3/n.

### 4.5 Degrees, sizes, time (n >= n_*, L >= 2^46; logs base 2)
 - kk R_j <= 4L * 4 n^2 / L^8, so sqrt(kk R_j) <= 4 n / L^3.5; Lemma S(i) (kk >= 16): deg P_j <= 420 n/L^3.5 + 504 L;
   d <= 1260 n / L^3.5 + 1512 L.
 - log2 |Omega| <= 3 kk log2(8 n^2) <= 12 L (2L + 3) <= 25 L^2; log2 |Lambda| <= 26 L^2 + 1; K <= 26 L^2 + 2 <= 27 L^2.
 - D' <= (2K - 1) d <= 54 L^2 d <= 68 040 n / L^1.5 + 81 648 L^3.
 - na <= 8 n^2 / L^8 <= n^2, B <= n^3 <= 2N, log2(na B + 1) <= 5L + 1 <= 6L.
 - Inner dimension r <= |Lambda| (na B + 1)^D', so log2 r <= 26 L^2 + 1 + 6L D' <= 26 L^2 + 1 + 408 240 n / L^0.5 +
   489 888 L^4. For L >= 2^46: 408 240 / 2^23 < 0.0487, and n >= 2^(L-1) makes the other terms negligible, so
   log2 r <= 0.0487 n + 10^6 L^4 < 0.086 (n - L^2 - 1) <= 0.086 n' = log2 N^0.172. Q2a applies; p* <= 2 r 2^K + 2 <= N^2.
 - Time: E1 and Step 0: poly(n). Step 6: 2^(n') W_tot poly(n, l_w). Step 1: 2^(n'/2 + kappa) poly(n, l_w).
   Step 2: Lemma S polynomials have log2 T_j <= deg P_j log2(p_j + 1) = O(n / L^2.5); every polynomial in the
   substitution and amplification is multilinear of degree <= D' in na atoms, so has <= (na + 1)^D' <= r <= N^0.172
   monomials; per (rho, f) at most poly(n) K products of cost poly(n) N^0.344; there are <= 2^(25 L^2) (n^3 + 1)^3
   pairs (rho, f): in all 2^(0.172 n' + 25 L^2) poly(n) < 2^(n') (N^0.344 = 2^(0.172 n')).
   Steps 3-5: per f, N^1.172 poly(n) + N^2 poly(log N) field operations on O(n)-bit numbers, times <= (n^3 + 1)^3
   offsets: 2^(n') poly(n).
 Total 2^(n - kappa) poly(n, l_w) <= 2^(n - L^2) poly(n, l_w). QED (T1w)
Where the exponent 10 comes from: degree sqrt(kk R) ~ L^1.5 sqrt(W/n) (kk ~ L, R ~ L^2 W/n), times the amplifier
K ~ L^2, times log(na B) ~ L, must be << n: W << n^3 / L^9; L^10 absorbs the constants for L >= 2^46. Any exponent
> 9 works with n_* adjusted. This matches the plan's [by hand] cap.

Remark 4.6 (Lemma S is not needed) [proved here; arithmetic by hand]. The counting polynomial of circuit j has as
inputs only the R_j <= 4 n^2 / L^8 touched residuals, so the number of coordinates is already about the weight cap,
and sp429's own Lemma 4.1 (a symmetric function as an XOR of at most R_j thresholds) and Lemma 4.2 (threshold
polynomials over p_j coordinates, degree <= 190 sqrt(kw p_j), failure <= (1 + log_16 p_j) 2^(-kw) per threshold
and point) can replace Lemma S: write phi_{j,f}(c) = phi_{j,f}(0) + sum_{t in J_phi} [c >= t] (|J_phi| <= R_j) and
union-bound over these thresholds at the true point (the offset is fixed by w). With kw := the least even integer
>= 5L + 4 (kw <= 6L): eta <= 3 (4 n^2 / L^8) L 2^(-kw) <= 12 n^2 2^(-5L-4) <= n^(-3). With p_j <= 8 n^2 / L^8:
degree <= 190 sqrt(6L * 8 n^2 / L^8) <= 1317 n / L^3.5 per circuit, d <= 3951 n / L^3.5; log2 |Omega| <=
3 kw (2L + 3) <= 37 L^2, K <= 39 L^2, D' <= 78 L^2 d <= 308 178 n / L^1.5, and log2 r <= 6L D' + O(L^4) <=
1 849 068 n / L^0.5 + O(L^4), which is < 0.0552 n for L >= 2^50 (1 849 068 / 2^25 < 0.0552). So T1w and T2w hold
with the same exponents (L^10, log^11) via sp429's Lemmas, with n_* raised to about L >= 2^50. The wire bound comes
from E1 + E2, which reduce the number of non-constant coordinates of each symmetric top to about kappa W / n per
column; Lemma S only improves the constants and removes the union bound.

Toy end-to-end (checks/e2e.py, e2e.out, run about 6 s; n = 10, kappa = 2, two random SYM o THR circuits
(W = 59..90), h = XOR, 4 trials x 2 Lemma-S variants; the amplifier and matrix product are left out, they are sp429's and unchanged):
assertions passed for E1 (touched 3-7 <= kappa W / n = 11.8-18.0), E2(a)-(d) on every column; |ideal - target| <=
Pr[some P_j wrong] and |estimate - ideal| <= Pr[dirty] in all 8 runs (e.g. "target=0.5977 ideal=0.5977 est=0.6025 |
Pwrong=0.0000 Pdirty=0.1201"; B = 8 buckets for N = 16 makes the dirty fraction large on purpose).

## 5. Properties of the class used by the transfer [proved here]
SW(m, W0) := simple-edge SYM o THR circuits on m inputs with W(C) <= W0.
P1 (syntactic class SWD, descriptions, evaluation). A description lists the bottom gates (each: its support as a
list of distinct input indices, one binary integer weight per listed input, a binary threshold) and the truth table
of the top function (length = number of bottom gates + 1), in a fixed self-delimiting encoding; W(e) := sum of
support sizes + number of bottom gates is read off syntactically. ld(m) := m^6; SWD(m) := strings of length exactly
ld(m) consisting of a well-formed description with W(e) <= m^3 followed by padding 10..0. No other normalisation is
needed: a description with no bottom gates is the constant s(0) and T1w accepts it (Step 0).
 (a) Membership in SWD(m) and W(e) are decidable in poly(m) time; there is a Boolean circuit U_m(e, x) of size
     poly(m), built in poly(m) time, computing E_e(x) for e in SWD(m) (iterated addition and comparison of at most
     m + 1 integers of poly(m) bits per gate, a sum of at most m^3 bits, a truth-table lookup).
 (b) There is m_1 (depending on Q3's b) such that for m >= m_1 every circuit in SW(m, m^3) computes E_e for some e in
     SWD(m) with W(e) <= W(C): keep supports and wiring, replace each LTF by an equivalent LTF on the same listed
     support with weights of at most b m log^2 m bits (Q3 applied to the LTF as a function of its <= m listed
     inputs; either reading of "log2 n" gives poly(m)). Length: at most m^3 gates, each O(m^2 log^2 m) bits, plus
     m^3 + 1 table bits: O(m^5 log^2 m) <= m^6.
P2 (projections). Fixing inputs of a circuit in SW(m, W0) to constants gives a circuit in SW(m', W0) on the other
inputs: drop the fixed inputs from the supports and move their contribution into the thresholds; W does not grow.
For descriptions, thresholds grow by O(log m) bits.
P3 (parity). For P subset of [N], x -> XOR_{t in P} x_t is computed with |P| bottom gates [x_t >= 1] and the parity
top: W = 2|P| <= 2N (P empty: no bottom gates, constant 0). It is in SW(N, N^3 / L^10) for N >= n_*.
P4 (length change). If Wf(m) <= m^3 / ceil(log2 m)^11 and N <= m <= 2N with ceil(log2 N) >= 8, then Wf(m) <=
8 N^3 / ceil(log2 N)^11 <= N^3 / ceil(log2 N)^10.

## 6. Proof of T2w [proved here: sp429 Section 6 (S5) with the class replaced]
sp429 Section 6 is used verbatim except for the following replacements; the class-independent parts (the succinct
PCP Q4b-d, Enc/Dec Q5c, the PCPP Q5a-b, the hierarchy Q7, the E^NP search Q4c, f) are untouched. Symbols follow
the plan's addendum: k is the number of circuits fed to T1w; s_P (not s) is the PCPP soundness; the PCP soundness is
beta; ld(m) (not beta(m)) is the description length; gamma := (1 - beta)(1 - s_P).
 Step 1 (unchanged): L is a unary language in NTIME[2^n] but not in NTIME[2^n / n^10] (Q7 with g(n) = 2^n,
   f(n) = 2^n / n^10); the succinct PCP verifier of Q4b with randomness N_x(n) := n + ceil(k0 log2 n), L_x := ceil(log2 N_x).
 Step 2: L_1 as in sp429 (bit i of the lexicographically first proof accepted with probability 1; output 0 if there
   is none or if i >= 2^n n^k0; 0 on other lengths); in E^NP (Q4c). If L_1 has circuits in SW(N_x, Wf(N_x)) for large
   n, then since Wf(N_x) <= N_x^3, P1(b) gives e in SWD(N_x) with E_e = L_1 at length N_x.
 Step 3, 4, 5 (unchanged, with TL(N_x) replaced by SWD(N_x)): A_e(x) := OR_{i=1}^q (E_e(C_n^(i)(x)) XOR S_n^(i)(x));
   D_e(z) := A_e(Dec(z)); the 3-query PCPP for D_e with constraints H_1..H_mu (mu = poly(n)), proof length lambda(n).
 Step 6: L_2 as in sp429 with E*_n := the lexicographically first e in SWD(N_x) with A_e = 1 on all of {0,1}^(N_x)
   (found with ld(N_x) = poly(n) SAT queries of size 2^O(n)); in E^NP. If L_2 has circuits in SW(l_2, Wf(l_2)), then
   (Wf(l_2) <= l_2^3, P1(b)) some tau in SWD(l_2) computes it with W(tau) <= Wf(l_2), and as N_x <= l_2 <= 2 N_x,
   P4 gives W(tau) <= N_x^3 / L_x^10.
 Step 7 (the nondeterministic algorithm on 1^n; uses no Wf): (a) guess e in {0,1}^(ld(N_x)), tau in {0,1}^(ld(l_2));
   reject unless e in SWD(N_x), tau in SWD(l_2) and the syntactic test W(tau) <= N_x^3 / L_x^10 passes. (b) build
   A_e, D_e, H_1..H_mu. (c) in each H_i replace each queried bit of Enc(x) by its parity circuit (P3, W <= 2 N_x) and
   each queried proof bit pi_j by tau_j := tau with its last c_2 ceil(log2 n) inputs fixed to j (P2: W(tau_j) <=
   W(tau) <= N_x^3 / L_x^10); G_i = h_i(D_{i,1}, D_{i,2}, D_{i,3}) with h_i an OR of literals. A guessed circuit
   without bottom gates is a constant function and goes through the same steps (T1w Step 0). (d) run T1w with k = 3
   on each G_i (all three circuits satisfy W <= N_x^3 / L_x^10; weights poly(n) bits), getting e_i; accept iff
   e_i >= 1 - gamma/2 for all i.
   Completeness: if 1^n in L, the branch (E*_n, the description of L_2's circuit) passes (a); every G_i is 1
   everywhere, so e_i >= 1 - 3/N_x >= 1 - gamma/2. Soundness: if 1^n not in L, for every guess passing (a),
   E_{x,i}[G_i(x)] <= beta + (1 - beta) s_P = 1 - gamma, some i* has Pr[G_i*] <= 1 - gamma and e_i* <= 1 - gamma +
   3/N_x < 1 - gamma/2. Time: poly(n) + mu 2^(N_x - L_x^2) poly(n) <= 2^n / n^10 for large n (as in sp429: 2^(N_x) <=
   2 n^k0 2^n and L_x^2 >= (c3 + 10) log2 n eventually); small n from a table.
 Hence L is in NTIME[2^n / n^10], a contradiction; so L_1 or L_2 lacks such circuits for infinitely many lengths.
 QED (T2w). Nag's unrefereed TR26-167 claims a stronger (almost-everywhere, correlation, log^10) statement.

## 7. Sanity checks
(a) Parity has SYM o THR circuits with 2n wires (P3), far below the cap; T1w accepts them (for parity, the touched
    gates are the kappa gates [x_t >= 1] with t in I: R = kappa <= kappa W/n = 2 kappa). The transfer uses exactly
    this form.
(b) Upper bounds: every f on n inputs is an OR of at most 2^n exact-match LTFs, a SYM o THR circuit with at most
    (n + 1) 2^n wires; Kane-Williams note Andreev's function (in P, hence in E^NP) has depth-two threshold circuits of
    o(n^3) gates [quoted: KW abstract "computable by uniform depth-two circuits of o(n^3) linear threshold gates"],
    i.e. o(n^4) wires. No known upper bound puts every E^NP language below n^3 / polylog wires; T2w (n^3 / log^11,
    i.o., one of two specific languages) contradicts none of these. Counting: SYM o THR circuits with <= n^3 wires
    and poly(n)-bit weights number 2^poly(n) < 2^(2^n), so lower bounds of this size are not excluded by counting.
(c) Below n^2.5 wires. T2w restricted to Wf(m) <= m^2.5 says less than Kane-Williams in two respects (E^NP instead
    of P; worst case instead of average case) and is about a different top gate: KW Theorem 1.1 has an LTF top
    gate and Theorem 1.3 a MAJ o LTF o LTF circuit; a symmetric top over G bottom gates becomes MAJ o LTF o LTF only
    with about G^2 extra wires (s(N) = [s(0) + sum_{t in J_s} +-[N >= t] >= 1]). Two lower bounds cannot contradict
    each other; the check is that nothing here claims an UPPER bound, and that the parameter regime (n^2.5 < W <=
    n^3 / L^10) lies above KW's and below the o(n^4)-wire upper bound of (b). Consistent.
(d) Comparison with CTW (unrefereed or STOC 2026): n^(2.5-eps) GATES for SYM o THR. T2w gives only n^2 / polylog
    gates (W >= G), so it is not stronger in the gate measure; in the wire measure it is above CTW's n^(2.5-eps).
(e) Nag (unrefereed): stronger in every parameter, and implies T2w's "in particular" form (box at the top). T2w
    adds no new lower bound if Nag's paper is correct; it is an independent derivation of a weaker form, sharing
    all of Nag's algorithmic ideas.
(f) Majority versus other symmetric tops. IP2(x, y) = XOR_{t <= n} (x_t AND y_t) on 2n inputs has a simple-edge
    SYM o THR circuit with n bottom gates [x_t + y_t >= 2] (2 wires each) and a parity top (n wires): 3n wires.
    With a majority top (or a single count threshold, Section 1 item 3) it needs 2^Omega(n) gates (Nisan, quoted
    via Kane-Williams). So the class is far stronger with non-majority tops, and T2w says something new (relative to
    refereed work) only there; for majority tops it is subsumed by a 1994 bound for a function in P.

## 8. Not checked at source / open gaps / measured time
- [assumed] Bertrand's postulate (Q6); the unary nondeterministic time hierarchy (Q7), as in sp429.
- Imports from sp429 (S1-S5) are AI-proved and AI-reviewed (sp429 REVIEW.md and an independent review per the
  coordinator), not refereed; sp429's own imports (Q2a Coppersmith via Williams 2014, Q3, BW24, CW19) keep the
  status listed in sp429 Section 8 (Coppersmith's Appendix A not checked; BW24's succinct PCP imported as stated;
  CW19 Lemmas 24 and 26 statements only).
- Kabanets-Kane-Lu 2017 not read (ECCC down); its wire bound is quoted secondhand (G1 item 3).
- Nisan 1994 not read; quoted through Kane-Williams's history paragraph (Section 1 item 3).
- CTW's STOC 2026 publication: from Nag's revision note only.
- Schmidt-Siegel-Srinivasan 1995 not looked up (Lemma T is proved here instead).
- Review: version 1 had one independent AI review (Opus, xhigh): no blocking error; it reran e2e.py, lemS.py and
  degtable.py with identical output. Its six points are applied in this version 2 (G1 item 3 corrected with
  Nisan 1994 and the claim restricted; Remark 4.6; simpler E1; credit and Nag-implies-T2w; unverified remarks on
  later Nag claims removed; header). Version 2 itself is not re-reviewed. The toy checks are checks, not proofs.
- n_* is astronomically large (L >= 2^46 plus Coppersmith's unquantified N).
- Measured executor time (command clocks and file times, UTC): start 19:48:20; G1 done about 19:57; Lemma S
  checks 20:00:48 (lemS.out) to 20:02:45 (monocheck.out); end-to-end check 20:03:40 (run about 6 s); PROOF.md first
  version 20:09; corrections 20:10-20:11 (see PROGRESS.md; two hand-typed times there were wrong and are corrected).
  Version 2 (review fixes): 20:23:02 to 20:24:55.
