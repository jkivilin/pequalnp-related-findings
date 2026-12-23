> Correction 2026-12-23: the E^NP lower bound (T2/T2′) is implied by Viola ECCC TR20-015 Cor. 7 at least for small bottom-size exponents; see DONE.md. Novelty statements below are withdrawn.

# SP453 PROOF: one arbitrary-weight threshold gate of fan-in up to n^(2-delta) over AC0[parity] (ASSEMBLES KNOWN TOOLS)

2026-12-22/23, version 3 (v1, v2 kept as PROOF-v1.md, PROOF-v2.md). AI-generated (Fable planner, Claude Opus 5.5 executor), AI-reviewed
(planner + independent), not refereed. Assembles known tools: sp435's gate lemma (Lemmas 4.A-4.D, AI-reviewed) with
Razborov-Smolensky approximation of AC0[parity] using small-bias seeds, sp429's modulus amplification and batch
evaluation, and sp429's transfer (Bathie-Williams / Chen-Williams). No new technique. E^NP only; cannot reach NP by this
method (sp442). It does not touch Chen-Ren's open problem 4 itself (THR o ACC0 with unbounded polynomial top fan-in).

Labels: [proved here] = argued in this file; [quoted: src, place] = imported verbatim; [assumed] = used without a source
statement that covers it exactly; [not re-read] = reported by the independent review, not checked at source here, used
only in scoping remarks, never as a premise of T1/T2; [checked by script] = toy numerical check, not a proof.
Notation: n inputs, L := ceil(log2 n), logs base 2. LTF = [sum_i w_i e_i >= theta], integer weights and threshold in binary.

## 0. Results

AC0[parity] circuit [definition]: leaves are the inputs x_i and the constants 0, 1; gates AND, OR, XOR of unbounded
fan-in and NOT. Size := number of gates + number of wires (so every fan-in is <= size). AND/OR-depth := the largest
number of AND/OR gates on a path to the output (XOR and NOT not counted; so a circuit of ordinary depth d has AND/OR-depth
<= d, and every statement below covers ordinary depth d).
Class TA[M, s, d] [definition]: one LTF with at most M wires (counted with multiplicity), wire i from its own AC0[parity]
circuit C_i of size <= s and AND/OR-depth <= d on the n inputs. Class TTA[M, F, s, d]: one top LTF with at most M wires
from middle LTFs, each with at most F wires, each wire from its own AC0[parity] circuit as above.

**T1 (algorithm) [proved here, Section 3].** For every delta in (0, 1) and integer d >= 1 put sigma := delta/(16 d).
There is n_0(delta, d) such that for n >= n_0 there is a deterministic algorithm that, given k in {1, 2, 3}, the truth
table of h: {0,1}^k -> {0,1}, and circuits C_1, ..., C_k on n inputs with C_j in TA[M_j, s, d],
        M_j <= n^(2 - delta),   log2 s <= n^sigma,
weights and thresholds of bit length <= W, 1 <= W <= 2^(L^2), outputs p' with |p' - Pr_x[h(C_1(x),..,C_k(x)) = 1]| <= 1/n
in time 2^(n - n^(delta/16)) * poly(n, W). (CAPP with additive error, not SAT.)
**T1' [proved here, Section 3.E].** The same for C_j in TTA[M_j, F_j, s, d] with M_j F_j <= n^(2 - delta).

**T2 (lower bound) [proved here, Section 4].** For every delta in (0, 1) and integer d >= 1 put eps := delta/(64 d).
There are two languages L1 (independent of delta, d) and L2^(delta,d) in E^NP such that for every M: N -> N_{>=1} with
M(m) <= m^(2-delta) for all large m, one of them has, for infinitely many m, no circuit in TA[M(m), 2^(m^eps), d] on m
inputs. M need not be computable. **T2'**: the same for TTA[M(m), F(m), 2^(m^eps), d] with M(m) F(m) <= m^(2-delta).

Range in which this may be new [scoping; Section 5 for the reasons]: arbitrary-weight tops with
        n^(2/3) < M <= n^(2 - delta).
Below about n^(2/3) a Chen-Lyu-type correlation argument may already give the statement (for bottoms that are F_2
polynomials of degree n^(o(1)) it does; for depth-d AC0[parity] bottoms the by-hand estimate of GATE.md reaches only
about n^(2/(3+2d)); the band between is NOT claimed as new). Above about n (Section 5(c)) no correlation bound against a
class containing parities can give it via the discriminator lemma. Tops of small total weight are not new: a top of total
absolute weight A over circuits of size s is a symmetric gate of A wires, i.e. SYM o ACC0 of size about A s, which falls
in the framework of ACW16 Thm 7.2 (Beigel-Tarui) and Williams 2014 Thm 1.1 for A s up to 2^(n^(o(1))) (Section 1); this
covers majority-type tops and, by J6, all tops with M <= n^(o(1)). M <= n^(eps') is also covered by ACW16 Corollary 1.1
(Section 1) when the bottoms have size <= 2^(n^(eps')) (eps' = eps'(d) from that corollary may be below delta/(64 d)), and
M <= polylog(n) for NQP with quasi-polynomial ACC0 o THR bottoms by Chen-Lu-Lyu-Oliveira Corollary 4(1).
NOT claimed: SAT; almost-everywhere or average case; M >= n^2; polylog instead of n^delta loss; ACC0 with other moduli
(the route needs an F_2 probabilistic polynomial for every bottom gate, and Section 3.A gives one only for AND, OR, XOR,
NOT); NP.

## 1. Gates
G1 (literature; planner ran (a), (b) in GATE.md; executor's (c) check about 5 min, 22:24-22:29 UTC, 4 web searches, 1 page
read). Not killed. Chen-Lyu (ECCC TR21-003, archived copy in papers/tr21-003/, text layer) [quoted: Chen-Lyu]:
 - Thm 1.2, pdf p. 2 (text l.238-240): "For any function d(n) : N -> N, if there is a function f in E^NP such that
   corr(f_n, d(n)) <= 2^(-d(n)) for infinitely many n in N, then there is a function g in E^NP that does not admit depth-3
   AC0-circuits of size at most 2^(o(d(n)))."
 - Thm 1.3, pdf p. 3 (l.260-262): "For every beta in (0, 1), there is an E^NP function f such that, for every sufficiently
   large n, it holds that corr(f, n^beta / log n) <= exp(-Omega(n^((2/3)(1 - beta))))."
 - Thm A.3, pdf p. 59 (l.3629-3631): "For every n, tau in N_{>=1} such that tau >= log n, every AC0_3-circuit C : {0,1}^n ->
   {0,1} of size at most 2^tau and with bottom fan-in at most tau can be 1/2 + 2^(-O(tau))-approximated by F_2-polynomials
   of degree tau." Its proof writes C as "a MAJ o XOR o AND-circuit D with top gate fan-in bounded by 2^(O(tau)) and bottom
   fan-in bounded by tau" (l.3633-3634): a majority top of fan-in 2^(O(tau)) over degree-tau polynomials; Lemma A.5
   (l.3697-3700) removes the bottom fan-in restriction.
 - p. 3 (l.249): "Currently, the best known depth-3 AC0-circuits lower bound is 2^(Omega(sqrt n)) [Has89]."
 Nearby results, read at the places given (copies: rev453/dl_cllo, rev427/dl_acw16, ex429/dl_wil14 in the scratchpad;
 Chen-Ren in side-project435_workdir/papers/tr20-010; all text layers) [quoted]:
 - Chen-Lu-Lyu-Oliveira (CLLO), ICALP 2021, LIPIcs 51, p. 51:8 (l.468-473): "we say that a function f admits a
   LTF_s o C-circuit of size S if there is a circuit D in SUM_inf o C such that the following hold: (1) f(x) = 1 if and
   only if D(x) >= 0; (2) |D(x)| in (1/s, s) for every x in {0,1}^n; (3) the total size of the C-subcircuits of D is at
   most S." Corollary 4(1), p. 51:9 (l.510-514): "For every constant k > 0, NQP does not admit LTF_{2^(log^k n)} o ACC0 o
   THR-circuits of size 2^(log^k n)." Arbitrary weights, but margin ratio below 2^(2 log^k n). Every LTF on M inputs has
   integer weights of O(M log M) bits (J6), so this covers all tops with M <= polylog(n) for quasi-polynomial ACC0 o THR
   bottoms (for NQP); integer LTFs can need
   margin ratio 2^(Theta(M log M)) [not re-read], so it does not reach arbitrary tops with larger M.
 - ACW16 Theorem 7.2, pdf p. 20 (l.1242-1247): "Every SYM o ACC circuit of size s can be simulated by a SYM o AND circuit
   of 2^((log s)^c') size for some constant c' depending only on the depth d and MOD_m gates of the ACC part." Williams
   2014 Theorem 1.1, arXiv v1 p. 2 (l.106-107): "Given a SYM o ACC o THR circuit with n inputs and 2^(n^o(1)) size, we can
   produce its outputs on all 2^n inputs in 2^n * poly(n) time." A top of total absolute weight A is a SYM gate of A wires
   (wire i repeated |w_i| times, negated if w_i < 0), so tops with A s <= 2^(n^(o(1))) are absorbed by this framework;
   by J6 this includes every top with M <= n^(o(1)). (The resulting lower-bound statement for TA is not quoted here.)
 - ACW16 Corollary 1.1, pdf p. 4 (l.272-275): "For every d > 0, m > 1, and delta in (0, 1), there is an eps > 0 such that
   the class E^NP does not have non-uniform circuits in AC0[d, m] o LTF o LTF[2^(n^eps), 2^(n^eps), n^(2-delta)]." With
   trivial LTF layers (bottom [x_i >= 1], middle [y >= 1]): first collapse every maximal block of XOR/NOT gates of a
   bottom circuit into one affine form over F_2 of AND/OR outputs and inputs (at most s such forms of at most s terms:
   size <= s^2, ordinary depth O(d)); then NOT = MOD_2 of one wire, XOR = NOT o MOD_2, and the top LTF written as a DNF
   of <= 2^M terms: TA[M, s, d] is in AC0[O(d), 2] of size O(2^M (M + 1) + M s^2); so Corollary 1.1
   covers M <= n^(eps') with s <= 2^(n^(eps')) for some eps' = eps'(d) > 0: E^NP, worst case, the same type as T2.
 - Chen-Ren (ECCC TR20-010), Section 8, p. 44 (l.2601-2604, 2611-2613): "4. Since we have proved lower bounds for
   MAJ o ACC0, the natural next step would be to prove lower bounds for THR o ACC0. Can we formulate any algorithmic
   approach to prove such a lower bound? That is, are there certain non-trivial circuit-analysis algorithms for C which
   would imply THR o C lower bounds?" and "5. Is THR contained in MAJ o ACC0? (Or even MAJ o Sum o ACC0?) We don't have
   an inclination on the answer. But if it is contained in MAJ o ACC0, it would immediately imply super-polynomial lower
   bounds for THR o THR." T1/T2 are a special case (fan-in <= n^(2-delta), AC0[parity] bottoms); problem 4 remains open.
 - Vyas-Williams (exact-majority and sparse symmetric tops over ACC0 o THR from #SAT algorithms): abstract level only
   (GATE.md); not an arbitrary-weight LTF top.
 Conclusion: nothing found that implies T2 for M above n^(eps'); the stated lower end n^(2/3) is conservative; the
 search was not exhaustive (ECCC down; web.archive.org refused by the fetch tool and not routed around). Sign-rank
 results (plan G1(c)) were not re-read and are not used.
G2 (bottom error): does not fire. Lemma 3.A gives per-gate error <= 2^(1-tau) with tau = ceil(n^sigma) + 8L, a seed of
 <= 6 n^sigma bits and degree tau^d <= 2^d n^(delta/16); summed over all <= 3 n^2 s gates this is <= 6/n^6, far below
 1/(4 n M). Seed and degree are n^(Theta(sigma)), not n^(o(1)); sigma is tied to delta/d, which is the plan's Route
 step 1 ("tau about n^eps'"). No reduction of s to quasi-polynomial is needed for T1. For T2 the binding constraint on
 eps is T1's hypothesis log2 s <= N_x^(delta/(32 d)) for the guessed circuits, whose bottoms have size up to
 2^(2 N_x^eps) after the length change (Section 4, Step 7(c)-(d)): it needs eps < delta/(32 d). The PCPP overhead
 2^(O(n^eps)) against T1's saving 2^(N_x^(delta/32)) needs only eps < delta/32. Hence eps := delta/(64 d).
G3 (toy): passed, Section 6.

## 2. Imports
From sp435 PROOF.md v3 (side-project435_workdir/PROOF.md; Lemmas 4.A-4.D AI-reviewed twice, not refereed; 4.B-4.D text
identical to v1, 4.A changed only by one proof line) [quoted: sp435]:
 J1 (sp435 Section 4.B, A1 there): GF(2^l) := F_2[X]/(pi) with pi irreducible of degree l, bin the coefficient vector;
    "For (alpha, beta) in GF(2^l)^2 and N >= 1 let sigma(alpha, beta) in {0,1}^N have entries sigma_j :=
    <bin(alpha^j), bin(beta)> (j = 0..N-1; inner product over F_2)." Lemma 4.B(ii): "Let N = tau R and split sigma into
    tau consecutive blocks sigma_1, ..., sigma_tau of length R. For every nonzero v in F_2^R:
    Pr_{alpha,beta}[<sigma_s, v> = 0 for all s] <= 2^(-tau) + (N-1)/2^l."
 J2 (sp435 Section 4.D, setup and Lemma 4.D, v3 l.241-261): for an LTF lam of fan-in f with |w_i| < 2^W, "ell >= 1, a
    prime p >= f (2^ell - 1), kw >= 2 even, tau >= 1, l >= 1, and a length R* >= R'" the polynomial
    Lam_{rho,alpha,beta}(e) (rho in F_p^kw, (alpha, beta) in GF(2^l)^2) satisfies: "Lemma 4.D. (i) deg Lam <= (tau + 2)
    2^(t-1) * 190 sqrt(kw p). (ii) For every e in {0,1}^f: Lam_{rho,alpha,beta}(e) = lam(e) unless one of the following
    events occurs: the "threshold events" P^{p,t'}_rho(z_k(e), 0...) != [|z_k(e)| >= t'] (k < m, 1 <= t' <= m_k), each of
    probability <= (1 + log_16 p) 2^(-kw) over rho (I2(ii)), or one of the R' "carry events" of Lemma 4.C(ii) at the
    point Y(e), each of probability <= 2^(-tau) + (tau R* - 1)/2^l over (alpha, beta). Every event depends only on the
    true point z_k(e) or Y(e) and one seed." The constant cases: "If theta' <= 0 then lam is the constant 1, if
    theta' > sum_i a_i the constant 0; its polynomial is that constant and it has no events."
    Quantities from Lemma 4.A (v3 l.168-176): m := ceil(W/ell); t := least t >= 1 with 2^((t-1) ell) >= f; m_k <= f (2^ell
    - 1); R' := (m + t) ell + t; Remarks: "If ell := max(1, ceil(gamma log2 f)) ... then 2^ell <= 2 f^gamma ... and
    t <= 1 + ceil(1/gamma)." The construction (Lam is built from the polynomials P^{p,t'}_rho of J3 substituted into the
    carry-save/carry-lookahead polynomial Gamma_s of Lemma 4.C) is used for the running time in Section 3.D.
From sp429 PROOF.md v3 (pathfinding/sp429/PROOF.md; AI-reviewed, not refereed) [quoted: sp429]:
 J3 (Lemma 4.2, Section 4.1): "(i) deg P^{p,t}_rho <= 190 sqrt(kw p) for every rho; ... (iii) given (p, kw, t, rho), the
    monomial list of P^{p,t}_rho is computed in time poly(p) * T^2, where T := sum_{i <= 190 sqrt(kw p)} C(p, i) <=
    (p + 1)^(190 sqrt(kw p))." (Its (ii) enters through J2.)
 J4 (Lemma 4.4, Section 4.3): "For K >= 1 let T_K(X) = sum_{j=0}^{K-1} C(K-1+j, j) X^j and A_K(X) = 1 - (1-X)^K T_K(X) in
    Z[X] (degree <= 2K - 1). For every integer a: A_K(a) = 0 mod 2^K if a is even and A_K(a) = 1 mod 2^K if a is odd."
 J5 (Q2a, Williams 2014 Lemma 2.3, pdf p. 7, as quoted in sp429 Section 3): "For all sufficiently large N, and alpha <=
    .172, multiplication of an N x N^alpha matrix with an N^alpha x N matrix can be done in N^2 * poly(log N) arithmetic
    operations, over any field with O(2^poly(log N)) elements."
 J6 (Q3, Williams 2014 Section 2, pdf p. 6, as quoted in sp429): "(Every THR function is equivalent to one with weights of
    bit-complexity at most bn log2 n.)"
 J7 (Section 6, proof of T2, Steps 1-7, with its imports Q4 (BW24), Q5 (CW19 Lemmas 24, 26), Q7): re-instantiated in
    Section 4 below; the changes are listed there. Q5b as quoted in sp429: "a PCP of proximity system for Circuit-Eval
    with proximity delta, soundness s, random bits r = O(log n), and query complexity q = 3 ... (2) Given the pair (C, w)
    in Circuit-Eval, we can construct a proof pi in poly(|C| + |w|) time that makes V(C) accept with probability 1."
 J8 (verifier running time, used in Section 4 Step 7(b)). Ben-Sasson, Goldreich, Harsha, Sudan, Vadhan, "Robust PCPs of
    Proximity, Shorter PCPs and Applications to Coding" (BGHSV; January 2006 version, copy rev453/dl_bghsv, text layer):
    Definition 2.1, p. 10 (l.545-547): "A verifier is a probabilistic polynomial-time algorithm V that, on an input x of
    length n, tosses r = r(n) random coins R and generates a sequence of q = q(n) queries I = (i_1, ..., i_q) and a circuit
    D : {0,1}^q -> {0,1} of size at most d(n)." Theorem 3.3, p. 23 (l.1203-1209): "For every parameters n, t in N such
    that 3 <= t <= 2 log log n / log log log n there exists a PCP of proximity for Circuit Value (for circuits of size n)
    with the following parameters - randomness complexity log2 n + A_t(n), where A_t(n) := O(t + (log n)^(1/t)) log log n
    + O((log n)^(2/t)) - query complexity O(1), - perfect completeness, ..." CW19 (copy rev427/dl_cw19): "Lemma 22
    (Theorem 3.3 in [11])" (19:15, l.819-822; [11] is BGHSV per CW19's reference list, l.2078), and the proof of Lemma 24 (Appendix A,
    l.2234-2242) adds per random string only a constant-size gadget: "P_R can be computed by a circuit D_R of O_q(1) size;
    therefore P_R can computed in size S for a universal constant S only depending on q." So the verifier of Lemma 24 runs
    in time polynomial in its instance.
 [assumed] A1 (irreducible polynomials of every degree over F_2; found by trial division in time 2^(O(l))), Bertrand's
    postulate (sp429 Q6), the unary nondeterministic time hierarchy (sp429 Q7): inherited.
ACW16 Lemma 7.1 is not used anywhere in this file.

## 3. Proof of T1 [proved here unless a line says otherwise]

### 3.A Bottom circuits: Razborov-Smolensky with one small-bias seed [proved here, using J1]
Let C be an AC0[parity] circuit, N* >= every fan-in, tau, l >= 1, and s_1, ..., s_tau the tau blocks (length N*) of
sigma(alpha, beta) in {0,1}^(tau N*). Define F_2 polynomials P_g in x, gate by gate in topological order, for a gate g with
input polynomials P_1, ..., P_N (N <= N*; leaves: x_i, 0, 1):
  NOT: 1 + P_1;  XOR: P_1 + ... + P_N;  OR: 1 + prod_{q<=tau} (1 + sum_{i<=N} s_{q,i} P_i);
  AND: prod_{q<=tau} (1 + sum_{i<=N} s_{q,i} (1 + P_i)),
all multilinearised over Boolean x. For x in {0,1}^n and an OR (AND) gate g let v_g(x) in F_2^(N*) be the vector of the
TRUE values of g's inputs at x (their complements), padded with zeros; the event E_g(x) := [v_g(x) != 0 and
<s_q, v_g(x)> = 0 for all q <= tau].
Lemma 3.A. (i) deg P_C <= tau^(AND/OR-depth of C). (ii) For every x: P_C(x) = C(x) unless some E_g(x) occurs (g an AND/OR
gate of C); each E_g(x) has probability <= 2^(-tau) + (tau N* - 1)/2^l over (alpha, beta).
Proof. (i) Induction: leaves have degree <= 1, NOT and XOR keep the maximum input degree, and each of the tau factors
of an OR/AND gate has degree <= the maximum input degree; multilinearisation does not raise degree. (ii) Off all events,
induction in topological order: the inputs of g evaluate to their true values. OR: if v_g = 0 every factor is 1 and
P_g = 0 = OR; if v_g != 0, some <s_q, v_g> = 1 (no E_g), that factor is 0, so P_g = 1. AND: the factors are
1 + <s_q, v_g> with v_g the complement vector; v_g = 0 (all inputs 1) gives 1 = AND, otherwise some factor is 0 = AND.
NOT, XOR are exact. The probability: J1 with R := N*, v := v_g(x) != 0. QED
One seed serves all gates of all bottom circuits: only fixed points enter the union bound below.

### 3.B The polynomial for h(C_1, ..., C_k) and its error [proved here, using J2]
Parameters (n large). gamma := delta/8; top gate of C_j: fan-in bound m := M_j, ell_j := max(1, ceil(gamma log2 M_j)),
p_j := least prime >= M_j (2^ell_j - 1) (<= 2 M_j (2^ell_j - 1) < 4 M_j^(1+gamma) <= 4 n^2 by Bertrand); kw := least even
integer >= L^2 + 8L + log2 L + 1; tau' := L^2 + 8L + 1; R*_j := R'_j of that gate; l' := least integer with
2^(l') >= tau' R*_max 2^(L^2 + 8L + 1). Bottom: tau := ceil(n^sigma) + 8L, N* := s, l := tau + ceil(n^sigma) + ceil(log2 tau)
(so tau N* 2^tau <= 2^l). Seed omega = ((alpha, beta), (rho'_j, alpha'_j, beta'_j)_{j<=k}) in
        Omega := GF(2^l)^2 x prod_{j<=k} (F_{p_j}^kw x GF(2^(l'))^2).
Top_j(x) := Lam^(j)_{rho'_j, alpha'_j, beta'_j}(P_{C_{j,1}}(x), ..., P_{C_{j,M'_j}}(x)) (J2 with (ell_j, p_j, kw, tau', l',
R*_j); multilinearised in x), Q_omega(x) := htilde(Top_1(x), ..., Top_k(x)), htilde the multilinear F_2 polynomial of h.
J2 applies: a wire vector of length f <= M_j has m_k <= f (2^ell_j - 1) <= p_j.
Lemma 3.B. For every x: Pr_omega[Q_omega(x) != h(C_1(x), ..., C_k(x))] <= eta <= 1/n.
Proof. Fix x. Events: (a) E_g(x) for every AND/OR gate of every bottom circuit: at most 3 n^2 s events (k <= 3,
M'_j <= n^2 circuits of <= s gates), each <= 2^(-tau) + (tau s - 1)/2^l <= 2^(1-tau) <= 2 s^(-1) n^(-8) (log2 s <=
n^sigma); total <= 6/n^6. (b) The events of J2(ii) for the top gate of C_j at its TRUE wire vector e_j(x) :=
(C_{j,i}(x))_i: threshold events, at most sum_k m_k <= m_W f 2^ell <= W * n^2 * 2 n^2 = 2 W n^4 (m_W = ceil(W/ell) <= W,
2^ell <= 2 M_j^gamma <= 2 n^2), each <= (1 + log_16 p_j) 2^(-kw) <= (L + 1) 2^(-kw) <= 2^(-(L^2 + 8L)); carry events,
R'_j <= (W + 2 + 8/delta)(2L + 1) + 2 + 8/delta <= W n of them (t <= 1 + ceil(1/gamma) <= 2 + 8/delta), each <=
2^(-tau') + (tau' R*_j - 1)/2^(l') <= 2^(-(L^2 + 8L)). So (b) gives at most 3 * 3 W n^4 * 2^(-(L^2+8L)) <= 9 n^4 2^(-8L)
<= 9/n^4 (W <= 2^(L^2)). Off all events: every P_{C_{j,i}}(x) = C_{j,i}(x) (Lemma 3.A(ii)), so Lam^(j) is evaluated
at e_j(x) and equals the top LTF there (J2(ii)), i.e. Top_j(x) = C_j(x), and Q_omega(x) = h(C(x)). Union bound:
eta <= 6/n^6 + 9/n^4 <= 1/n. QED
Degree. Lemma 3.A(i): deg P <= tau^d <= (2 n^sigma)^d = 2^d n^(delta/16) (n large). J2(i) with tau' + 2 <= 2L^2, kw <= 2L^2,
2^(t-1) <= 2^(1 + 8/delta), p_j < 4 M_j^(1+gamma): deg_e Lam^(j) <= c_delta L^3 M_j^((1+gamma)/2),
c_delta := 760 sqrt(2) 2^(1 + 8/delta) (the same constant as sp435's Section 4.E, re-derived here). Substitution
multiplies degrees and htilde adds at most k = 3 of them:
   d_Q := deg Q_omega <= 3 c_delta L^3 n^((2-delta)(1+delta/8)/2) 2^d n^(delta/16) <= 3 * 2^d c_delta L^3 n^(1 - 5 delta/16),
using (2-delta)(1+delta/8)/2 = 1 - 3delta/8 - delta^2/16.
Seed length: kw log2 p_j <= 2L^2 (2L + 2) <= 5L^3; l' <= L^2 + 8L + 2 + log2 tau' + log2 R*_max <= 3L^2 (R* <= W n <=
2^(L^2) n); l <= 2 n^sigma + 8L + 2 + log2 tau <= 3 n^sigma. So log2 |Omega| <= 6 n^sigma + 3(5L^3 + 6L^2) <= 7 n^sigma.

### 3.C Remark on what is new compared with sp435
Bottoms are AC0[parity] instead of LTFs, so the polynomial lives directly in x: there is no bucketing (sp429 Lemma 4.5 is
not used) and no dirty-point error; the price is the bottom degree tau^d = n^(Theta(sigma d)) and a seed of
O(n^sigma) bits, both paid for by choosing sigma = delta/(16 d).

### 3.D The algorithm [proved here, using J3-J5, Bertrand]
kappa in {ceil(n^(delta/16)), ceil(n^(delta/16)) + 1} with n' := n - kappa even; N := 2^(n'/2); x = (v, a, b), v in {0,1}^kappa,
a, b in {0,1}^(n'/2); Lambda := Omega x {0,1}^kappa; K := floor(log2 |Lambda|) + 1 (2^K > |Lambda|).
 1. For every omega: build Q_omega as a monomial list over F_2 in x (Section 3.A in topological order for every bottom
    circuit; then, per top gate, the J3 polynomials P^{p,t'}_rho' in the wire variables, each monomial replaced by the
    product of the corresponding u_i(x) = P_{C_{j,i}}(x) or 1 + P_{C_{j,i}}(x); the bits Yhat as sums; Gamma_s of sp435
    Lemma 4.C on them; then htilde). Read the coefficients as 0/1 integers (Qhat_omega) and compute Phi_omega :=
    multilinearisation of A_K(Qhat_omega), coefficients reduced into [0, 2^K). On Boolean x, Qhat_omega(x) = Q_omega(x)
    mod 2, so Phi_omega(x) = [Q_omega(x) = 1] mod 2^K (J4). deg Phi_omega <= D := (2K - 1) d_Q.
 2. For every lambda = (omega, v): substitute v, giving a multilinear integer polynomial in the n' variables (a, b), with
    coefficients c_{lambda,T} reduced into [0, 2^K); write each monomial as T = T_a u T_b. Matrices
    U[a, (lambda, T)] := c_{lambda,T} prod_{i in T_a} a_i and V[(lambda, T), b] := prod_{i in T_b} b_i; inner dimension
    r <= |Lambda| sum_{i<=D} C(n', i) <= |Lambda| (n' + 1)^D.
 3. Compute U V over F_{p*}, p* a prime with r 2^K < p* <= 2 r 2^K + 2 (Bertrand; trial division), by J5 with zero
    padding to inner dimension floor(N^0.172) (needs r <= N^0.172, checked below; p* <= N^2 is an allowed field size).
 4. Vtilde(a, b) := (U V)[a, b] mod 2^K; output p' := sum_{a,b} Vtilde(a, b) / (|Omega| 2^n).
Correctness. Each entry (U V)[a, b] = sum_lambda Phi_omega(v, a, b) is an integer in [0, r 2^K) (r terms, each a
coefficient in [0, 2^K) times 0 or 1), so it is recovered exactly from F_{p*}; mod 2^K it equals #{lambda : Q_omega(v, a, b)
= 1} < |Lambda| < 2^K. Hence p' = E_omega Pr_x[Q_omega(x) = 1], and |p' - Pr_x[h(C(x)) = 1]| <= eta <= 1/n (Lemma 3.B,
averaged over x).
Sizes (n >= n_0(delta, d)). sigma <= delta/16, so K <= 7 n^sigma + kappa + 2 <= 9 n^(delta/16) and
  D <= 2 K d_Q <= 54 * 2^d c_delta L^3 n^(1 - delta/4);
  log2 r <= log2 |Lambda| + D log2(n' + 1) <= 9 n^(delta/16) + 54 * 2^d c_delta L^3 (L + 1) n^(1 - delta/4) < 0.086 n'.
  So step 3 applies. (n_0 is not explicit: it needs n^(delta/4) > 2^(8/delta + d + O(1)) L^4 and inherits J5's
  unquantified "sufficiently large N".)
Time.
 - Steps 3, 4: 2^(n') poly(n). Step 2: |Lambda| (n + 1)^D poly(n) for the substitutions and N r poly(n) <= N^1.172 poly(n)
   for the matrices.
 - Step 1, for one omega. Every polynomial formed is multilinear in x of degree <= D (the bottom ones have degree <= tau^d,
   partial products inside the top gate <= d_Q, those in A_K <= D), so it has at most T_D := sum_{i<=D} C(n, i) <=
   (n + 1)^D monomials, and one sum or product costs poly(n, K) T_D^2. Number of operations: bottom gates sum_g tau (N_g + 1)
   <= tau s per circuit, <= 3 n^2 tau s in all (plus tau s multiplications in GF(2^l) for sigma(alpha, beta) and 2^(O(l))
   = 2^(O(n^sigma)) to find pi); per top gate, at most 2 W n^4 polynomials P^{p,t'}_rho' (J3(iii): poly(p) T_p^2 each,
   T_p <= (p + 1)^(190 sqrt(kw p)), log2 T_p <= 190 * 2 sqrt(2) L n^(1 - 3delta/8) (2L + 2) = O(L^2 n^(1-3delta/8))), each
   substituted with at most T_p * 190 sqrt(kw p) products; sums for the R' <= W n bits Yhat (<= 2 n^4 terms each);
   O(t R' + tau' R'^2) operations for Gamma; 2^k for htilde; O(K) for A_K ((1 - X)^K and T_K by Horner).
   So per omega: 2^(O(n^sigma) + O(L^2 n^(1-3delta/8))) poly(W) operations of cost poly(n, K) T_D^2, with
   log2 T_D <= D (L + 1) <= 54 * 2^d c_delta L^4 (1 + 1/L) n^(1 - delta/4).
   Times |Omega| <= 2^(7 n^sigma): in all 2^(o(n)) poly(W) <= 2^(n/4) poly(W) for large n.
 - Reading the input: its length is at most 3 n^2 s (log2 s + 2L + 4) + poly(n, W) = 2^(O(n^sigma)) poly(W).
Total: 2^(n - kappa) poly(n) + 2^(n/4) poly(n, W) <= 2^(n - n^(delta/16)) poly(n, W). QED (T1)

### 3.E T1': two threshold layers [proved here, same steps]
Changes: each middle LTF of C_j gets J2 with fan-in bound F_j (ell := ell(F_j), p := least prime >= F_j (2^ell - 1), one
seed (rho_j, alpha_j, beta_j) per layer), the top as before over the middle polynomials. Error: at most 3 (n^2 + 1) LTF
gates, each with <= 3 W n^4 events of probability <= 2^(-(L^2+8L)) at its TRUE wire vector (true bottom values for a
middle gate, true middle values for the top), so <= 12 W n^6 2^(-(L^2+8L)) <= 12/n^2; bottom events <= 6/n^6 (<= 3 n^2
bottom circuits); eta <= 13/n^2 <= 1/n. Degree: middle c_delta L^3 F_j^((1+gamma)/2), top c_delta L^3 M_j^((1+gamma)/2),
so d_Q <= 3 * 2^d c_delta^2 L^6 (M_j F_j)^((1+gamma)/2) n^(delta/16) <= 3 * 2^d c_delta^2 L^6 n^(1 - 5delta/16); seed
length + 3(5L^3 + 6L^2) bits. Section 3.D goes through with c_delta^2 L^6 for c_delta L^3 (log2 r <= O_(delta,d)(L^7
n^(1-delta/4)) < 0.086 n'); the middle polynomials (in x) are formed exactly like the top ones, so the operation count per
LTF gate is unchanged and there are <= 3(n^2 + 1) such gates. QED (T1')

## 4. Proof of T2 [proved here: sp429 Section 6 (J7) re-instantiated; changes listed, everything else verbatim]
New point: a TA circuit with bottoms of size 2^(m^eps) has a description of length about 2^(m^eps), not poly(m). The
transfer still works because T1 saves 2^(n^(delta/32)) while the descriptions, the PCPP randomness and the number of PCPP
constraints cost only 2^(O(n^eps)); that needs only eps < delta/32. The binding constraint is T1's hypothesis
log2 s <= N_x^(delta/(32 d)) for the guessed circuits (Step 7(c)-(d)), which needs eps < delta/(32 d); eps := delta/(64 d).
Properties of TA (P1''-P4'' replace sp429's P1-P4) [proved here]:
 P1'' (descriptions). An AC0[parity] description lists gates (type in {AND, OR, XOR, NOT}, list of inputs: an input index,
   a constant, or an earlier gate); a TA description lists the M' bottom descriptions, the top weights and the threshold.
   beta(m) := m^5 2^(ceil(m^eps)). TL_eps(m) := strings of length beta(m): a well-formed description with M' >= 1,
   M' <= m^2, top weights and threshold of <= m^3 bits each, followed by padding 10...0.
   (a) Membership and the parameters (M', sizes, AND/OR-depths) are computable in poly(beta(m)) time; there is a
       circuit U(e, x) of size poly(beta(m)), built in that time, with U(e, x) = E_e(x) for e in TL_eps(m).
   (b) For large m every TA[M, 2^(m^eps), d] circuit on m inputs with M <= m^2 computes the same function as E_e for some
       e in TL_eps(m) with M' <= M, bottom sizes <= 2^(m^eps), AND/OR-depths <= d: if the top has no wire, give it one
       wire of weight 0 from the circuit "XOR gate with no wires" (constant 0, size 1); replace the top LTF, as a function
       of its M' wire values, by an equivalent one with weights of <= b M' log2^2 M' <= m^3 bits (J6, either reading of
       "log2 n"; clip theta into [-sum|w|, sum|w| + 1]). Length: <= m^2 2^(m^eps) (m^eps + 2L + 5) + m^2 (m^3 + O(L)) + m^3
       <= beta(m).
 P2'' (projections). Fixing inputs to constants replaces leaves by constants: sizes, depths and the top are unchanged.
 P3'' (parity). XOR_{i in P} x_i is in TA[1, N + 1, 0] (one XOR gate with |P| wires; top [u >= 1]).
 P4'' (length change). If N <= m <= 2N and N^(delta/2) >= 4: M(m) <= m^(2-delta) gives M(m) <= N^(2-delta/2), and
   2^(m^eps) <= 2^(2 N^eps).
Changes to sp429 Section 6 (WLOG delta = a0/b0 rational, as in sp435 Section 6; then eps is rational):
 - Class C[M, F] -> TA[M, 2^(m^eps), d]; TL -> TL_eps; P1-P4 -> P1''-P4''. "poly(n)" sizes of A_e, D_e, U become
   poly(beta(N_x)) = 2^(O(n^eps)).
 - Step 5: the PCPP (J7, Q5b) for D_e has r = O(log |D_e|) = O(n^eps) random bits, so mu = 2^(O(n^eps)) constraints and
   proof length lambda(n) = poly(|D_e| + N_x) = 2^(O(n^eps)), the same for all e. Its verifier runs in time
   poly(|D_e|) = 2^(O(n^eps)) (J8), so Step 7(b) builds H_1, ..., H_mu in mu * 2^(O(n^eps)) = 2^(O(n^eps)) time.
 - Step 6: iota(n) := c_2 (ceil(n^eps) + ceil(log2 n)) with lambda(n) <= 2^(iota(n)); l_2(n) := N_x(n) + iota(n) (strictly
   increasing; n recoverable in poly(n) time). L2^(delta,d) as in sp429 with TL_eps; it is in E^NP: E*_n is found with
   beta(N_x) = 2^(O(n^eps)) <= 2^n oracle queries, each a SAT instance of size 2^(N_x) poly(beta(N_x)) = 2^(O(n)), and the
   PCPP prover runs in 2^(O(n^eps)) time; total 2^(O(l_2)). P4'' (N_x <= l_2 <= 2 N_x for large n) gives
   M_tau <= N_x^(2-delta/2) and bottom sizes <= 2^(2 N_x^eps) for the honest tau.
 - Step 7(a): guesses e, tau have beta(N_x) + beta(l_2) = 2^(O(n^eps)) bits. Syntactic test: tau in TL_eps(l_2),
   M_tau^(2 b0) <= N_x^(4 b0 - a0), every bottom circuit of tau has size <= 2^(2 ceil(N_x^eps)) and AND/OR-depth <= d.
 - Step 7(c)-(d): code bits are parity circuits in TA[1, N_x + 1, 0] (P3''), proof bits are tau with its last iota(n)
   inputs fixed (P2''). T1 is applied with delta/2 in place of delta, k = 3, N_x inputs: its hypotheses hold since
   M <= N_x^(2-delta/2) and log2 s <= 2 ceil(N_x^eps) <= N_x^((delta/2)/(16 d)) = N_x^(delta/(32 d)) for large n (eps =
   delta/(64 d); this inequality is the binding constraint on eps); weights have <= l_2^3 <= 2^(L_x^2) bits. Error 1/N_x: completeness e_i >= 1 - 1/N_x >= 1 - gamma_pcp/2,
   soundness e_i* <= 1 - gamma_pcp + 1/N_x < 1 - gamma_pcp/2, as in sp435 Section 6.
 - Time of Step 7: 2^(O(n^eps)) + mu * 2^(N_x - N_x^(delta/32)) poly(n) <= 2^n * n^(c3) * 2^(O(n^eps) - n^(delta/32))
   <= 2^n / n^10 for large n, because eps < delta/32; finitely many n from a table.
So L (unary, in NTIME[2^n] \ NTIME[2^n / n^10]) would be in NTIME[2^n / n^10]: contradiction. QED (T2)
T2' [proved here]: descriptions also list the middle LTFs (M' F' <= m^2 wires, weights <= m^3 bits after J6 per gate),
P3'' with a middle identity gate [u >= 1], P4'' for M F; T1' in place of T1. Nothing else changes.
M (and F) enter only through the assumption, P1''(b) and P4''. L1 is sp429's L_1; L2^(delta,d) depends on delta, d
through eps (TL_eps, iota).

## 5. Sanity checks and scoping [proved here unless labelled]
(a) Chen-Lyu Thm 1.2 caution (quoted in Section 1). T2 does not give depth-3 AC0 bounds beyond 2^(sqrt n):
   - Not by inclusion. TA[m^2, 2^(m^eps), d] has at most 2^(beta(m)) = 2^(m^5 2^(ceil(m^eps))) distinct functions (P1''(b)),
     while DNFs over the first q := ceil(sqrt m) inputs with at most 2^q terms (size <= 2^q (q + 1)) compute all 2^(2^q)
     functions of those inputs; 2^q > beta(m) for large m (eps <= 1/64). So the class does not even contain all depth-2
     circuits of size about 2^(sqrt m) sqrt m, let alone depth-3 circuits of size 2^(m^(1/2+eps')). The depth-3 circuits it
     does contain have size at most about m^2 2^(m^eps) with eps <= 1/64, below Hastad's 2^(Omega(sqrt n)) (quoted in
     Section 1, for parity, which is in P).
   - Not by the Chen-Lyu mechanism: Thm A.3 (quoted) uses a majority top of fan-in 2^(O(tau)) with tau about
     n^(1/2+eps') and a CORRELATION bound; T2 has top fan-in <= m^(2-delta) and is a worst-case statement.
(b) Small M: by ACW16 Corollary 1.1 with trivial LTF layers and a DNF top (Section 1), E^NP already has no TA[M, 2^(n^(eps')),
   d] circuits for M <= n^(eps'), some eps' = eps'(d) > 0, the same type of statement as T2. eps'(d) is not explicit and may
   be below eps = delta/(64 d); so for M <= n^(eps') T2 adds nothing only where its bottom size 2^(m^eps) is at most
   2^(m^(eps')) (e.g. M = 1 with eps <= eps'); otherwise T2 is the statement with the larger bottoms there too. For E^NP the
   new part is arbitrary-weight tops with M > n^(eps') (and, in the conservative range, M > n^(2/3)).
(c) A limit of the correlation route [proved here; a remark about one route only]. The discriminator route (the
   Discriminator Lemma [Hajnal et al., JCSS'93], as named in the CLLO abstract; statement not re-read: f = LTF(g_1..g_M)
   with integer weights of total absolute value W_tot gives some g_i or a constant with |corr| about >= 1/W_tot) can
   exclude a top only if the correlation bound against the bottom class is below about 1/W_tot. For every
   f: {0,1}^n -> {0,1}, Parseval (sum_S Fhat(S)^2 = 1 for F = (-1)^f) gives a parity chi_S with |corr(f, chi_S)| >=
   2^(-n/2), and parities are AC0[parity] circuits (one XOR gate). So that route cannot exclude any top with W_tot above
   about 2^(n/2). T1/T2 have no such restriction (weights up to 2^(L^2) bits in T1, any weights in T2). With integer LTFs
   that need weights 2^(Theta(M log M)) [not re-read], the route stops near M log M ~ n, while T1/T2 go to n^(2-delta).
(d) Below n^(2/3): GATE.md's by-hand use of Chen-Lyu Thm 1.3 (quoted) via the discriminator lemma; that is almost
   everywhere and average-case, i.e. stronger than T2 where it applies. Not re-derived here beyond the exponent check:
   balancing degree (n^eps + t)^d = n^beta / log n against t = n^((2/3)(1-beta)) gives t about n^(2/(3+2d)) for depth-d
   bottoms (GATE.md); for degree-n^(o(1)) polynomial bottoms beta -> 0 gives about n^(2/3).
(e) Parity is in TA[1, N + 1, 0] (P3''); T2's languages are not parity.
(f) Degree budget: losses on top of sqrt(M) <= n^(1 - delta/2): M^(gamma/2) <= n^(delta/8) from the digit fan-in,
   tau^d <= 2^d n^(delta/16) from the bottoms, K about n^(delta/16) from the amplifier: n^(delta/4) in all, against room
   n^(delta/2) / polylog.

## 6. Toy check (G3) [checked by script]
toy453.py (standard library only), run by run453.sh through fate (v1: --mem 4G, 15 s, 36 MB; v2 rerun after relabelling
the sampled-mode line: --mem 1G, 15 s wall clock, 37 MB, all numbers identical to v1); output toy453.out;
"RESULT: ALL CHECKS PASSED". n = 8, M = 4 bottom AC0[parity] circuits of depth <= 2 (random AND/OR/XOR gates, negations),
random top LTFs with negative weights (W <= 4 bits, ell = 1, t = 3, R' = 9-10), symmetric parts exact (J3 is exact for
p <= 36100 kw). Checks:
 - Lemma 3.A(i): ANF degree of every bottom polynomial <= tau^(AND/OR-depth), every 16th bottom seed (tau = 2: max
   degrees [3,3,1,4], [4,2,4,4]; bounds [4,4,1,4], [4,2,4,4]).
 - Lemma 3.A(ii) and Lemma 3.B's containment, over ALL seeds (1024 bottom x 4096 top, l = 5, l' = 6; instances I1-I3):
   for every (seed, x), no bottom event => bottom polynomial values are the true ones; for every (top seed, e), no carry
   event => Lam(e) = LTF(e); hence per-x error <= union of the measured event probabilities, checked for every x.
 - Lemma 4.B(ii) bound per gate event: all seeds at l = 5, x = 0, 7, 14, ... (max 0.359 <= 0.469; 0.422 <= 0.531; 0.625 <= 0.625), and
   EXACT at l = 12, tau = 6 over all 2^24 seeds (via ranks over beta): max 0.0169 <= 0.0212.
 - Composed degree deg_x Q <= deg_e Lam * max_i deg P_i for 256 seed pairs (tau = 1, so the bound is below n).
 - sp429 Lemma 4.4 (A_K) for K <= 12, |a| <= 40.
 - Section 3.D counting identity on I1 (256 random seeds x v in {0,1}^2, |Lambda| = 1024, K = 11, r = 11200 columns):
   (U V)[a, b] mod 2^K = #{lambda : Q_omega(v, a, b) = 1} on all 64 (a, b).
 Toy errors (bounds are vacuous at these sizes): max per-x error 0.62 / 0.66 / 0.61 at l = 5; with tau = tau' = 6,
 l = l' = 12 (I4, 400 x 400 sampled seeds, Monte Carlo) max per-x error 0.071, seed-averaged acceptance 0.077 against true
 0.043. In I4 the sampled maximum gate-event frequency (0.035, 400 seeds) is printed as an unchecked Monte Carlo
 estimate; it exceeds the bound 0.0212 by sampling noise, and the exact check above (0.0169) is the one that counts.
 Toy sizes only; not a proof.

## 7. Not checked / open
 - Reviews: the planner's (REVIEW.md, no error found; it checked the event count, the operation count at the level of
   exponents, the PCPP use at size 2^(O(n^eps)) and T1') and an independent Opus xhigh review (no fatal error; toy rerun
   byte-identical). v2 applies the latter's fixes: the PCPP verifier time (J8), sourced literature in Section 1 instead
   of remarks from memory, the toy's sampled-mode label, the binding constraint on eps, the header.
 - [assumed] A1, Bertrand, the unary NTIME hierarchy (inherited from sp429); J5's threshold N is unquantified, so n_0 is
   not explicit. sp429 and sp435 are AI-reviewed, not refereed; their lemmas are used as quoted.
 - [not re-read] items (the margin ratio 2^(Theta(M log M)) of some integer LTFs; the Discriminator Lemma's exact
   statement) are scoping only. None is a premise of T1, T1', T2, T2'.
 - CLLO: definition of LTF_s and Corollary 4 read at source; Vyas-Williams at abstract level only. The literature
   search is not exhaustive.
 - The band n^(2/(3+2d)) < M <= n^(2/3) for depth-d bottoms: whether a correlation argument covers it is not settled here;
   nothing is claimed there.
 - Not attempted: three or more threshold layers (plan: "do not go further"); SAT; ACC0 bottoms with other moduli.
