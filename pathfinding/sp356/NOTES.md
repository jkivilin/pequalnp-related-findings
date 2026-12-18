# 356 NOTES: symmetry of information under the oracle reading (TR26-253 Lemma 3.13; HLO Theorems 2-3)

Executor: Opus, 2026-12-18 (03:58Z start). Plan: PLAN.md (Fable). Sketch level only; no constants;
polynomials unnamed. Labels: [cited: paper, place, page] exact quote or exact paraphrase; [by hand] my
derivation, not checked by a second reader; [from memory] not checked here. "=>" is "implies" in the
written direction. "This proof fails" never means "the statement is false".

"Oracle reading" (354/355 sense): the easiness hypothesis is replaced by an oracle (any language that
agrees with the promise problem on its promise, or any errorless heuristic oracle), while every measure
that defines a problem stays as printed. Notation: pK^{t,O} = measure oracle O, adaptive (as in TR26-253
Def. 2.1); pK^{t,||O'} = descriptions with non-adaptive queries to O'.

## Sources

Page numbers are PDF page indices; for TR26-253, HLO and Ila23 they equal the printed numbers; HKLO24
PDF page n = printed 29:n.

| key | paper | file (sha256 prefix) |
|---|---|---|
| GHLLO-253 | Goldberg, Hu, Lu, Lyu, Oliveira, "The Gap Between Average-Case and Worst-Case Complexity", ECCC TR26-253 | side-project347_workdir/papers/eccc_TR26-253.pdf (860c010059b79ad6) |
| HKLO24 | Hirahara, Kabanets, Lu, Oliveira, "Exact Search-to-Decision Reductions for Time-Bounded Kolmogorov Complexity", CCC 2024, LIPIcs 300 | side-project355_workdir/papers/lipics_CCC2024_29/ (cee634c037b5f26c) |
| HLO | Hu, Lu, Oliveira, "Hardness of Computing Nondeterministic Kolmogorov Complexity", ECCC TR25-203 (original) | side-project354_workdir/papers/eccc_TR25-203/ (ce4ffb88f7465513) |
| Ila23 | Ilango, "SAT Reduces to the Minimum Circuit Size Problem with a Random Oracle", ECCC TR23-165 | side-project347_workdir/papers/eccc_TR23-165.pdf (3a12b6656ee8af2f) |

Read in full for this project: GHLLO-253 pp. 4-9, 13-21, 27-34; HKLO24 pp. 29:38-29:41 (Lemma 36) and
29:45-29:47 (Lemmas 47, 48, Corollary 49); HLO pp. 19, 22 (Lemma 32), 36-40; Ila23 pp. 17-18
(Proposition 14, Theorems 15, 16). Not read: [Hir21], [IL90], HKLO24 Proposition 11, HLO Lemma
56, the rest of HKLO24; [Hir20] only abstract + grep.

---------------------------------------------------------------------------------------------------

## Target A. GHLLO-253 Lemma 3.13 (Gap-MINpKT^PH in prBPP => DistPH subseteq AvgBPP)

### A0. The hypothesis and the measures [cited]

- p. 4: "For an oracle-dependent problem A such as Gap-MINpKT or Mild-Gap-MINpKT, the notation A^PH in
  prBPP means that the corresponding promise problem is in randomized polynomial time for every oracle
  language O in PH."
- p. 15, after Def. 2.10: "we say that Pi^D in C if, for every language L in D, there exists a constant
  c > 0 such that Pi^L in C with gap parameter rho(n) = n^c. In particular, note that rho may depend on
  the choice of L."
- Def. 2.1, p. 13: "K^{t,O}(x | y; r) := min { |Pi| : Pi^O(y; eps; r) outputs x within t steps } ...
  If oracle queries are non adaptive, we write K^{t,||O}." So the measure oracle is adaptive.
- Def. 2.9, p. 15: Gap_rho-MINpKT^O has YES pK^{t,O}_{b/a}(x) <= s and NO
  pK^{rho(t+a+b),O}_{(b-1)/a}(x) >= s + log rho(t + a + b).
Answer to the plan's question: yes, "for every O in PH", with rho depending on O; the measure's oracle is
adaptive. Lemma 3.13's proof [cited: p. 33] uses ONE level: "Let O be a Sigma^P_k-complete language,
and let A be the algorithm from Lemma 3.14".

Uses of the hypothesis inside Lemma 3.14 (p. 27-33) [cited]: Lemma 3.15 (SoI) and Lemma 3.16, both only
through Claim 3.17; Approx in Claims 3.19 and 3.20 ("It is easy to see that such an algorithm Approx can
be obtained from the assumption that Gap_rho-MINpKT^O in prBPP", p. 30); Claim 3.18 is the induction
hypothesis. The chain of Claim 3.17 [cited: p. 29]:

    pK^{pSoI(p1(t+poly(n)))}(y1* | x)
    <= pK^{p1(t+poly(n))}(x, y1*) - pK^{pSoI(p1(t+poly(n)))}(x) + log pSoI(...)                (L1)
    <= pK^{t+poly(n),O}(x, y1*) - pK^{pSoI(p1(t+poly(n)))}(x) + log pSoI^2(...)  (by Lemma 3.16)   (L2)
    <= pK^{poly(n),O}(y1* | x) + pK^{t,O}(x) - pK^{pSoI(p1(t+poly(n)))}(x) + log pSoI^3(...)       (L3)
    <= pK^{poly(n),O}(y1* | x) + pK^{t,O}(x) - pK^{pSoI(p1(t+poly(n))),O}(x) + log pSoI^3(...).    (L4)

(L4) uses pK^{.,O} <= pK^{.} (an oracle program may ignore its oracle); Claim 3.19 (Approx-depth) then
estimates pK^{t,O}(x) - pK^{p(t),O}(x) with Approx.

### A1-A4. The ladder as planned [by hand]

Setting: L in Sigma_k, L_0 := Sigma_k-complete (the measure oracle O), O_0 := any language consistent
with Gap_rho-MINpKT^{L_0} (the oracle of the reading).

First check (can a promise-consistent language in PH exist?): yes, some levels above L_0. [cited: p. 20]
"for any oracle O, we have Mild-Gap-MINpKT^O in prAM^O" with footnote 9 "This is true even for
MINpKT^O". Gap's YES set equals MINpKT's YES set and Gap's NO set is inside MINpKT's NO set (NO of Gap
gives pK^{t,O}_{(b-1)/a}(x) >= pK^{rho(...),O}_{(b-1)/a}(x) > s), so a language consistent with MINpKT^O
is consistent with Gap-MINpKT^O. prAM^O is in prBPP^{NP^O}; the Lautemann formula "exists shifts, for all
r, OR_i M(x, r xor s_i)" for the amplified machine is true on YES and false on NO, so it defines a
consistent language in Sigma_2^{P^{NP^O}}, inside PH when O is. [by hand]

(A1) Lemma 3.16 at level j: pK^{p1(t),||O_j}(z) <= pK^{t,L_j}(z) + log p1(t). As in 355 (reconstruction
from HLO Lemma 56 with O_j as distinguisher). Not needed below.

(A2) SoI at level j with right-hand measure L_j itself (not only L_{j+1}): see A-W1 below. Reading
HKLO24 Lemma 36 with B := O_j gives
    pK^{q(t),||O_j}(x) + pK^{q(t),||O_j}(y | x) <= pK^{t,L_j}(x, y) + O(log t).                (SoI*)

(A3) The chain at level 0, term by term:
- (L1) left: pK^{||O_0}(y1* | x). Available (the reconstruction gives O_0-relative descriptions).
- (L1) right, (x, y1*)-term: must be in a measure whose simple strings are YES instances for O_0. With
  the oracle-free pK (paper) or with pK^{.,L_0} (SoI*): fine. With pK^{||O_0} (Lemma 3.16 read as in
  355): not covered. Hence: skip (L2) and use SoI* with pK^{t,L_0}(x, y1*) directly.
- (L3): subadditivity in measure L_0. Unchanged.
- (L4), x-term: SoI* gives -pK^{q,||O_0}(x). The paper's step pK^{.,O} <= pK^{.} becomes "pK^{p',L_0}(x)
  <= pK^{p,||O_0}(x) + log", i.e. L_0-programs simulate O_0-queries. This fails in general: O_0 is a
  consistent language several levels above L_0 (or a circuit language). THE CHAIN DOES NOT CLOSE AT
  LEVEL 0 AT (L4) in this form.
- Ladder: if O_0 is in Sigma_{k+j}, an L_j-program (L_j Sigma_{k+j}-complete) simulates the
  non-adaptive O_0-queries through the many-one reduction (time poly, description + O(1); adaptivity: a
  non-adaptive program is a special case of the adaptive measure). So -pK^{q,||O_0}(x) <=
  -pK^{q',L_j}(x) + O(1), and Approx-depth needs Approx for pK^{.,L_j}: an oracle O_j consistent with
  Gap-MINpKT^{L_j}, which the hypothesis provides (L_j in PH). O_j is used black-box only, so the ladder
  closes at the second rung.
(A4) Claims 3.18-3.20 and the running time: Claim 3.20 uses Approx for L_0 (via O_0); Claim 3.18 is the
induction with the same oracles; the running time ends with K(x), bounded through Lemma 2.12 [cited:
p. 16, Lemma 2.12: "Let L be any computable language ... K(x | t) <= pK^{t,L}(x) + c log |x|"] with L = L_j.

What the ladder gives: (L, D) in AvgBPP^{O_0 + O_j} with O_0 a consistent language IN PH. That is a PH
oracle, and the ladder cannot leave PH: if O_0 is replaced by a circuit language, the next rung needs
Gap-MINpKT^{L(C)}, which the hypothesis ("for every O in PH") does not cover. So the ladder closes
formally but yields nothing beyond the paper and no circuit form. The repair below does not need it.

### A-W. A level-0 repair: a modified proof of Claim 3.17 [by hand]

A-W1 (the (x, y)-term; corrects 355 row 2b's reason). HKLO24's proof brings pK^t(x, y) in through (34)
and (39) and Item 1 of B [cited: HKLO24 p. 29:39-29:40]: "(34) pK^{2tau}(DP_k(x; z) o DP_k'(y; z')) <=
pK^t(x, y) + |z| + |z'| + d log(n l)"; "Suppose this is not the case. Then there exists a deterministic
program M of length at most s such that U(M, cw) outputs DP_k(x; z) o DP_k'(y; z') within tau^c steps
for at least 1 - 1/(10n') of the w ..., which implies Pr_w[K^{tau^{2c}}(DP_k(x; z) o DP_k'(y; z') o w)
<= s + tau^c + O(log(c log tau))] >= 1 - 1/(10n')" (39); Claim 40 then uses "By the property of B (Item
1)": "If r in {0,1}^{n'} and K^{t'}(r) <= s', then Pr_B[B(r, 1^{s'}, 1^{t'}) = 1] >= 1 - 1/(10n')".
With B := O_0(-, 1^{s'}, 1^{t'}, 1^a, 1^b), Item 1 holds for every r with K^{t',L_0}(r) <= s' (those are
YES instances of Gap-MINpKT^{L_0}). So (34) and (39) can be read with L_0-oracle programs, and the
right-hand side of SoI is pK^{t,L_0}(x, y). The two reconstructions (37), (38) with D built from O_0
give O_0-relative left-hand terms; k, k' are defined with pK^{q,||O_0}. Item 2 (random strings rejected)
holds because random strings are NO instances (counting, Lemma 2.11 "continue[s] to hold in the presence
of an oracle", p. 15), provided n' - s' is of order log tau rather than log log tau: the error term
becomes O(log t), as in GHLLO-253's statement of Lemma 3.15 ("+ log pSoI(t)", p. 28). Result: (SoI*).
355's statement that Lemma 3.15 "needs the oracle-free pK^{p1}(x, y1*)" holds for the route through
Lemma 3.16; the right-hand term may be taken in the measure oracle L_0, so Lemma 3.16 is not needed.

A-W2 (the x-term). (SoI*) leaves -pK^{||O_0}(x) (see A3). Instead use the pattern of GHLLO-253's own
lower-bound sketch for Eq. (7) [cited: p. 21]: "D1 := (x, DP_k(y, U_nk)), D2 := (x, U_{nk+k}) ... with
high probability over w ..., we have pK^{t+n^d,SAT}(x, w) >= pK^{(t+n^d)^b,SAT}(x) + nk + k - b log t.
Therefore, with high probability (over D2), A(D2, 1^s, 1^{t+n^d}) = 0 for s := pK^{(t+n^d)^b,SAT}(x) +
nk + k - b log t." The weak symmetry of information used there holds unconditionally for pK [cited: Ila23
Theorem 16, p. 18]: "Let x in {0,1}^n, Delta >= 0, q in N, and t >= 1. Let z <- {0,1}^q. With probability
at least 1 - 2^{-Delta} the following holds pK^t(xz) >= pK^{t'}(x) + q - Delta - O(log nqt) where t' =
poly(n, q, t)" (the prime is on the x-term; the proof bounds Pr_z[pK^t(xz) <= alpha] and concludes
pK^{t'}(x) <= ...). Its proof uses only Proposition 14 (stated with an oracle O, p. 17) and the coding
theorem (Theorem 15), whose sketched proof runs the sampler A as a black box; so it holds relative to any
oracle, in particular L_0 [by hand].

Statement (SoI**) [by hand]. For every oracle O, polynomial rho, and every language O' consistent with
Gap_rho-MINpKT^O, there are polynomials q, T and a constant C such that for all x, y and t >= |x| + |y|:
    pK^{q(t),||O'}(y | x) <= pK^{t,O}(x, y) - pK^{T(t),O}(x) + C log t.
Proof sketch. Let k' := pK^{q(t),||O'}(y | x) - C1 log t, t1 := t + poly, s := pK^{T,O}(x) + |w| -
C2 log t with |w| = |y| k' + k', and suppose pK^{t,O}(x, y) < pK^{T,O}(x) + k' - C log t.
(W1) For every z, pK^{t1,O}(x, DP_k'(y; z)) <= pK^{t,O}(x, y) + |z| + O(log t) < s: every D1 instance
     (x, DP_k'(y; z), 1^s, 1^{t1}, ...) is YES, so O' accepts all of them.
(W2) By (relativized) Ila23 Theorem 16 at time rho(t1 + a + b), with probability >= 1 - 2^{-Delta} over
     w the D2 instance (x, w, 1^s, 1^{t1}, ...) is NO (choose T = poly(rho(t1)) and C2 so that s + log rho
     is below the weak-SoI bound), so O' rejects it.
(W3) Hence v -> O'((x, v), 1^s, 1^{t1}, 1^a, 1^b) distinguishes DP_k'(y; U) from U with advantage
     >= 1 - 2^{-Delta}. Reconstruction (GHLLO-253 Lemma 2.15 [cited: p. 16] "pK^{pDP(n+m+k),||D}(x) <=
     k + log pDP(n + m + k)", conditional form with x as advice as in HKLO24 Lemma 38) gives
     pK^{q(t),||O'}(y | x) <= k' + O(log t); the description stores s and t1 (O(log t) bits).
(W4) This contradicts the choice of k' for C1 large enough. Out-of-promise queries: (W1) uses only YES
     instances and (W3) only "O' accepts", (W2) only NO instances; O' is arbitrary elsewhere.
So the only term that moves to O' is the y | x term; the x-term stays in the measure oracle O, at a
larger time. This is the form GHLLO-253 itself announces in the overview [cited: p. 6]: "pK^{poly(t)}(y
| x) <~ pK^{t,O}(x, y) - pK^{poly(t),O}(x)"; under the reading only the left side carries O'.

A-W3. Claim 3.17 in the reading [by hand]: (L1) becomes (SoI**) with x-term -pK^{T,O}(x); (L2) is
dropped; (L3) unchanged; (L4) is not needed:
    pK^{p(t),||O'}(y1* | x) <= pK^{poly(n),O}(y1* | x) + pK^{t,O}(x) - pK^{p(t),O}(x) + log p(t)
                            <= O(1) + pK^{t,O}(x) - pK^{p(t),O}(x) + log p(t).
Every term on the right is in the measure L_0; the left side is O'-relative. Claims 3.19 and 3.20 use
Approx = "least s with O'(x, 1^s, 1^{t'}, ...) = 1", which satisfies the bounds quoted on p. 30 (YES at
s = pK^{t',O}(x); acceptance at s excludes NO). Algorithm 1 (p. 31) runs the enumerated programs
Pi(x; r) with non-adaptive queries to O'. Correctness and running time (p. 32-33) are unchanged; the
final bound uses Lemma 2.12 with the computable L_0, not with O'.

A-W4. Lemma 3.13 in the reading [by hand]. Uses of O': (a) Approx (Claims 3.19, 3.20, and inside the
recursion); (b) distinguisher inside the y | x description, whose only role is the enumeration bound in
Algorithm 1. No use of type (c) or (d): no quantity that defines a problem involves O'.
Statement (S_A): for every k, every polynomial rho, and every language O' consistent with
Gap_rho-MINpKT^{L_k} (L_k Sigma_k^P-complete), every L in Sigma_k^P and every polynomial-time samplable
D satisfy (L, D) in AvgBPP^{O'}. Samplable D directly, without [IL90]: the running time
2^{O(pK^{q,L_k}(x) - K(x))} poly is polynomial for most x ~ D, since pK^{q}(x) <= log 1/D_n(x) + O(log n)
(coding theorem, HLO Theorem 20) and K(x) >= log 1/D_n(x) - O(log n) - log 2k with probability
1 - 1/(2k) (HLO Lemma 19), as HLO does on p. 38. The paper itself routes through Theorem 2.18 [IL90].
Adaptivity and overhead: O' is queried adaptively by the algorithm (Approx, recursion) and
non-adaptively inside descriptions; all overheads polynomial.

A-W5. Circuit form [by hand]. Hypothesis: for every k there is a polynomial rho_k such that
Gap_{rho_k}-MINpKT^{L_k} has polynomial-size circuits that are correct on the promise. Take O' := the
language of those circuits; (S_A) gives (L, D) in AvgBPP^{O'}. Replace queries by circuits, amplify by
majority (output b only if more than half the runs output b), fix the coins (union bound over {0,1}^n
for errorlessness, averaging for the bottom-rate). Conclusion: every (L, D) in DistPH has an errorless
heuristic scheme by circuits: C_{n,kappa} of size poly(n, kappa), C(x) in {L(x), bottom} for every x in
Supp(D_n), Pr_{x ~ D_n}[C(x) = bottom] <= 1/kappa ("AvgP/poly", errorless). Direct non-uniform proof of
the paper's kind fails at the same place as 355 row 2a (the description would contain the circuit).
Relation to 355 row 2a: row 2a needs Mild-Gap and gives NP subseteq P/poly. Here the hypothesis is the
standard gap (formally weaker: [cited: p. 4, Fig. 1] "NO_{poly(t)} subseteq NO_{t+poly(n)}", so circuits
for Mild-Gap solve Gap), and the conclusion is only errorless average-case for DistPH. Neither follows
from row 2a. The uniform version is Lemma 3.13; the deterministic uniform analogue is [Hir20] (Theorem
4.2, p. 34). A non-uniform version: not found in GHLLO-253 (grep "P/poly", "SIZE", "non-uniform": no
relevant hit), nor in [Hir20] = ECCC TR20-143 (fetched to papers/eccc_TR20-143/, sha256 d856a9124a5a5de2;
abstract and grep only): its abstract states "DistPH subseteq AvgP (i.e., PH is easy on average) <=>
GapMINKT^PH in P" [cited: p. 1], and its only "P/poly" hit is a remark on [BS07] [cited: p. 16]: "if C x
{U} subseteq Avg_{1-1/poly(n)} P/poly then C x {U} subseteq AvgP/poly for any class C closed under
taking XORs" (so the notion AvgP/poly is in use). Not known to me otherwise [from memory].

A-W6. Side remark on the paper's own proof [by hand]: with a BPP algorithm in place of O', A-W1 shows
Lemma 3.15 holds with pK^{t,O}(x, y) on the right, so Lemma 3.16 is not needed there either.

A-R. Second route, not needed [by hand]: keep (SoI*) (x-term pK^{||O'}(x)) and certify it by a test
with O' itself: for k = n, n-1, ..., estimate by sampling whether O' accepts DP_k(x; z) o v o w (with
the (35) parameters) noticeably less often than 1 - 4/(10n'); the largest passing k* gives the
enumeration bound s1 - k* + O(log t) (s1 from Approx), and a failing k*+1 gives pK^{||O'}(x) <= k* + 1 +
O(log t) by reconstruction, so the bound is small on average (counting holds for any oracle). Recorded
because it is the version that survives for an average-case oracle (Target B).

### A. Outcome
Repaired at sketch level, by a modified proof (A-W), not by the planned ladder. The ladder closes at
the second rung but only for oracles inside PH, where it gives nothing new. The paper's proof as written
fails in the reading at Claim 3.17, step "(by Lemma 3.16)" (355 row 2b), and also at (L4).

---------------------------------------------------------------------------------------------------

## Target B. HLO Theorems 2-3 (Lemma 52)

### B0. Statements [cited: HLO]
- p. 36: "(coMINnKT, U) in Avg_1 BPP": "There exists a constant c > 0, a polynomial rho, and a
  probabilistic polynomial-time algorithm A such that the following hold for all sufficiently large n,
  all t >= rho(n), and all s <= n - c log t: 1. For every x in {0,1}^n with nK^t(x) <= s, we have
  Pr_A[A(x, 1^s, 1^t) = 1] >= 2/3. 2. With probability at least 1 - 1/t over x ~ {0,1}^n, we have
  Pr_A[A(x, 1^s, 1^t) = 0] >= 2/3."
- Lemma 48 (p. 36), sketch: "if there exists an errorless heuristic scheme that computes MINnKT, then we
  can replace bottom with 1 to obtain an algorithm that still accepts all strings with small
  nK^t-complexity while rejecting a large fraction of random strings."
- Lemma 50 (Approx-depth, p. 36): "pK^{pdth(t1)}(x) - pK^{t2}(x) <= s <= pK^{t1}(x) - pK^{pdth(t2)}(x) +
  log pdth(t1) + log pdth(t2)", "The proof ideas are similar to those in [HKLO24, Lemma 47]".
- Lemma 52 (p. 37): "pK^{p(t)}(y | x) <= pnK^t(y | x) + pK^t(x) - pK^{p(t)}(x) + log p(t)", proved from
  Lemma 49 and "(by Lemma 51)".
- Claim 53 (p. 37), Item 1: "For every x in {0,1}^n, if pK^t(x) - pK^{p(t)}(x) > d log t + log k, then
  Certify(x, 1^t, 1^k) = 0." Certify thresholds Approx-depth (p. 38).
- Theorem 3's proof (p. 39-40): Claim 54 [Hir21] "there exists a time bound t such that beta(n) <= t
  <= 2^{n^eps} and pK^t(x) - pK^{p(t)}(x) <= O(n / log n)"; then USamp with time 2^{c n/log n}; one-sided
  ("reject with probability 1 on a no-instance").

### B1. HKLO24 Lemma 36 with pnK in (34), (39) and the coMINnKT heuristic as B [by hand]: WORKS
Oracle: O an errorless heuristic oracle for (MINnKT, U) (values in {MINnKT, bottom}, bottom on at most a
1/k fraction for each n, s, t); B := O with bottom -> 1 (Lemma 48's conversion; Item 1 worst-case, Item
2 on uniform strings).
- (34) with pnK: pnK^{2tau}(DP_k(x; z) o DP_k'(y; z')) <= pnK^t(x, y) + |z| + |z'| + d log(n l): a
  nondeterministic program for (x, y) followed by the deterministic map. Fine.
- (39) with pnK: if pnK^{tau^c}_{1-1/10n'} of the DP string is <= s, a nondeterministic program M of
  length <= s works for most w; hard-coding w gives nK^{tau^{2c}}(DP o DP o w) <= s + tau^c + O(log).
  Amplification for pnK: output y only if more than half of the runs (with guessed branches) output y;
  good runs can output only x or bottom, so a wrong output needs a majority of bad runs. Fine.
- Claim 40: Item 1 of B is exactly about nK-simple strings, so it holds for these strings. Answer to
  the plan's question: yes.
- (37), (38): reconstructions with D built from B give O-relative descriptions; k, k' defined with
  pK^{q,||O}.
Result (SoI_B): pK^{q(t),||O}(y | x) <= pnK^t(x, y) - pK^{q(t),||O}(x) + O(log t), hence Lemma 52 in the
reading: pK^{p(t),||O}(y | x) <= pnK^t(y | x) + pK^t(x) - pK^{p(t),||O}(x) + log p(t) (subadditivity of
pnK and pnK <= pK), without Lemma 51. 355 row 1c's failing step "(by Lemma 51)" is not used.

### B2/B3. Downstream
Theorem 2, the paper's Certify: THIS PROOF FAILS in the reading at Claim 53 Item 1. Lemma 50 rests on
HKLO24 Lemma 48 [cited: p. 29:46-29:47], whose NO-side argument ends "By Lemma 42 ... we get rK^{tau(t)}(x)
<= m + O(log^3 n) + O(log t') ... This means (x, 1^s, 1^t) is not in NO". In the reading this bound is
O-relative (355 row 1d, same mechanism), so Approx-rK^O returns s with pK^{tau(t),||O}(x) - log <= s <=
pK^t(x), and Approx-depth^O certifies only
    s >= pK^{t,||O}(x) - pK^{p(t)}(x) - log,
while Item 1 of Claim 53 (for Lemma 52 in the reading) needs
    s >= pK^t(x) - pK^{p(t),||O}(x) - log.
The first quantity is at most the second (pK^{||O} <= pK on both terms), so the needed inequality is not
available. Measure X needed: oracle-free pK^t(x) bounded from above; measure Y provided: pK^{||O}(x);
Y <= X holds, X <= Y + O(log) would be oracle removal.
Theorem 2, repaired for the uniform distribution at sketch level [by hand]: certify with B itself (A-R)
at k := n - 2 log(10 n' kappa), using the trivial bound pnK^t(x) <= n + O(log n) instead of an estimate:
(i) if B accepts DP_k(x; z) o v o w with probability at most 1 - 4/(10n') (tested by sampling) and
pnK^t(x, y) <= k + k' - O(log t), then (34), (39), Item 1 and reconstruction give pK^{q,||O}(y | x) <=
k' + O(log t); with y in A_x, pnK^t(y | x) <= log |A_x| + log pLC (HLO Theorem 4, p. 6) and a guess
a >= log |A_x|, k' := a + O(log(t kappa)) suffices, and USamp^O (HLO Lemma 32, p. 22, read with ||O)
finds a witness; (ii) for uniform x and z, DP_k(x; z) is within 1/(100 n' kappa) of uniform (leftover
hash lemma [from memory]), and B rejects uniform strings except with probability about 1/t (Item 2,
amplified), so by Markov the test passes for all guesses a for most x. Algorithm: output 1 on a verified
witness; 0 if every guess passed its test and no witness was found; bottom otherwise. Samplable D then
needs [IL90] with the heuristic used as a black box [from memory; not checked]. Statement: for every
errorless heuristic oracle O for (MINnKT, U), DistNP subseteq AvgBPP^O. It stays average-case, and the
circuit form is: (MINnKT, U) with errorless heuristic circuits => DistNP with errorless heuristic
circuits [by hand; not found stated].
Theorem 3: THIS PROOF FAILS in the reading, at Eq. (32) (p. 40). The proof needs some t <= 2^{sqrt n}
with pK^t(x) - pK^{p(t)}(x) <= O(n / log n) (Claim 54, telescoping in one measure). In the reading the
term to make small is pK^t(x) - pK^{p(t),||O}(x) (or, by A-R, pnK^t(x) - pK^{q(t),||O}(x)) for a
worst-case x. Telescoping controls pK^{t_i}(x) - pK^{t_{i+1}}(x); the remainder pK^{T}(x) -
pK^{T,||O}(x), the gain from O at time T, is not controlled. Needed: X <= Y + O(n / log n) with X the
oracle-free pK^T(x) (or pnK^T(x)) and Y = pK^{T',||O}(x), for some T in the range. Not available: the only
oracle-removal step in the reading (Lemma 51 / Lemma 56) yields O-relative bounds (355 row 1c), and an
oracle-free (even nondeterministic) program cannot answer O's queries, which are MINnKT questions
(Sigma_2 type) with O's own bottom pattern. The trivial bound used for Theorem 2 (k near n) helps only
for nearly random x. No oracle separation attempted.

### B. Outcome
(B1) works: Lemma 52 holds in the reading without Lemma 51. Theorem 2: the paper's proof fails at Claim
53; a modified certification repairs it at sketch level for the uniform distribution (samplable D via
[IL90], not checked); average-case. Theorem 3: this proof fails at Eq. (32); obstruction stated as the
measure mismatch above.

---------------------------------------------------------------------------------------------------

## What a reviewer must check
A1. A-W2 (W1)-(W4): especially that the threshold s, defined from pK^{T,L_0}(x), may sit inside the
    O'-relative description as a number, and the time bookkeeping t1 -> rho(t1) -> T.
A2. Ila23 Theorem 16 relative to an oracle (Theorem 15's proof with an oracle sampler), and with
    lambda = (b-1)/a in place of 2/3.
A3. That Claims 3.18-3.20 and the running-time analysis (pp. 29-33) use nothing else from the
    hypothesis (my reading: only Approx).
A4. The coding-theorem route for samplable D (A-W4) in place of Theorem 2.18.
A5. Whether a non-uniform form of Lemma 3.13 is already stated elsewhere ([Hir20] abstract and grep only).
B1. B1's amplification of pnK and the parameter regime s' <= n' - c log t' of HLO's Avg_1.
B2. The uniform-x certification in B2/B3 (leftover hash step, Markov over the guesses) and the use of
    [IL90] with an average-case oracle.
B3. That Theorem 3's mismatch is not avoidable by a different choice of the x-term.
