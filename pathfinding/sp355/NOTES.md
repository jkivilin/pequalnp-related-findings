# 355 NOTES: which meta-complexity characterizations admit the oracle reading of project 354?

Executor: Opus, 2026-12-18. Plan: PLAN.md (Fable). Model for the per-row check: side-project354_workdir
(WRITEUP.md, NOTES.md): the proof of HLO Theorem 34 read with MINnKT as an exact oracle gives SAT in
RP^MINnKT, hence MINnKT in P/poly <=> NP subseteq P/poly.

Labels: [cited: paper, place, page] exact quote or exact paraphrase of a statement; [by hand] my derivation;
[from memory] not checked here. "=>" is always "implies" in the written direction.

"Oracle reading" (the 354 sense): the easiness hypothesis "X in BPP" (or an average-case or "no OWF"
hypothesis) is replaced by access to an oracle O for X, while every complexity measure that defines X or
the target problem stays as in the paper. A row "relativizes: yes" only if every use of the hypothesis is
listed below with a quote; otherwise "unclear" or "no (at step ...)". This is NOT the standard notion of
relativization (all machines and all measures get the same oracle); several papers state results of the
standard kind, quoted where relevant.

Classification of uses (PLAN P3): (a) black-box call on constructed instances; (b) distinguisher or
subroutine simulated inside a short description or a sampled program; (c) the algorithm's code or running
time enters a quantity that defines X or the target problem; (d) adaptive self-reference; (e) other.

## Sources

Page numbers are PDF page indices (pdftotext form-feed count). For HLO and TR26-253 they equal the printed
page numbers; Liu-Pass PDF = printed + 1; TR26-052 PDF = printed + 3 (cover and contents); TR18-138 and
TR22-119: PDF index used throughout.

| key | paper | file (sha256 prefix) |
|---|---|---|
| HLO | Hu, Lu, Oliveira, "Hardness of Computing Nondeterministic Kolmogorov Complexity", ECCC TR25-203, original (Nov 24, 2025) | side-project354_workdir/papers/eccc_TR25-203/ (ce4ffb88f7465513); r2 and CCC 2026 versions grepped |
| GHLLO-253 | Goldberg, Hu, Lu, Lyu, Oliveira, "The Gap Between Average-Case and Worst-Case Complexity", ECCC TR26-253 (Oct 13, 2026) | side-project347_workdir/papers/eccc_TR26-253.pdf (860c010059b79ad6) |
| GHLLO-215 | Goldberg, Hu, Lu, Lyu, Oliveira, "Synergies Between Complexity Theory and Nondeterministic Kolmogorov Complexity", ECCC TR25-215 rev. 1 (Feb 9, 2026) | side-project354_workdir/papers/eccc_TR25-215/ (61f3ff6135dc4c22) |
| Hir22 | Hirahara, "NP-Hardness of Learning Programs and Partial MCSP", ECCC TR22-119 (Aug 24, 2022) | side-project347_workdir/papers/eccc_TR22-119.pdf (79513fdb5e080b6f) |
| LP20 | Liu, Pass, "On One-way Functions and Kolmogorov Complexity", arXiv 2009.11514v1 (Sep 25, 2020) | side-project347_workdir/papers/arxiv_2009.11514.pdf (22fd253c7f572073) |
| HN26 | Hirahara, Nanashima, "A Sharp Characterization of Pessiland", ECCC TR26-052 | side-project347_workdir/papers/eccc_TR26-052.pdf (117ac74e8b59bd7f) |
| LMP26 | Liu, Mazor, Pass, "Cryptographic Implications of Worst-Case Hardness of Time-Bounded Kolmogorov Complexity", ECCC TR26-051 (Apr 6, 2026) | side-project347_workdir/papers/eccc_TR26-051.pdf (d13996adfe10b523) |
| Hir18 | Hirahara, "Non-black-box Worst-case to Average-case Reductions within NP", ECCC TR18-138 rev. 1 (Feb 28, 2019) | papers/eccc_TR18-138/ (fetched today, b61961483a0c97a6...) |

HKLO24 (Hirahara, Kabanets, Lu, Oliveira, CCC 2024, LIPIcs 300, 29:1-29:56; papers/lipics_CCC2024_29/,
sha256 cee634c037b5f26c...): only Lemma 36 and its proof (Appendix A, pp. 29:38-29:41) read.
Not read: HKLO24 Proposition 11 and Lemma 47, Hir23 (BPP-restricted
reductions, cited by LMP26), Hir20/Hir21, ABKMR06, AKRR11, Ilango TR23-165 (optional ninth row, skipped).

---------------------------------------------------------------------------------------------------

## Row 1. HLO, statements other than Theorem 1

The hypothesis forms in HLO other than "MINnKT in BPP": Theorem 9 (MINpnKT, promise), Theorem 10 and
Corollary 11 (Gap-Cond-MINnKT, promise), Theorems 2 and 3 (average-case MINnKT), Proposition 58 and
Corollary 59 (average-case MINnKT => Gap-MINpnKT). Four sub-rows.

### 1a. Theorem 10 and Corollary 11: Gap-Cond-MINnKT

P1 [cited: HLO, Section 1.2.3, p. 9] Sentence before: "we make progress by showing that the conditional
version of Gap-MINnKT is hard. More precisely, for tau : N -> N, let Gap_tau-Cond-MINnKT be the following
promise problem: Given (x, y, 1^s, 1^t), where x, y in {0,1}* and s, t in N, decide whether
nK^t(y | x) <= s or nK^{tau(t,|x|)}(y | x) > s + log tau(t + |x|). We say that Gap-Cond-MINnKT in prBPP if
there is a probabilistic polynomial-time algorithm that solves Gap_tau-Cond-MINnKT for some polynomial tau."
"Theorem 10. The following holds. Gap-Cond-MINnKT in prBPP <=> NP subseteq BPP."
"Corollary 11. The following holds. MINnKT in BPP <=> Cond-MINnKT in BPP <=> Gap-Cond-MINnKT in prBPP."
Sentence after: footnote 3 on PH-Heuristica. Model: the strongly efficient model of Section 2.2, as for
Theorem 1.

P2: every occurrence of the hypothesis (grep "Gap-Cond-MINnKT" and "Cond-MINnKT" over the text: Sections
1.2.3, 1.3 overview p. 10, Section 6 p. 40-42; nothing else).
1. Lemma 55 [cited: p. 40]: "If Gap-Cond-MINnKT in prBPP, then there exists a polynomial p(.) such that for
   all x, y in {0,1}* and t in N, pK^{p(t+|x|)}(y | x) <= pnK^t(y | x) + log p(t + |x|)."
   Proof of Lemma 55 [cited: p. 41]: "Assuming Cond-MINnKT in prBPP, let B be a probabilistic
   polynomial-time algorithm and tau be a polynomial such that, given (x, y', 1^{s'}, 1^{t'}), B accepts
   with probability at least 2/3 if nK^{t'}(y' | x) <= s' and rejects with probability at least 2/3 if
   nK^{tau(t+|x|)}(y' | x) > s' + log tau(t' + |x|). We claim that B satisfies the conditions of an
   algorithm in Lemma 56." Item 2 is checked by counting: "with probability at least 1 - 1/t' over
   y' ~ {0,1}^{m'}, nK^{tau(t')}(y' | x) >= K(y' | x) >= m' - O(log t') > s' + log tau(t' + |x|)".
   Use: passes B to Lemma 56. (a) on instances chosen in Lemma 56.
2. Lemma 56 [cited: p. 40-41], hypothesis: an algorithm A with "1. For every y' in {0,1}^{m'} with
   nK^{t'}(y' | x) <= s', we have Pr_A[A(x, y', 1^{s'}, 1^{t'}) = 1] >= 2/3. 2. With probability at least
   1 - 1/t' over y' ~ {0,1}^{m'}, we have Pr_A[A(x, y', 1^{s'}, 1^{t'}) = 0] >= 2/3."
   Uses in the proof: Eq. (33) "Pr_{r, A}[A(DP_k(y; z) o r, x, 1^{s'}, 1^{t'}) = 1] >= 2/3 . 2/3 = 4/9"
   (Item 1 on the instances DP_k(y; z) o r); Eq. (34) "Pr_{u, r, A}[A(u o r, x, 1^{s'}, 1^{t'}) = 0] >
   2/3 . (1 - 1/t') > 4/9" (Item 2); and the step [cited: p. 41] "Comparing Equation (33) and Equation
   (34), we get a randomized distinguisher for DP_k(y; U_nk) with advantage 1/12, defined by sampling
   r ~ {0,1}^t, and outputting A(- o r, x, 1^{s'}, 1^{t'}). By the reconstruction property of DP_k
   (Lemma 23), there exists some polynomial q such that pK^{q(t'+|x|)}(y | x) <= k + log q(t' + |x|)."
   Use: (a) for Eqs. (33), (34); (b) at the reconstruction: Lemma 23 gives pK^{., ||D} (oracle access to
   D), and the printed conclusion is an oracle-free pK, so the description runs A itself (implicit; no
   sentence like "store the program of D").
3. Proof of Theorem 10 [cited: p. 42]: "Furthermore, by Lemma 55, we have pK^{p(n)}(y | x) <=
   pnK^{p1(n)}(y | x) for some polynomial p. It follows that pK^{p(n)}(y | x) <= log |A_x| + log p(n). (35)
   By Lemma 32, USamp(1^m, 1^{p(n)}, x) outputs a L-witness of x with probability at least 1/poly(n). By
   standard amplification, this yields an efficient randomized algorithm for solving L with high
   probability." Use: passes Lemma 55 on.
4. Proof of Corollary 11 [cited: p. 42]: combines Theorem 1 and Theorem 10; "observe that Cond-MINnKT in
   Sigma^P_2"; "if Cond-MINnKT in BPP, then it trivially follows that Gap-Cond-MINnKT in prBPP." No further
   use.

Quantities [by hand]: s := pnK^t(y | x), k := s + d log t, s' := s + mk + t + O(log t), t' :=
max{rho(n + m'), poly(t)} (all [cited: p. 41]) are defined from oracle-free pnK. The only measure that the
algorithm A influences is the final pK(y | x), which is used only by the sampler USamp (Lemma 32). No (c),
no (d).

P4 [by hand]. Oracle version. Fix a polynomial tau and any language O' that agrees with Gap_tau-Cond-MINnKT
on its promise (YES subseteq O', NO disjoint from O'). This is the notion "any oracle A that satisfies the
promise", as Hir18 uses it in Open Question 2.1 [cited: Hir18, p. 9].
- Lemma 56 with A := O': Item 1 holds with probability 1 on YES instances; Item 2 holds since the random
  y' are NO instances with probability >= 1 - 1/t' (the counting in the proof of Lemma 55 is oracle-free).
  D^{O'}(r, z) := O'(x, z o r, 1^{s'}, 1^{t'}). Then E[D(DP)] >= 2/3 and E[D(U)] <= 1/t', advantage
  >= 2/3 - 1/t' (better than the printed 1/12; see the remark on Eq. (34) below).
- Corollary 24 (randomized distinguisher, Lemma 22's non-adaptive Recon) with D^{O'}: the description of y
  given x stores Recon's code, k advice bits, and O(log t) bits of parameters (s', t', k, m); it computes
  Recon's query list, then one O'-query per Recon query, the samples r taken from its random string, then
  finishes Recon. Non-adaptive; time poly(t' + |x|). Result: pK^{q(t'+|x|), ||O'}(y | x) <= k +
  log q(t' + |x|).
- Theorem 10's proof with that bound: pK^{p(n), ||O'}(y | x) <= log |A_x| + O(log n) for every witness y;
  USamp^{O'} runs sampled oracle programs (as in 354, NOTES 2.5); the witness check is oracle-free.
  Statement (G1): for every polynomial tau, there is a probabilistic polynomial-time oracle machine B such
  that for every formula x: if x is unsatisfiable, B^{O'}(x) rejects for every oracle O'; if x is
  satisfiable, B^{O'}(x) accepts with probability >= 1/2 and outputs a satisfying assignment, for every
  language O' that agrees with Gap_tau-Cond-MINnKT on its promise. In words: SAT in RP^{O'} for every such
  O', i.e. Gap-Cond-MINnKT is NP-hard under randomized polynomial-time (non-adaptive at the level of each
  good description) Turing reductions with one-sided error, as a promise problem.
- Model condition: as in 354 (oracle programs with (P1)-(P3) at polynomial overhead). The nK quantities
  stay oracle-free.

Circuit statement (G2) [by hand]: Gap-Cond-MINnKT in prP/poly <=> Cond-MINnKT in P/poly <=> NP subseteq
P/poly. Here "Gap-Cond-MINnKT in prP/poly" means: for some polynomial tau, a polynomial-size circuit family
agrees with Gap_tau-Cond-MINnKT on its promise.
- (=>) Let C be such circuits and O' := the language C accepts; O' agrees with the promise. Amplify (G1)
  to one-sided error < 2^{-n}, fix one random string for all formulas of length n, replace the queries by
  C for all lengths up to the running time: SAT in P/poly, so NP subseteq P/poly. Contrapositive:
  NP not subseteq P/poly => no polynomial tau makes Gap_tau-Cond-MINnKT solvable by polynomial-size circuits.
- (<=) [cited: p. 42] "Cond-MINnKT in Sigma^P_2"; NP subseteq P/poly => Sigma^P_2 subseteq P/poly (354
  NOTES 3.2 (<=), same argument one level up) => Cond-MINnKT in P/poly. Its circuits agree with every
  Gap_tau promise with tau(t) >= t, since YES and NO are disjoint (nK^{t''} <= nK^t for t'' >= t by
  (P3)).
- With 354's (R2) this is the circuit form of Corollary 11: MINnKT in P/poly <=> Cond-MINnKT in P/poly
  <=> Gap-Cond-MINnKT in prP/poly <=> NP subseteq P/poly.

Why the direct non-uniform proof fails [by hand]: with "Gap-Cond-MINnKT in prP/poly" in place of the
hypothesis, the description in Lemma 56 would have to contain the circuit for A (size poly(t')), not
O(log t) bits, and the bound k + O(log t) is lost. Same reason as 354.

Minor issues noticed [by hand]: (i) Eq. (34) as printed ("> 4/9") gives no advantage against (33)
("4/9"); the bound that is meant is Pr[A = 0] >= (2/3)(1 - 1/t'), giving advantage >= 4/9 - 1/3 - O(1/t')
>= 1/12. (ii) m' := mk + k, but the strings DP_k(y; z) o r have length mk + k + t; with m' := mk + k + t
the condition s' <= m' - c log t' holds for d large. (iii) The proof cites Lemma 23 for a randomized
distinguisher; Corollary 24 is the matching statement. (iv) In the proof of Lemma 55, "tau(t+|x|)" in the
NO condition should be tau(t'+|x|) or tau(t', |x|). None affects (G1).

P5 (in print?): not found. Searched: HLO original, revision 2, CCC 2026 (grep "P/poly", "SIZE": 0 hits;
"NP-hard": only background sentences and the Karp remark); GHLLO-253 (1 hit for P/poly, on
self-correctors, p. 10); GHLLO-215 (MINpnKT mentioned once, no Cond-MINnKT); arXiv 2610.20188 (no
"Cond-MINnKT"); one web search ("Gap-Cond-MINnKT" OR "MINpnKT" NP-hard randomized reduction P/poly
nondeterministic Kolmogorov): no source states (G1) or (G2). Context [cited: HLO, p. 5]: "computing
sublinear conditional time-bounded Kolmogorov complexity is NP-hard [Hir22c, LP22], while computing
conditional time-bounded Kolmogorov complexity is NP-hard under a strong cryptographic assumption [HIR23]"
and item (i) "MINcKT^SAT in BPP <=> NP subseteq BPP [Hir20c]" with footnote 2 "[Hir20c] showed the
stronger result that P^NP reduces to MINcKT^SAT under deterministic polynomial-time reductions". So
NP-hardness is already known for several conditional variants; (G1) is less surprising than 354's (R1)
for the unconditional MINnKT. [by hand]

Classification: uses (a), (b). Relativizes (354 sense): yes, P2 complete. Kind: 1 (best): the direct
non-uniform proof fails at the reconstruction step, the oracle reading works with any language consistent
with the promise, and (G2) was not found in print. P2 level: complete (the proof is two pages).

### 1b. Theorem 9 / Theorem 62: MINpnKT

P1 [cited: HLO, p. 8] Sentence before: "Using a straightforward adaptation of the proof of Theorem 1, we
also establish the hardness of MINpnKT, the problem of computing pnK^t complexity (we refer to Appendix C
for the precise definition of this problem and the minor modifications needed in the proof)." "Theorem 9
(Characterizing NP not subseteq BPP by the Worst-Case Hardness of pnK^t). The following holds. MINpnKT in
prBPP <=> NP subseteq BPP." Sentence after: "Similarly to Theorem 1, Theorem 9 requires the use of a
computational model and encodings for which the composition of programs does not yield a significant
overhead". Definition 60 [cited: p. 48]: MINpnKT is the promise problem with YES if pnK^t_{b/a}(x) <= s
and NO if pnK^t_{(b-1)/a}(x) > s, on (x, 1^s, 1^t, 1^a, 1^b).

P2: every occurrence of "prBPP"/"BPP" in Appendix C (grep): Theorem 62 statement (p. 49), Lemma 69
(p. 52), its last line (p. 53), Lemma 74 statement (p. 56), the D definition in Lemma 74's proof (p. 57),
Lemma 75 statement (p. 59), the proof of Theorem 62 (p. 60). Uses:
1. Lemma 69 [cited: p. 52]: "If MINpnKT in prBPP, then MINl-pnKT in prBPP." Proof: "Our algorithm B for
   deciding MINl-pnKT works as follows: it first defines k = 18c^2, then it takes k independent samples
   R^1, ..., R^k ~ U_l. Then for each i in [k], it computes X_i = A^{ceil(36 log k)}(x o R^i, 1^s, 1^t,
   1^a, 1^b)." (a).
2. Lemma 74, distinguisher [cited: p. 57]: "By Lemma 69, MINpnKT in BPP implies MINl-pnKT in prBPP. Let B
   be the polynomial-time algorithm that decides MINl-pnKT with error 1/n^4. We define the distinguisher D
   as follows: 1. D gets input z in {0,1}^{mk+k}. 2. D outputs B(x o z, 1^s, 1^t, 1^l, 1^{n^3}, 1^b,
   1^{n^3}, 1^d)." Eqs. (53), (54) use only B's behaviour on YES and NO instances. (a).
3. Lemma 74, Eq. (55) [cited: p. 58]: "We can store the program of D in the description, as well as t, s,
   l, which takes no more than O(log t) bits. If we have x, then we can simulate D in time poly(t), and
   answer the oracle queries. Therefore, when q2 is a large enough polynomial, we have pK^{q2(t)}(y | x) <=
   k + log q2(t)." (b).
4. Lemma 75 (p. 59) and the proof of Theorem 62 (p. 60): pass the hypothesis on; the sampler B of
   Theorem 62 is the one of Theorem 34.
The appendix says [cited: p. 49] "The proof of Theorem 62 has the same structure as that of Theorem 34,
and requires essentially no new ideas ... Finally, with respect to Lemmas 46 and 47, we just change nK
into pnK to get Lemmas 47 and 74. The remaining steps of the proof are unchanged." ("Lemmas 47 and 74"
should read "Lemmas 74 and 75".)

P4 [by hand]. Oracle version with any language O' that agrees with MINpnKT on its promise:
- Lemma 69^{O'}: X_i := O'(x o R^i, 1^{s+l}, 1^t, 1^a, 1^b). (The printed query carries 1^s; by
  Definition 63, "Pr_{r^ ~ U_l}[pnK^t_lambda(x o r^) <= s + l] >= gamma", it must carry 1^{s+l}: the same
  typo as Lemma 41, noted in 354.) On a YES instance of MINl-pnKT, Pr_{r^}[pnK^t_{b/a}(x o r^) <= s+l] >=
  d/c and those x o r^ are YES instances of MINpnKT, so Pr[X_i = 1] >= d/c. On a NO instance,
  Pr_{r^}[pnK^t_{(b-1)/a}(x o r^) <= s+l] < (d-1)/c; all other r^ give NO instances, so Pr[X_i = 1] <
  (d-1)/c. The X_i are i.i.d. because O' is fixed and the R^i are independent; Chernoff as in the paper.
  Queries outside the promise are harmless: they are counted on the favourable side in both cases. The
  paper's proof writes "Let Y_i = MINpnKT(x o R^i, ...)" as if MINpnKT were total; the argument above is
  what makes it correct for a prBPP algorithm as well.
- Lemma 74^{O'}: D^{O'} as above; Eq. (55) becomes pK^{q2'(t), ||O'}(y | x) <= k + log q2'(t) exactly as
  in 354 NOTES 2.3 (the stored "program of D" is the fixed oracle algorithm B^{O'}; the queries are asked
  by the description, non-adaptively). All l-pnK and pnK terms stay oracle-free.
- Lemma 75^{O'} and Theorem 62^{O'}: as 354 NOTES 2.4-2.6 with pnK in place of nK.
Statement (P1'): SAT in RP^{O'} for every language O' that agrees with MINpnKT on its promise (one-sided for
every oracle, witness-finding).
Circuit statement (P2') [by hand]: MINpnKT in prP/poly <=> NP subseteq P/poly.
- (=>) from (P1') as in 1a.
- (<=) Theorem 61's algorithm [cited: p. 49] made non-uniform: NP subseteq P/poly => PH subseteq P/poly;
  the counting function f of Theorem 61 is computed by binary search with circuits for the PH language L;
  the algorithm samples r_1..r_k and errs with probability <= e^{-4} on promise inputs; amplify and fix one
  random string for all promise inputs of a length.
Direct non-uniform proof fails at Eq. (55) for the same reason as 354.

P5: not found (same searches as 1a; the web search included "MINpnKT"). [by hand]

Classification: (a), (b). Relativizes: yes, sketch-level: the uses are complete by grep and quoted; the
line-by-line check of the surrounding lemmas is 354's check of the main-text analogue (Lemmas 41-47,
Theorem 34), transferred by the paper's own "same structure" remark, not repeated for Lemmas 63-75. Kind 1.

### 1c. Theorems 2 and 3: average-case MINnKT

P1 [cited: HLO, p. 4] "Theorem 2 (Average-Case Hardness of nK^t). The following holds. (MINnKT, U) in
AvgBPP => DistNP subseteq AvgBPP." [cited: p. 5] "Theorem 3 (Worst-Case to Average-Case Reduction). The
following holds. (MINnKT, U) in AvgBPP => NP subseteq RTIME[2^{O(n / log n)}]." The average-case notion
is an errorless heuristic scheme (p. 19).
P2 (reached): Lemma 48 (p. 36) "(MINnKT, U) in AvgBPP => (coMINnKT, U) in Avg_1 BPP => (coMINKT, U) in
Avg_1 BPP", "Proof Sketch. The proof of the first implication can be easily adapted from that of [HKLO24,
Proposition 11]"; Lemma 49 (p. 36) "(Symmetry of Information for pK^t; See, e.g., [HKLO24, Lemma 36]). If
(coMINKT, U) in Avg_1 BPP, then ... pK^{p_SoI(t)}(y | x) <= pK^t(x, y) - pK^{p_SoI(t)}(x) + log
p_SoI(t)" (no proof); Lemma 50 (p. 36, Approx-depth) "Proof Sketch. The proof ideas are similar to those
in [HKLO24, Lemma 47]"; Lemma 51 (p. 36) "can be easily adapted from that of Lemma 56"; Lemma 52 (p. 37)
combines 49 and 51; Claim 53 (p. 37-38): Certify runs Approx-depth (a); the heuristic of Theorem 2 runs
Certify, then the sampler B.
Proof of Lemma 49 read in the cited source: HKLO24 = Hirahara, Kabanets, Lu, Oliveira, "Exact
Search-to-Decision Reductions for Time-Bounded Kolmogorov Complexity", CCC 2024, LIPIcs 300, 29:1-29:56
(papers/lipics_CCC2024_29/, sha256 cee634c037b5f26c...; PDF page n = printed page 29:n). Lemma 36 there
[cited: HKLO24, p. 29:38] is HLO's Lemma 49 with "+ log p_SoI(|x| + |y|) + log p_SoI(log t)".
Its proof [cited: HKLO24, p. 29:39-29:41] uses the Avg_1 algorithm B for coMINKT:
- k := pK^{q(tau)}(x) - log q(log tau) - log p_G(n l) - 1 and k' := pK^{q(tau)}(y | x) - ... (p. 29:39);
- (35)-(38): B(- o vw, 1^{s'}, 1^{t'}) and B(DP_k(x; z) o - o w, ...) as distinguishers, then "By
  Lemma 38, there exists some polynomial q such that pK^{q(tau)}(x) <= k + log q(log tau) + log p_G(n l)"
  (p. 29:40). (b). In the oracle reading this gives pK^{q(tau), ||O}(x), so k and k' must be defined with
  the O-relative measure; consistent, as in 1a.
- "Suppose this is not the case. Then there exists a deterministic program M of length at most s such
  that U(M, cw) outputs DP_k(x; z) o DP_k'(y; z') within tau^c steps for at least 1 - 1/(10n') of the
  w ..., which implies Pr_w[K^{tau^{2c}}(DP_k(x; z) o DP_k'(y; z') o w) <= s + tau^c + O(log(c log tau))]
  >= 1 - 1/(10n')" (Eq. (39), p. 29:40), contradicting Claim 40, which rests on Item 1 of B (YES side:
  oracle-free K^{t'} <= s'). This is how pK^t(x, y) enters the bound, via (34) "pK^{2tau}(DP_k(x; z) o
  DP_k'(y; z')) <= pK^t(x, y) + |z| + |z'| + d log(n l)" (p. 29:39).
Oracle reading of Lemma 49 [by hand]: pK^{p_SoI(t), ||O}(y | x) <= pK^t(x, y) - pK^{p_SoI(t), ||O}(x) +
log p_SoI(t), with pK^t(x, y) oracle-free (an O-relative description of (x, y) would give an O-relative
K-bound in (39), and Item 1 of O says nothing about those strings).
Composition in Lemma 52 [cited: HLO, p. 37]: "pK^{p_SoI(p1(2t))}(y | x) <= pK^{p1(2t)}(x, y) -
pK^{p_SoI(p1(2t))}(x) + log p_SoI(p1(2t)) <= pnK^{2t}(x, y) - pK^{p_SoI(p1(2t))}(x) + log p_SoI(p1(2t))
(by Lemma 51)". In the oracle reading Lemma 51 (adapted from Lemma 56) gives only pK^{p1(2t), ||O}(x, y)
<= pnK^{2t}(x, y) + log p1(2t), an O-relative bound, while the first line needs the oracle-free
pK^{p1(2t)}(x, y). The step "(by Lemma 51)" does not go through.
Type [by hand]: (c)/(d): a description that simulates the oracle would have to place strings in the YES
set of the oracle-free problem the oracle decides (inside Lemma 49's proof). Theorem 3's proof (p. 39)
also starts from Lemma 52, so the same step applies to it.
Not pursued (30 min cap): (i) Lemma 50 / HKLO24 Lemma 47 (Approx-depth), not needed once Lemma 52 fails;
(ii) a different proof that runs the Lemma 36 argument directly with the coMINnKT oracle and pnK in (34)
and (39), which would avoid the O-relative bound on (x, y). [by hand, idea only, not verified] If it
worked, the result would still be average-case.
Classification: does not relativize (354 sense) for the paper's proof, at Lemma 52, step "(by Lemma 51)",
p. 37, given HKLO24 Lemma 36's proof. Kind 2, with the caveat (ii). No circuit statement.

### 1d. Proposition 58 (and Corollary 59): average-case MINnKT => Gap-MINpnKT

P1 [cited: HLO, p. 46-47] "For tau : N -> N, let Gap_tau-MINpnKT be the following problem: Given
(x, 1^s, 1^t), ..., decide whether pnK^t(x) <= s or pnK^{tau(t)}(x) > s + log tau(t)." "Proposition 58.
The following holds. (MINnKT, U) in AvgBPP => Gap-MINpnKT in prBPP." Corollary 59 (p. 48): if
Gap-MINpnKT in prBPP => NP subseteq BPP, then DistSigma^P_2 subseteq AvgBPP => NP subseteq BPP.
P2: the proof (p. 47-48) uses the hypothesis through Lemma 48's Avg_1 algorithm A:
1. A' calls A: "On input (x, 1^s, 1^t) with x in {0,1}^n, sample z ~ {0,1}^{nk} and w ~ {0,1}^{t^d}, and
   then output A(DP_k(x; z) o w, 1^{s'}, 1^{t'})." (a).
2. YES case, Eq. (38): Item 1 of A on DP_k(x; z) o w. (a).
3. NO case [cited: p. 48]: "Comparing Equation (40) and Equation (41), we get a randomized procedure
   defined as B(- o U_{t^d}, 1^{s'}, 1^{t'}) that distinguishes DP_k(x; U_{O(nk)}) from U_m with advantage
   1/(10t'). By Lemma 23 and by letting tau be a sufficiently large polynomial, we get pK^{tau(t)}(x) <=
   k + O(log t') <= s + d^3 log t + O(d log t) <= s + log tau(t). This means (x, 1^s, 1^t) is not a
   no-instance of Gap_tau-MINpnKT, which gives the desired contradiction." (b), and the resulting bound is
   used against the NO condition of the target problem. ("B" there means A.)
P4 [by hand]: in the oracle reading (A replaced by an oracle O satisfying the Avg_1 conditions), step 3
gives pK^{tau(t), ||O}(x) <= s + log tau(t), an O-relative bound. The NO condition of Gap_tau-MINpnKT is
"pnK^{tau(t)}(x) > s + log tau(t)", oracle-free (the proof writes "pK^{tau(t)}(X) > s + log tau(t)",
which disagrees with the definition on p. 46; either way it is oracle-free). An O-relative description
does not contradict an oracle-free lower bound, so the argument does not close. Type (c)/(e): the
algorithm's code is needed inside a description whose length decides membership in the NO set of the
target meta-complexity problem. Does not relativize (354 sense) at that step (p. 48).
What survives [by hand]: A'^O solves the promise problem "pnK^t(x) <= s versus pK^{tau(t), ||O}(x) >
s + log tau(t)" (YES side unchanged, NO side O-relative); this is useful only when the two sides are
disjoint. The standard relativization (all machines and measures with the same oracle) is asserted by the
same group [cited: GHLLO-253, p. 39]: "The proof is a simple adaptation of that of [HLO26, Proposition 58]
to the relativized setting. Since it requires no new idea, we omit the details." No circuit statement
follows by this route: with circuits in place of A the description contains the circuit.
P5: the failing step is not discussed in HLO; the mechanism is the one Hir18 names for its Theorem 4.21
(row 8) and GHLLO-253 describes on p. 8 (row 2). Kind 2.

---------------------------------------------------------------------------------------------------

## Row 2. GHLLO-253: Gap versus Mild-Gap MINpKT^PH

P1 [cited: GHLLO-253, p. 4] "For an oracle-dependent problem A such as Gap-MINpKT or Mild-Gap-MINpKT, the
notation A^PH in prBPP means that the corresponding promise problem is in randomized polynomial time for
every oracle language O in PH." "Theorem 1.1 (Main Equivalence). The following statements are equivalent:
1. (Exclusion of PH Heuristica). DistPH subseteq AvgBPP => PH subseteq BPP. 2. (Gap Reduction for pK^PH).
Gap-MINpKT^PH in prBPP => Mild-Gap-MINpKT^PH in prBPP." [cited: p. 5] "Theorem 1.3 (Relativization
Barrier). There is an oracle O such that Gap-MINpKT^{PH^O, O} in prBPP^O but Mild-Gap-MINpKT^{PH^O, O}
not in prBPP^O." Definition 2.10 [cited: p. 15]: Mild-Gap_rho-MINpKT^O has YES pK^{t,O}_{b/a}(x) <= s,
NO pK^{t+rho(|x|+a+b),O}_{(b-1)/a}(x) >= s + log rho(t+a+b).
Theorem 1.1 is proved from [cited: p. 19] "Theorem 3.1. NP subseteq BPP <=> Mild-Gap-MINpKT^PH in prBPP"
and "Theorem 3.2. DistPH subseteq AvgBPP <=> Gap-MINpKT^PH in prBPP". Theorem 1.1 is an equivalence
between two implications, so the 354 sense applies to its four component implications, treated as 2a-2d.

### 2a. Lemma 3.4: Mild-Gap-MINpKT^SAT in prBPP => NP subseteq BPP

P1 [cited: p. 20] "Lemma 3.4. If Mild-Gap-MINpKT^SAT in prBPP, then NP subseteq BPP. The proof of Lemma
3.4 follows the approach in [HLO26], which shows that if MINnKT in BPP, then NP subseteq BPP. Here, we
sketch the proof and highlight the key steps and modifications."
P2: uses of the hypothesis in the formal sketch (pp. 22-27; the informal overview on pp. 20-22 is not the
proof):
1. Lemma 3.7 [cited: p. 22-23]: "For every oracle O, if Mild-Gap-MINpKT^O in prBPP, then
   Mild-Gap-MINl-pKT^O in prBPP." Proof: queries A^{ceil(54 log c)}(x o r^, 1^{s+l}, 1^t, 1^a, 1^b),
   Eqs. (9), (10). (a). (This proof carries 1^{s+l}.)
2. Claim 3.10 in Lemma 3.8 [cited: p. 25]: "Now, suppose there exists a (randomized) polynomial-time
   algorithm A that solves Mild-Gap_rho-MINl-pKT^SAT ... error probability at most delta := 1/(100n^4)";
   on D2, "A (with probability at least 1 - delta over its internal randomness) outputs 0 on
   (x o w, 1^s, 1^{t+q(tau)}, ...)" (NO instances, (a)); then "For the sake of contradiction, suppose the
   procedure A(-, 1^s, 1^{t+q(tau)}, ...) can (1/n^4)-distinguish D1 and D2 ... Then, by the fact that A
   is a polynomial-time algorithm and by the reconstruction property of DP_k (Lemma 2.15; see also
   [HLO26, Corollary 24]), we would obtain pK^{poly(t)}(y | x) <= k + O(log t), which contradicts our
   choice of k" with "k := pK^{q(t)}(y | x) - log q(t)" (p. 24). (b). Then Eq. (13): some z with
   l-pK^{t+q(tau),SAT}(x, DP_k(y, z)) >= s, from A outputting 0 with probability > delta (YES-correctness,
   (a)).
3. Proof sketch of Lemma 3.4 [cited: p. 26]: "Suppose Mild-Gap-MINpKT^SAT in prBPP, which, by Lemma 3.7,
   implies Mild-Gap-MINl-pKT^SAT in prBPP. Given Lemma 3.8, ..." gives Eq. (15) "pK^{poly(n)}(y | x) <=
   pK^{tau,SAT}_{1-1/n^3}(y | x) + O(log n)"; with Eq. (16) (language compression for pK^{SAT}) and the
   sampler. Passes on.
Not a use: Eq. (11), the "highly efficient weak symmetry of information" for l-pK [cited: p. 25] "The
proof of this result appears in [HLO26, Lemma 71]"; HLO Lemma 71 (p. 54) is unconditional (checked). The
informal overview's "assuming Mild-Gap-MINpKT^SAT is easy, one can show a weak time-bounded symmetry of
information [Hir21]" (p. 21) is replaced in the formal sketch by Eq. (11).
Authors' own description of the mechanism [cited: p. 8]: "the assumption Mild-Gap-MINpKT^PH in prBPP
provides an ordinary probabilistic polynomial-time algorithm A for testing whether a string has low
pK^{t,SAT} complexity. Although the complexity measure tested by A allows its programs to query SAT, the
algorithm A itself has no oracle access. Consequently, if A can be used as a distinguisher in a
reconstruction argument, the resulting reconstruction procedure is also an ordinary probabilistic
procedure. It therefore yields a bound on the unrelativized complexity pK^{poly(t)}(y | x), rather than
merely on pK^{poly(t),SAT}(y | x). This is the mechanism by which the proof removes the SAT oracle."
P4 [by hand]. Oracle reading with any language O' that agrees with Mild-Gap_rho-MINpKT^SAT (any fixed
rho = n^c) on its promise: Lemma 3.7^{O'} as in 1b (deterministic oracle, delta = 0); in Claim 3.10 put
k := pK^{q(t), ||O'}(y | x) - log q(t); the reconstruction with D = O'(x o -, 1^s, ...) gives
pK^{poly(t), ||O'}(y | x) <= k + O(log t), which contradicts this k; the threshold s is defined by
SAT-relative l-pK of x (stored as a number, O(log t) bits) and does not involve O'. Eq. (13) needs only
"O'(q) = 0 => q not in YES". So Lemma 3.8^{O'} holds with pK^{p(t), ||O'}(y | x) on the left and the same
SAT-relative right side; Eq. (15)^{O'}, Eq. (16) unchanged; USamp^{O'} samples witnesses. The final
O'-relative bound is used only by the sampler. Statement (M1): SAT in RP^{O'} for every such O'. In the
oracle reading the SAT oracle of the measure is not removed but traded for O'; nothing in Lemma 3.4's
proof needs the description to be oracle-free.
Circuit statement (M2) [by hand]: Mild-Gap-MINpKT^PH in prP/poly <=> NP subseteq P/poly; the (=>)
direction needs only the SAT level: if for some c the promise problem Mild-Gap_{n^c}-MINpKT^SAT has
polynomial-size circuits, then NP subseteq P/poly. (<=): [cited: p. 20] "for any oracle O, we have
Mild-Gap-MINpKT^O in prAM^O" with footnote 9 "This is true even for MINpKT^O"; prAM^O subseteq
prNP^O/poly (amplify, fix Arthur's coins for all inputs of a length); for O in Sigma^P_k this is in
prSigma^P_{k+1}/poly, which is in prP/poly when NP subseteq P/poly. Hence even MINpKT^PH in prP/poly <=>
NP subseteq P/poly.
Direct non-uniform proof fails at the step "by the fact that A is a polynomial-time algorithm" (p. 25):
the description would contain the circuit.
P5: not found in GHLLO-253 (grep "P/poly": one unrelated hit; "SIZE": none), HLO, GHLLO-215; covered by
the row-1 web search only partially (it did not name MINpKT); no separate web search (budget kept for
other rows). The standard relativization of Lemma 3.4 is stated [cited: p. 40]: "Lemma 6.4 (Relativized
form of Lemma 3.4). For every O subseteq {0,1}*, if Mild-Gap-MINpKT^{PH^O, O} in prBPP^O, then NP^O
subseteq BPP^O." and "It is straightforward to check that the proof of Lemma 3.4 extends to Lemma 6.4.
The key point is that all techniques employed in the proof relativize. We omit the details." That is
the other notion (oracle O given to the algorithm and to the measure); (M1) is not stated.
No conflict with Theorem 1.3 [by hand]: in its oracle world PH^O is not in BPP^O, so Mild-Gap is hard there,
consistent with (M1) read relative to O.
Classification: (a), (b). Relativizes: yes, sketch-level (the paper's own proof of Lemma 3.4 is a sketch
that refers to HLO for details). Kind 1.

### 2b. Lemma 3.13: Gap-MINpKT^PH in prBPP => DistPH subseteq AvgBPP

P2 (reached, p. 27-28): Lemma 3.14 (inductive search algorithm with running time 2^{O(pK^{q(n),O}(x) -
K(x))}); Lemma 3.15 [cited: p. 28] "(Symmetry of Information for pK^t; see, e.g., [HKLO24, Lemma 36]).
Let O be any oracle. If Gap-MINpKT^O in prBPP, then ..." with "Proof Sketch. To get the desired symmetry
of information property, it suffices have an efficient algorithm that accepts the set of strings with low
K^poly-complexity while rejecting a large fraction of random strings."; Lemma 3.16 [cited: p. 28]
"pK^{p1(t)}(z) <= pK^{t,O}(z) + log p1(t). Proof Sketch. The proof can be easily adapted from that of
[HLO26, Lemma 56]."; Claim 3.17 (p. 28) "pK^{p(t(n))}(y1* | x) <= pK^{t(n),O}(x) - pK^{p(t(n)),O}(x) +
log p(t(n))".
Proof of Claim 3.17 [cited: p. 29]: "Note that by Lemma 3.15 and the assumption that Gap-MINpKT^O is easy,
we get symmetry of information for pK^t. Now let p1 be the polynomial from Lemma 3.16 ... pK^{p_SoI(p1(t
+ poly(n)))}(y1* | x) <= pK^{p1(t+poly(n))}(x, y1*) - pK^{p_SoI(p1(t+poly(n)))}(x) + log p_SoI(...) <=
pK^{t+poly(n),O}(x, y1*) - pK^{p_SoI(p1(t+poly(n)))}(x) + log p_SoI^2(...) (by Lemma 3.16)". This is the
composition of HLO Lemma 52 (row 1c) with pK^{t,O} in place of pnK^t.
Oracle reading [by hand], O' any language consistent with Gap_rho-MINpKT^O: Lemma 3.16 (adapted from HLO
Lemma 56) gives pK^{p1, ||O'}(x, y1*) <= pK^{t,O}(x, y1*) + log p1, O'-relative; Lemma 3.15, whose proof
in the cited source (HKLO24 Lemma 36, see row 1c) brings pK^t(x, y) in through the YES side of the
oracle ("accepts the set of strings with low K^poly-complexity", p. 28), needs the oracle-free
pK^{p1}(x, y1*). The step "(by Lemma 3.16)" on p. 29 does not go through. Type (c)/(d), as in 1c.
Not read further: Claims 3.18-3.20 (p. 29-30) use the oracle as Approx on Gap-MINpKT^O instances (a);
they are not reached once Claim 3.17 fails.
Classification: does not relativize (354 sense) for the paper's proof, at Claim 3.17, step "(by Lemma
3.16)", p. 29; Lemma 3.15's proof is by reference and was read in HKLO24 (CCC 2024) only. Kind 2, with
the same caveat as 1c (a different proof is not excluded). No circuit statement.

### 2c. Lemmas 3.11, 3.12: DistPH subseteq AvgBPP => Gap-MINpKT^PH in prBPP

[cited: p. 27] "Lemma 3.12. For every oracle O, if (MINKT^O, PSAMP) subseteq AvgBPP, then Gap-MINpKT^O in
prBPP. Proof Sketch. The proof is similar to that of [HLO26, Proposition 58], using techniques from
worst-case-to-average-case reductions developed by [Hir18]." No proof in the paper. Classification:
unclear (proof by reference). [by hand] By the analogy the paper itself draws, the oracle reading is
expected to fail at the same step as 1d; not checked.

### 2d. Lemma 3.3 and Theorem 1.3

Lemma 3.3 (NP subseteq BPP => Mild-Gap-MINpKT^PH in prBPP) is the easy direction (prAM^O membership); not
of the 354 form. Theorem 1.3 is an oracle construction in the standard sense [cited: p. 38] "As usual,
this is obtained by providing oracle access to all machines involved in the computation." and [cited:
p. 10] "Most of the work goes into the verification that the techniques employed to establish these
correspondences relativize." Recorded, not classified.

---------------------------------------------------------------------------------------------------

## Row 3. GHLLO-215 rev. 1: MnKtP and NEXP (baseline)

[cited: GHLLO-215, p. 4] Sentence before: "It was previously known that MnKtP not in NP cap coNP [All10,
AKRR11]. In contrast, Theorem 1.1 provides an exponential lower bound on the complexity of MnKtP."
Statement: "Since MnKtP in P^NEXP subseteq NEXP/poly and every language in NEXP non-uniformly reduces to
MnKtP [AKRR11], it follows that MnKtP not in SIZE[poly] if and only if NEXP not subseteq SIZE[poly]."
Sentence after: "In particular, a breakthrough complexity separation would follow if we could show that
MnKtP not in SIZE[poly]." MnKtP: given (x, 1^s), decide nKt(x) <= s (Levin-type nKt, p. 3).
Use of the hypothesis "MnKtP in SIZE[poly]": as an oracle in a non-uniform reduction from NEXP [AKRR11, not
read]. (a). Already in circuit form, both directions, stated by the authors. Relativization in the 354
sense: not applicable beyond (a). Kind: evident / stated.

## Row 4. Hir22: NP-hardness of learning programs and partial MCSP (baseline)

[cited: Hir22, p. 4] "Theorem 1.1. Under randomized polynomial-time one-query reductions, it is NP-hard to
distinguish the following cases, given as input a size parameter s in N and a distribution E ..."; [cited:
p. 7] Theorem 1.2 (same reduction type, partial functions); [cited: p. 32] "Theorem 8.5. MCSP*,
NC^1-MCSP*, MKTP*, and MINKT* are NP-hard under randomized polynomial-time many-one reductions."
There is no "X in BPP" hypothesis: the result is a reduction, i.e. already an oracle statement (a).
Circuit statement [by hand]: MCSP* in P/poly => NP subseteq P/poly (independent repetitions of the
reduction with majority, then a fixed good random string for all inputs of a length); with MCSP* in NP
[by hand: guess the circuit] also the converse: MCSP* in P/poly <=> NP subseteq P/poly (same for MKTP*,
MINKT*). Not found stated in Hir22 (grep "P/poly": three unrelated hits, p. 4 and p. 6); evident from the
reduction.
Relativization in the standard sense: [cited: p. 4, footnote 2] "Theorem 1.1 can be naturally relativized
by using the standard definition of oracle Turing machines" and the abstract: "Our result is provably
non-relativizing". This concerns the reduction's correctness relative to oracles, not the 354 sense.
Related remark [cited: p. 14]: "Hirahara [Hir18; Hir21] developed non-black-box but relativizing reduction
techniques (thus subject to the relativization barrier of Impagliazzo [Imp11]; see also [HN21]); we
developed black-box but non-relativizing reduction techniques." Kind: evident.

## Row 5. LP20: one-way functions <=> mild average-case hardness of K^t

P1 [cited: LP20, PDF p. 10] "Theorem 3.1. The following are equivalent: (a) The existence of one-way
functions. (b) The existence of a polynomial t(n) > 0 such that K^t is mildly hard-on-average. (c) For
all constants d > 0, eps > 0, and every polynomial t(n) >= (1 + eps)n, K^t is mildly hard-on-average to
(d log n)-approximate." Adversaries are PPT (Definition 2.1, PDF p. 8: "for every PPT algorithm A").
P2, direction (b) => (a) (Theorem 4.1, PDF p. 11): the hypothesis "f is not weakly one-way" gives an
inverter A; [cited: PDF p. 11] "Our heuristic H_r(z) runs A_r(i||z) for all i in [n + c] ... and outputs
the length of the smallest program Pi output by A_r that produces the string z within t(n) steps." (a):
n + c calls on constructed instances, plus a check by running U. Nothing else.
P2, direction (a) => (c) (contrapositive: a heuristic H for K^t yields an inverter for every f):
1. Theorem 5.2 [cited: PDF p. 13]: "A(1^n, x) lets w <- H(x) and outputs 1 if w >= m(n) - (3/8) gamma log
   n and 0 otherwise." (a). The rest of the proof analyses A; Eq. (3) uses the code of G (the generator
   built from f), not the code of H: "G(s) can be represented by combining a seed s of length n with the
   code of G (of constant length)" (PDF p. 13). H's code never enters a description.
2. Theorems 5.5, 5.6, Lemma 5.2 (PDF p. 16-18) and Lemma 5.1's proof (Appendix A, PDF p. 22-23): security
   reductions "Consider the PPT A'(1^n, y) that samples sigma1, sigma2 ... and a guess z ..., and outputs
   A(1^n, sigma1||sigma2||z||[h_sigma2(y)])" (a), Goldreich-Levin [cited: Theorem A.4, GL89] (black-box,
   [from memory] for the GL reduction itself), leftover hash lemma (no adversary).
Classification: (a) only. Relativizes (354 sense): yes [by hand], at the level of the quoted uses; the GL
step is cited by the paper, not proved there.
Circuit statement [by hand]: one-way functions secure against polynomial-size circuits exist <=> K^t is
mildly hard on average for polynomial-size circuits (for the same polynomial ranges). (=>) and (<=) follow
because every reduction above maps an adversary of size S to one of size poly(S, n), with fixed coins
where the paper fixes "good randomness r". Not found stated in LP20 v1 (grep "non-uniform", "circuit",
"P/poly": only MCSP background) nor by one web search (Liu Pass one-way functions Kolmogorov complexity
non-uniform "non-uniform" OR "circuits" mildly hard on average K^t equivalence). Hub question 0f09df449bbd
already contains Lean drafts with circuit adversaries labelled by their author "my substitution, not
checked"; this row adds only that every use is of type (a), so the substitution is sound at the level of
the paper's arguments [by hand]. Kind: evident.
Related [from memory, not read]: Allender-Buhrman-Koucky-van Melkebeek-Ronneburger ("Power from random
strings") invert polynomial-time functions on average with oracle access to sets of random strings; the
oracle form of (a) => (c) is close to that.

## Row 6. HN26: a sharp characterization of Pessiland

P1 [cited: HN26, PDF p. 6] "Theorem 1.3. There exist functions l(n) = omega(1), eps(n) = o(1), and sigma(n)
= l(n)/polylog l(n) such that the problem Gap^{eps,gamma}_sigma Learn[l] is NP-hard under randomized
many-one reductions for every constant gamma in (0, 1)." Corollary 1.4 (PDF p. 6): DistNP not subseteq
HeurBPP <=> (Gap Learn[l], D) not in HeurBPP for some samplable D. "Theorem 1.5. For every constant
gamma in (0, 1), there exists a constant C such that ... the following are equivalent. There exists an
infinitely-often one-way function. (Gap^{eps,gamma}_sigma Learn[l], D) not in HeurBPP for sigma(n) := C .
l(n) and for some polynomial-time samplable distribution D. ..." The NO case is "For all programs h of
length at most s . sigma(n), Pr_{(x,b)~E}[h(x) = b] < 1/2 + gamma(n)/2" (PDF p. 6).
6(i) Corollary 1.4: the hypothesis "(Gap Learn, D) in HeurBPP" is used through the randomized many-one
reduction of Theorem 1.3 [cited: PDF p. 6] "Since this NP-hardness is proved by nonadaptive reductions, we
obtain some polynomial-time samplable distribution D (naturally induced by the reduction)". (a). The
oracle form holds with a heuristic oracle for (Gap Learn, D) [by hand, standard]; circuit form
"(Gap Learn, D) in Heur-P/poly => DistNP subseteq Heur-P/poly" [by hand] is average-case (kind 3). The
authors call Theorem 1.3 non-relativizing [cited: PDF p. 10] "In fact, Theorem 1.3 is non-relativizing
(see [Ko91; Hir22])", the standard notion.
6(ii) Theorem 1.5, Item 2 => Item 1 (Theorem 7.15, PDF p. 62-64): "If there is no infinitely-often
one-way function, then ... there exists a randomized algorithm that solves Gap^{eps,gamma}_{C.l}
Learn[l] on average". Uses of the inverter M:
1. [cited: PDF p. 62] "By Lemmas 7.5 and 7.7, there exist a randomized oracle machine h, a
   polynomial-time computable function f = {f_n}, and a constant c := c_gamma >= 1 such that for every
   large enough n in N, for every oracle I that inverts f_n and every m >= c . (s*(r) + log n), ..." (a);
   this part is already stated for every oracle.
2. NO-side argument [cited: PDF p. 64]: "Notice that T_n is recursively enumerable given n. Thus, the
   randomness w* in G_n ... satisfies that (i) K(w*) <= O(K(G_n)) = O(log n)" and "The description size
   of the hypothesis h^M(S^{i*}, -, 1^n) is at most K(w*) + K(i*) + |alpha_1| + ... + |alpha_m| +
   O(log n) <= ... <= (2c + 1) . s . l(n)". (c): the hypothesis h^M contains the code of M, and its
   description length is what the NO condition "for all programs h of length at most s . sigma(n)"
   measures. With an oracle I in place of M, h^I is an oracle program and T_n is no longer recursively
   enumerable from n, so the bound does not contradict the NO condition.
The authors state this themselves [cited: PDF p. 18]: "Our reduction above is nonadaptive but not
black-box, since it embeds the description of the inverter for the auxiliary-input function into the
learning algorithm. Nevertheless, it uses the inverter in an almost black-box manner, with the only
non-black-box aspect being the bound on the description size." and, for Theorem 1.5, "In this setting,
the inverter I_n for each f_n has description size O(log n)". Definition 7.2 (PDF p. 46) formalizes it as
a "description-restricted context-sensitive fixed-auxiliary-input nonadaptive (FAIN) reduction", correct
"for every (possibly inefficient) total Turing machine M".
6(iii) Item 1 => Item 3 (OWF => Gap Learn hard) [cited: PDF p. 62] "immediately follows from the
well-known fact that a pseudorandom function is constructed from any one-way function [GGM86; HILL99] and
it implies the average-case hardness of PAC learning": black-box (a) [from memory for GGM/HILL].
Classification: 6(i) (a), relativizes yes at the level of the reduction, kind 3/evident; 6(ii) (a) + (c),
does not relativize (354 sense) at the description-size step, stated by the authors, kind 2 (in print);
6(iii) (a), evident.

## Row 7. LMP26: worst-case hardness of Gap_p MK^tP (baseline, already non-uniform)

[cited: LMP26, PDF p. 26] "Corollary 5.2. Assume that there exists a constant eps > 0 such that E not
subseteq ioNTIME[2^{kn}]/2^{eps n} for every k in N. Then there exists a constant c such that the
following holds. Assume that for some constant alpha > 0, Gap_p MK^tP[n^{alpha/4c}, n^alpha] not in
ioP/poly for any polynomial p. Then DisjNP not subseteq BPP" and "We note that here the same conclusion
holds from the assumption that Gap_p MK^tP[n^{alpha/4c}, n^alpha] not subseteq P/poly."
Form: hypothesis already non-uniform (P/poly lower bound for the gap problem), plus a derandomization
hypothesis; conclusion uniform. The route: [cited: PDF p. 7] "Theorem 1.4 (Informal, Corollary 4.2) ...
there exists a function G ... which is an eps-conditional PRG secure against BPP/a(n) for a(n) ~
(l(n)/d(n))^{1/3}": adversaries with bounded advice, i.e. the code-in-description cost is paid by
bounding the advice.
The 354-type oracle reading fails and the authors say so [cited: PDF p. 5] "While Theorem 1.1 does not
provide a poly-time Turing reduction, it does provide (under the derandomization assumption) a
BPP-restricted reduction [Hir23]. A polynomial-time Turing reduction from a problem A to a problem B is
called BPP-restricted if its correctness is guaranteed for every oracle in BPP that solves B, rather than
for every oracle that solves B." and [cited: PDF p. 27, Remark 5.3] "However, the correctness of the
reduction is only promised assuming the oracle can be implemented by an efficient algorithm."
Classification: not re-derived (baseline); the authors' statement settles "no (354 sense), stated". Kind:
stated (baseline); it is also the formal name for the failing kind (BPP-restricted).

## Row 8. Hir18: non-black-box worst-case to average-case reduction (control)

P1 [cited: Hir18, p. 22] "Theorem 4.21. Let r : N -> N be any function such that for some constant c > 0,
for all large n in N, n - c sqrt(n log n) <= r(n) < n. Assume that (MINKT[r], D_KT) in Avg_{1/6m}P.
Then, for some function sigma(n, s) = s + O((log n) sqrt(s) + (log n)^2) and some polynomial tau, there
exists a zero-error randomized polynomial-time algorithm solving the search version of
Gap_{sigma,tau}MINKT." Corollary 4.23 (p. 24): "If DistNP subseteq AvgP then Gap_{sigma,tau}MINKT in
Promise-P". MINKT[r] := {(x, 1^t) | K^t(x) < r(|x|)} (Definition 4.14, p. 20).
P2: uses of the hypothesis.
1. Lemma 4.17 (p. 20-21): from the errorless heuristic M, "We define T so that T(x, 1^t) := 1 if
   M(x, 1^t) = 0; otherwise T(x, 1^t) := 0 ... By this definition, it is obvious that T in P." (a).
2. Proof of Theorem 4.21 (p. 22): "Applying Corollary 4.12 to T_{t1} and delta^{-1} = 3, we obtain a
   randomized polynomial-time oracle machine that, on input x of length n in N, 1^t, and with oracle
   access to T_{t1}, outputs a certificate d0 for K^{T_{t1}}_{t2}(x) <~ sigma(n, K^t(x))" (b): T is the
   distinguisher inside an oracle description; Corollary 4.12 (p. 19) and Theorem 4.11 (p. 18) are
   already stated for an arbitrary oracle T.
3. The step [cited: p. 22-23]: "By Lemma 4.19, we can efficiently transform the certificate d0 into a
   certificate d1 for K^T_{t3}(x) <~ sigma(n, K^t(x)) + O(log log t1), where t3 >= poly(t1, t2). Since T is
   solvable by a deterministic polynomial-time machine, by Lemma 3.9, we can efficiently transform the
   certificate d1 into a certificate d2 for K^{t4}(x) <~ sigma(n, K^t(x)) + O(log log t1)". Lemma 3.9
   [cited: p. 13]: "The following is the crucial lemma in which our proof is non-black-box. Lemma 3.9. Let
   T in P. Then there exists some polynomial p such that K^{t'}(x) <= K^T_t(x) + O(1) ..." and "the output
   of our non-black-box reduction will be a certificate for K^{t'}(x) which incorporates a source code of
   the errorless heuristic polynomial-time algorithm." (c): the code and running time of the heuristic
   enter K^{t4}, the measure that defines both MINKT[r] and the target Gap_{sigma,tau}MINKT.
4. Zero-error part (p. 23): "check if w in T^{=k}_{t'}" to find an r-random string (a); Lemma 4.20's PRG
   is unconditional.
Author's statements [cited: p. 10]: "we need a source code of the errorless heuristic algorithm in order
to have a short description for x. More importantly, in order to prove the correctness of our reductions,
we crucially exploit the fact that the oracle T is in P: The compressed program can be decoded in
polynomial time when T in P, but in the other case, the program may not be decoded efficiently." [cited:
p. 8] "most of our results do relativize. (One potential exception is Corollary 4.23, where we use a
nonrelativizing proof technique of [BFP05].) ... Under the same oracle, it follows from a relativized
version of Theorem 4.21 that Gap_{sigma,tau}MINKT^A is not NP^A-hard under P^A/poly-Turing reductions."
(standard notion). [cited: p. 9] "Open Question 2.1 ... NP subseteq coNP^A/poly for any oracle A that
satisfies the promise of Gap_{sigma,tau}MINKT."
Classification: (a), (b), (c). Does not relativize in the 354 sense, at Lemma 3.9 (p. 13) as applied on
p. 22-23. What survives: Theorem 4.11 / Corollary 4.12 as stated (oracle T, certificate for the
T-relative measure K^T); i.e. a gap between K^t and K^{T}_{poly}. No circuit statement follows by this
route (a circuit for T would enter the description). In print: yes, by the author. Kind 2 (the control
behaves as expected).

---------------------------------------------------------------------------------------------------

## 9. Across the rows [by hand]

- In every row where the easiness hypothesis feeds a reconstruction (DP or NW) argument (1a, 1b, 1d, 2a,
  6(ii), 7, 8, and 354's Theorem 34), the 354-type oracle reading works exactly when the description bound
  that the reconstruction produces is used only to SAMPLE witnesses (1a, 1b, 2a, 354): the sampler can
  carry the oracle. It fails when the bound must contradict the NO condition of a meta-complexity problem
  whose measure is oracle-free (1d, 8, 6(ii); 7 by the authors' remark). GHLLO-253 p. 8 states the
  mechanism of the second kind for its own proof; LMP26 p. 5 names the reductions of the second kind
  "BPP-restricted [Hir23]". A third pattern (1c, 2b): the oracle-relative bound from the Lemma 56-type
  step is fed into symmetry of information, whose proof needs that quantity oracle-free because it enters
  through the YES side of the same oracle. This is an observation over eight rows, not a theorem.
- The rows of the first kind conclude "NP subseteq BPP" from easiness of a problem whose YES side is in
  Sigma^P_2 or AM^SAT; their oracle readings make those problems NP-hard under randomized Turing reductions
  with one-sided error. Those of the second kind conclude easiness of a gap meta-complexity problem from
  average-case easiness (Heuristica-type statements), where Hir18 p. 8 shows that NP-hardness of the
  target under P/poly-Turing reductions would need non-relativizing techniques (standard notion).
  No conflict: our rows of the first kind never claim NP-hardness of Gap-MINKT, Gap-MINpnKT or Gap-MINpKT
  without the SAT oracle; Mild-Gap-MINpKT^SAT and Gap-Cond-MINnKT are, by the papers themselves, hard
  whenever NP is not in BPP.
- Promise oracles: in 1a, 1b and 2a the oracle may be any language that agrees with the promise problem on
  its promise. This corrects the scope of 354's remark "Nothing for gap or average-case versions": that
  remark is about Gap-MINnKT (gap in s), not about the promise versions that HLO and GHLLO-253 prove
  hard.

## 10. Searches

- Web 1 (row 1, 2): "Gap-Cond-MINnKT" OR "MINpnKT" NP-hard randomized reduction P/poly nondeterministic
  Kolmogorov -> HLO, HLO25b, GHLLO25, GK24 hits; no statement of (G1), (G2), (P1'), (P2').
- Web 2 (row 5): Liu Pass one-way functions Kolmogorov complexity non-uniform "non-uniform" OR
  "circuits" mildly hard on average K^t equivalence -> arXiv, ePrint 2020/423, CACM highlight, ePrint
  2023/1086; no non-uniform statement found.
- Local greps: as listed per row. Hub: question 0f09df449bbd thread read (hub/0f09df449bbd.json), not
  repeated.
