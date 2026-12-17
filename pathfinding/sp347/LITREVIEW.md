# LITREVIEW (side project 347), 2026-12-17

Literature pass for `pnp-tools/PATHFINDING.md` Section 9. Scope: re-read of the [S3]/[mem] statements in
Sections 0, 2, 3, 5, then a 2025-2026 pass for routes that reach NP. Proof complexity (project 345) and
gate elimination / magnification statements (project 346) were not redone.

Status labels: **[R]** refereed or accepted at a refereed venue; **[P]** preprint; **[C]** AI-claimed or
resting on an AI-lab preprint, no human check reported. No [P] or [C] item is used as a premise below.

Sources are in `papers/` (PDF + `.txt` from pdftotext; line numbers refer to the `.txt`). Listings and
blog pages are in `papers/search/`. Helper scripts are in `scripts/`.

What I could not open: Kannan 1982 and Buergisser 2000 (paywalled; verified through quoting papers and
the zbMATH review text); the Weis manuscript and the OpenAI/Anthropic preprints (they live in GitHub
repositories, which the brief excludes) - those are known here only through arXiv papers and blog posts
that cite them.

---

## (a) Verdict table for the re-read statements

| # | PATHFINDING statement | Verdict | Evidence |
|---|---|---|---|
| 0.1 | P = NP gives EXP = Sigma2-EXP, outside P/poly (Kannan) [mem] | **confirmed** (via a quoting source; original not opened) | Q1 |
| 0.2 | Barriers: relativization, natural proofs, algebrization [S3] | **confirmed** | Q2 |
| 0.3 | "(d) ... (4n gates today)" | **confirmed for the stated source; now contested by [C] claims** | TR26-260 rev. 1 abstract: "We give a 4n-O(log(n)) lower bound ... over the B_2 basis computing an explicit Boolean function F in P"; see N1 |
| 2.1 | Liu-Pass: OWF iff K^t mildly hard on average for some polynomial t [S3] | **confirmed**; holds for every polynomial t(n) >= (1+eps)n | Q3 |
| 2.2 | Hirahara FOCS 2022: partial MCSP NP-hard under randomized reductions [S3] | **confirmed** | Q4 |
| 2.3 | Ilango TR23-165: SAT reduces to MCSP relative to a random oracle [S3] | **confirmed, with precision**: the target is MCSP for circuits with oracle gates for O; the reduction is P/poly (uniform given O), from approximate hypergraph vertex cover | Q5 |
| 2.4 | Hirahara-Nanashima TR26-052: "within about l" vs "O(l)" [S3] | **confirmed; exact factors** l/polylog(l) vs O(l); the OWF side is an infinitely-often OWF | Q6 |
| 2.5 | Liu-Mazor-Pass TR26-051: hardness of Gap-pMK^tP gives a hard disjoint NP pair, barrier to NP-completeness [S3] | **confirmed**; exact premise: Gap_pMK^tP[n^(alpha/4c), n^alpha] not in P/poly for every polynomial p, plus E not in ioNTIME[2^(kn)]/2^(eps n); conclusion DisjNP not in BPP | Q7 |
| 2.6 | NP-hardness of total MCSP under deterministic reductions would separate classes (Murray-Williams) [mem] | **confirmed; exact**: poly-time reductions => EXP != NP ∩ P/poly, hence EXP != ZPP; logtime-uniform AC0 reductions => NP not in P/poly and E not in i.o.-SIZE(2^(delta n)) | Q8 |
| 2.7 | "Worst-case to average-case reductions must be non-relativizing (GHLLO TR26-253)" [S3] | **corrected**: the theorem is about PH, not NP, and about one implication: Gap-MINpKT^PH in prBPP => Mild-Gap-MINpKT^PH in prBPP. That implication is equivalent to excluding PH-Heuristica, and an oracle makes it fail | Q9 |
| 2.8 | "NP-hardness of total MCSP ... nothing in 2025-26 changes this" (S3 1.4, carried into Sec. 2) | **corrected**: Hirahara-Ilango FOCS 2025 [R] gives conditional NP-hardness of constant-gap MCSP under quasipolynomial-time Turing reductions; Hu-Lu-Oliveira CCC 2026 [R] gives MINnKT in BPP iff NP ⊆ BPP unconditionally | N4, N5 |
| 3.1 | Buergisser 2000: #P not in P/poly gives VP != VNP over C under GRH; converse unknown [S3] | **confirmed and sharpened**: VP_k = VNP_k => NC/poly = PH/poly. GRH is needed only in characteristic 0; for finite fields it is unconditional. So NP not in P/poly => VP_F != VNP_F for finite F with no hypothesis | Q10 |
| 3.2 | Kabanets-Impagliazzo and the 2026 low-degree PIT dichotomy have an algebraic branch [S3] | **confirmed** | Q11 |
| 3.3 | Occurrence obstructions cannot separate (Ikenmeyer-Panova; Buergisser-Ikenmeyer-Panova) [S3] | **confirmed, with scope**: only occurrence obstructions for determinant vs padded permanent are excluded; multiplicity obstructions are explicitly not | Q12 |
| 3.4 | "rank methods (Kush TR26-043; GGLST TR26-277)" as barriers [S3] | **Kush confirmed** (unconditional, for multilinear ABPs only). **GGLST corrected**: mainly a provability result (rank-based bounds formalize in VNC^2; PCR cannot prove them); a barrier only under an algebraic Krajicek-Razborov conjecture | Q13 |
| 3.5 | "a Boolean analogue of the claimed technique. No source claims one" [S3 C.3] | **corrected (out of date)**: a Boolean consequence is claimed since 25 Nov 2026: Omega(N (log N)^eta) fan-in-2 circuit size for list distinctness [C], extended to SAT on unit clauses [C] | N1 |
| 5a.1 | formulas n^(3-o(1)) [S3] | **confirmed** (De Morgan basis, Andreev's function, in P) | Tal TR14-048 abstract, lines 9-25: Andreev's function "which is in P, has formula size at least" n^3 over polylog factors, "the best known lower bound for functions in P" |
| 5b | Atserias-Mueller 2604.25251: S^1_2 consistent with EXP not in P/poly; open: NP [S3] | **confirmed**; the formal Question they pose is for PSPACE | Q14 |
| 5c | ETH refuted: independent Mazor-Pass TR26-347; refutations give only E^NP not in linear size [S3] | **confirmed** as a statement about the sources ([P]/[C]); the implication is JMV Cor. 2-3 [R] | Q15 |
| 5d | "Wire lower bounds for E^NP (TR26-167, not read)" | **confirmed after reading the abstract**: almost-everywhere n^3/polylog wire bounds against SYM∘THR and THR∘THR for one language in E^NP; single author, [P]. Not NP | Q16 |
| line 5 | "I know of no line stronger than 4" | **incomplete**: three lines were missing (negation-limited circuits, KRW composition, Karp-Lipton/fixed-polynomial bounds) and 5a has new [C] content | N1-N3, N6, N7 |

### Quotes (sentence before / quote / sentence after)

**Q1. Kannan.** Aaronson-Wigderson, ECCC TR08-005, proof of Theorem 3.17 (`eccc_TR08-005.txt` 883-893).
Before: "Hence we also have Sigma_2^P ⊆ MA by Toda's Theorem [39], and hence Sigma_2^EXP ⊆ MA_EXP by padding."
Quote: "But Kannan's Theorem [23] tells us that Sigma_2^EXP ⊄ P/poly". After: "so MA_EXP ⊄ P/poly" (relativized
symbols dropped by me). The step P = NP => PH = P => Sigma_2^EXP = EXP by padding is standard and is my own
addition; the map's conclusion (NEXP ⊄ P/poly follows from P = NP, so it cannot imply P != NP unless it is
itself false) is correct.

**Q2. Barriers.** TR08-005 abstract, first sentences: "Any proof of P != NP will have to overcome two barriers:
relativization and natural proofs. Yet over the last decade, we have seen circuit lower bounds ... that
overcome both barriers simultaneously." ... "we show that almost all of the major open problems - including
P versus NP, P versus RP, and NEXP versus P/poly - will require non-algebrizing techniques."

**Q3. Liu-Pass**, arXiv 2009.11514v1 (`arxiv_2009.11514.txt` 102-120). Before: "Our main result shows that the
existence of OWFs is equivalent to mild average-case hardness of K^poly. ..." Quote: "Theorem 1.1. The
following are equivalent: • One-way functions exist; • K^poly is mildly hard-on-average." After: "In fact, our
main theorem is stronger than stated: we show that for every polynomial t(n) >= (1 + eps)n, where eps > 0 is
a constant, mild average-case hardness of K^t is equivalent to the existence of one-way functions."
Definition (96-100): mildly HoA = "there exists some polynomial p(·) > 0 such that every PPT fails in
computing K^t(·) for at least a 1/p(·) fraction of n-bit strings x for all sufficiently large n".
Direction: equivalence. OWF => P != NP is the only step toward NP; its converse is open.

**Q4. Hirahara**, ECCC TR22-119 (`eccc_TR22-119.txt` 16-28, 294-300). Abstract, before: "We also make progress on
another long-standing open question of showing NP-hardness of the Minimum Circuit Size Problem (MCSP)."
Quote: "We prove NP-hardness of the partial function variant of MCSP as well as other meta-computational
problems, such as the problems MKTP* and MINKT* of computing the time-bounded Kolmogorov complexity of a
given partial string, under randomized polynomial-time reductions." After: "Our proofs are algorithmic
information (a.k.a. Kolmogorov complexity) theoretic." Theorem 1.2 opens "Under randomized polynomial-time
one-query reductions, it is NP-hard to distinguish the following two cases, given a partial function
f : {0,1}^n -> {0,1,*} ...".

**Q5. Ilango**, ECCC TR23-165 abstract (`eccc_TR23-165.txt` 19-25). Before: "We give, in our view, the strongest
evidence yet that MCSP is in fact NP-complete." Quote: "Specifically, we show that, with probability one,
there is a P/poly reduction from the NP-hard problem of approximating vertex cover on hypergraphs to MCSP on
circuits that have access to a uniformly random oracle O (the reduction can be made uniform if it is given
access to O)." After: "This resolves an open question of Huang, Ilango, and Ren (STOC 2023), who conjectured
such a reduction exists."

**Q6. Hirahara-Nanashima**, ECCC TR26-052 rev. 1, abstract (`eccc_TR26-052.txt` 13-19). Before: "In this paper,
we present the first 'sharp' characterization of Pessiland:" Quote: "• NP is hard on average if and only if
the minimum description length of programs in agnostic learning is hard to approximate on average with an
approximation factor l/polylog(l), where l is a new complexity measure of a distribution called advice
complexity of sampling. • A one-way function does not exist if and only if the minimum description length of
programs in agnostic learning is easy to approximate on average with an approximation factor O(l)." After:
"In particular, Pessiland is ruled out if and only if the small quantitative gap in approximation factors
l/polylog(l) and O(l) is closed." Theorem 1.5 (251-258) states the OWF side for "an infinitely-often one-way
function". Accepted to STOC 2026 (STOC list) => [R].

**Q7. Liu-Mazor-Pass**, ECCC TR26-051 (`eccc_TR26-051.txt` 182-200). Before: "We show that worst-case hardness
of GapMK^tP implies hardness of DisjNP." Quote: "Theorem 1.1 (Informal, Corollary 5.2). Assume that there
exists a constant eps > 0 such that E ⊄ ioNTIME[2^(kn)]/2^(eps n) for every k ∈ N. Then there exists a constant
c such that the following holds. Assume that for some constant alpha > 0, Gap_pMK^tP[n^(alpha/4c), n^alpha] ∉
P/poly for any polynomial p. Then DisjNP ⊄ BPP." After: "It is widely believed that NP-complete languages
cannot be inside NP ∩ coNP - indeed, if they were, the Polynomial Hierarchy would collapse." [P].

**Q8. Murray-Williams**, ECCC TR14-164 (`eccc_TR14-164.txt` 131-145). Before: "Nevertheless, we can still prove
interesting complexity consequences assuming the NP-hardness of MCSP under these sorts of reductions."
Quote: "Theorem 1.2 If MCSP is NP-hard under polynomial-time reductions, then EXP != NP ∩ P/poly.
Consequently, EXP != ZPP." and "Theorem 1.3 If MCSP is NP-hard under logtime-uniform AC0 reductions, then
NP ⊄ P/poly and E ⊄ i.o.-SIZE(2^(delta n)) for some delta > 0. As a consequence, P = BPP also follows." After:
"That is, the difficulty of computing circuit complexity would imply lower bounds, even in the most general
setting". Note Theorem 1.3 is itself an implication INTO NP ⊄ P/poly (a hardness result for MCSP under very
weak reductions would prove it); it is a reason the reduction is hard to find, not a route.

**Q9. GHLLO**, ECCC TR26-253 (`eccc_TR26-253.txt` 178-222). Quote: "Theorem 1.1 (Main Equivalence). The
following statements are equivalent: 1. (Exclusion of PH Heuristica). DistPH ⊆ AvgBPP => PH ⊆ BPP.
2. (Gap Reduction for pK^PH). Gap-MINpKT^PH ∈ prBPP => Mild-Gap-MINpKT^PH ∈ prBPP." Before Theorem 1.3:
"We finish with a proof that the implication between the two meta computational tasks in Theorem 1.1
(Item 2) cannot be established by relativizing techniques alone." Quote: "Theorem 1.3 (Relativization
Barrier). There is an oracle O such that Gap-MINpKT^(PH^O,O) ∈ prBPP^O but Mild-Gap-MINpKT^(PH^O,O) ∉ prBPP^O."
After: "Thus, in a relativized world, the standard gap problem can be easy even while the mild gap problem
remains hard." [P].

**Q10. Buergisser 2000** (TCS 235:71-88). The paper is paywalled; the zbMATH review text (= the abstract;
`buergisser2000_mardi.html`) reads: before: "We identify the Boolean parts of Valiant's algebraic complexity
classes VP_k and VNP_k as familiar nonuniform complexity classes." Quote: "As a consequence, we obtain rather
strong evidence for Valiant's hypothesis: if it were wrong, then the nonuniform versions of NC and PH would
be equal. In particular, the polynomial hierarchy would collapse to the second level. We show this for fields
of characteristic zero and finite fields; in the first case we assume a generalized Riemann hypothesis."
After: "The crucial step in our proof is the elimination of constants in k, which relies on a recent method
proposed by P. Koiran". Two quoting sources agree: CGGM arXiv 2611.07972 (`.txt` 586-588): "Buergisser [Bür00]
showed that, over a field of positive characteristic, VP = VNP implies P/poly = NP/poly = PH/poly. In
characteristic zero, the same implication is known only under the Generalized Riemann Hypothesis."; and
Buergisser's own survey arXiv 2406.06217 (`.txt` 1191-1194): "In [Bür00b] it was shown that this implies
#P ⊆ P/poly, under the Generalized Riemann Hypothesis". Direction: VP_k = VNP_k => Boolean collapse;
contrapositive: Boolean separation => VP_k != VNP_k. Nothing is known from VP != VNP to a Boolean statement.
(The survey also writes "NP ⊄ BPP implies VP_C != VNP_C, under the generalized Riemann hypothesis" at
1277-1278; that is a uniform-looking phrasing I could not check against the original. Use the nonuniform
form.)

**Q11. KI / CGGM.** arXiv 2611.07972 (`.txt` 174-180, 261-270, 526-527): "Theorem 1.1 ([KI04, KvMS12, AvM11]).
Assume that PIT_Z ∈ NSUBEXP. Then at least one of the following holds: 1. NEXP ∩ coNEXP ⊄ P/poly;
2. PERM ∉ VP_Z, and hence VP_Z != VNP_Z." "Theorem 1. At least one of the following holds: 1. NE ⊄
SIZE[2^n/(2n)]; 2. VP^0_Z != VNP^0_Z." After: "We remark that replacing NE even by NTIME[2^o(n)] in the Boolean
circuit lower-bound alternative of Theorem 1 would already yield the unconditional separation
VP^0_Z != VNP^0_Z." [P].

**Q12. GCT no-go.** Buergisser-Ikenmeyer-Panova, arXiv 1604.06431v3, abstract (`.txt` 6-19). Before: "In that
paper it was also proposed to separate these orbit closures by exhibiting occurrence obstructions, which are
irreducible representations of GL_{n^2}(C), which occur in one coordinate ring of the orbit closure, but not
in the other." Quote: "We prove that this approach is impossible." After: "However, we do not rule out the
general approach to the permanent versus determinant problem via multiplicity obstructions as proposed in
[37]." Ikenmeyer-Panova, arXiv 1512.03798v2, abstract: "We prove that in the geometric complexity theory
program the vanishing of rectangular Kronecker coefficients cannot be used to prove superpolynomial
determinantal complexity lower bounds for the permanent polynomial." Both [R] (FOCS 2016 / JAMS; Adv. Math.).

**Q13. Rank-method items.** Kush, ECCC TR26-043, abstract (`.txt` 20-24). Before: "All known multilinear lower
bounds rely on the min-partition rank method, and the best bounds against mABPs have remained quadratic".
Quote: "We show that the min-partition rank method cannot prove superpolynomial mABP lower bounds: there
exists a full-rank multilinear polynomial computable by a polynomial-size mABP." After: "This is an
unconditional barrier: new techniques are needed to separate mVBP from higher classes in the multilinear
hierarchy." [P]. GGLST, ECCC TR26-277, abstract (`.txt` 17-27). Before: "We demonstrate that while algebraic
circuit lower bounds are hard for somewhat weak proof systems such as Polynomial Calculus Resolution (PCR),
contemporary lower bounds are efficiently provable in proof systems and bounded arithmetic theories
corresponding to NC^2 ...". Quote: "Under an algebraic analogue of the Krajicek-Razborov conjecture, our
results suggest that proving superpolynomial lower bounds for general algebraic circuits will require
stronger reasoning than that used in the rank-based proofs studied here." After: "Specifically, we show the
following." [R per S3: LICS 2026; not re-checked.]

**Q14. Atserias-Mueller**, arXiv 2604.25251v1 (`.txt` 14, 47-49, 1465-1467). Abstract: "We prove that the
bounded arithmetic theory S^1_2 is consistent with EXP ⊄ P/poly." Intro, before: "This is one of the main
motivations for bounded arithmetic from the perspective of computational complexity." Quote: "Concerning
circuit lower bounds, the central open question is whether S^1_2 can be proved consistent with
super-polynomial circuit lower bounds for NP, i.e., NP ⊄ P/poly." Conclusion: "We achieved EXP in place of NP
but lowering this to PSPACE is still open: Question. Is S^1_2 ∪ 'PSPACE ⊄ P/poly' consistent?" [P]. The
abstract also says: "Finally, we give magnification results for the hardness of proving almost-everywhere
versions of these lower bounds" - the only new magnification statement I found for 2026 (see N9).

**Q15. ETH items.** Mazor-Pass, ECCC TR26-347, abstract: "We here provide an alternative elementary and
self-contained proof for the refutation of ETH. In more detail, we show how to count satisfiable assignments
to a 3SAT formula in subexponential time in the number of clauses. Together with the classical sparsification
lemma of Impagliazzo, Paturi, and Zane (JCSS 2001), this gives an alternative proof that ETH is false." [P].
JMV arXiv 1311.3171 (`.txt` 104-135): "Corollary 2. For each of the following classes C, if the
satisfiability of circuits in C can be solved in time 2^n/n^omega(1) then there is a problem f ∈ E^NP that is
not solvable by circuits in C: (1) linear-size circuits, ..." and "Corollary 3. In Items (1), (2), and (3) of
Corollary 2 we can substitute, respectively, the following assumptions: (1') The exponential time hypothesis
(ETH) [IP01] is false ...". Between them: "But to do so for classes (1)-(3), one would need a strengthening
of [IKW01] to linear-size circuits, which we raise as an open problem." [R]. Status on 17 Dec: I found no
verdict from the Impagliazzo-Paturi-Williams group and no reported error; blogs treat the refutation as
accepted (Fortnow 16 Dec lists it among the year's results). Still not refereed.

**Q16. TR26-167** (Nag, single author, industry affiliation; [P]). Abstract: "We prove an almost-everywhere
near-cubic wire lower bound for a language in E^NP. For every fixed c > 0, there is one language F_c ... such
that, at every sufficiently large input length n, no SYM∘THR circuit with at most b n^3/log^10 n wires and no
THR∘THR circuit with at most b n^3/log^12 n wires has agreement at least 1/2 + n^(-c) with (F_c)_n."

---

## (b) New items, ranked by relevance to reaching NP

Searches run: ECCC 2025 and 2026 full listings (215 + 376 reports, titles read, about 60 abstracts read);
arXiv API, cs.CC, keyword queries for 2025-2026 and the full cs.CC list from 1 Dec to 17 Dec 2026; accepted
lists of STOC 2026, FOCS 2026, CCC 2026, ITCS 2026 (ITCS 2027 list not found online); Fortnow-Gasarch,
Aaronson and Viola blogs to 16 Dec. Not repeated from SCOUT3 / litsearch-*: everything they list.

### N1. Superlinear Boolean circuit lower bounds from tensor-network "volume" [C] - affects 5a, Section 3, Section 0(d)

- Sources. Zhou, "Asymptotic Spectral Geometry and the Complexity of Tensors", arXiv 2611.38525v3 (28 Nov
  2026; single author, 160 pages, [P] resting on [C]); it cites Weis, "The list-distinctness theorem behind
  omega = 9/4 implies superlinear Boolean circuit lower bounds", manuscript of 25 Nov 2026 "and formalization
  repository" (not opened), which uses OpenAI, "The matrix multiplication exponent is nine fourths"
  (24 Nov 2026) [C]. Secondary: Fortnow, 16 Dec: "the tight omega = 2.25 exponent for matrix multiplication
  with its hidden n(log n)^alpha Boolean circuit lower bound for element distinctness"; Viola, 24 Nov (edit):
  "for boolean functions in P such as element distinctness (!) the argument gives a circuit lower bound of
  n log^c n. These consequences are not spelled out in the paper but are just a prompt away".
- Exact statements (Zhou, `arxiv_2611.38525.txt` 1017-1033, 8333-8340, 8451-8456):
  "Theorem 1.16 (superlinear Boolean circuit lower bounds). All lower bounds below are for arbitrary Boolean
  gates of fan-in at most two and unrestricted fan-out. There exists eta > 0 such that a logspace-uniform AC0
  language requires Omega(N (log_2 N)^eta) gates for all sufficiently large input lengths N. In particular,
  P ⊄ SIZE(O(N)). There exists eta_0 > 0 such that, for every sufficiently large integer h, satisfiability of
  m = 2^(h+1) unit clauses with (2h + 1)-bit variable names requires Omega(M (log_2 M)^eta_0) gates, where
  M = m(2h + 2) is the encoding length ... The same bound holds for promise-USAT ... Both bounds extend to
  width-three clauses allowing repeated literals". Before: the paragraph defining exact trivalent bit networks
  ("A size-s Boolean circuit on N input bits gives an exact trivalent bit network of volume O(s + N)").
  After: "Weis's proof of the first assertion [Wei26] uses the network bound for list distinctness in
  [Ope26d]. For SAT, we encode the verification of a tagged permutation of a list by satisfiability instances
  of linear encoding size".
- Direction: a lower bound on the "volume" of exact tensor networks for the truth tensor => a circuit size
  lower bound (Lemma 7.15: circuit of size s => network of volume O(s + N)). It is a direct lower bound, not
  an implication between open statements.
- What it is not. The SAT statement is for instances made of unit clauses (or width 3 with repeated
  literals): on these, SAT is a polynomial-time problem of the list-distinctness kind. So it is a lower bound
  for a P-subproblem inside a SAT encoding; it uses nothing about NP. The paper's own open problem says so:
  "Problem 8.7 ... yield an unconditional general Boolean circuit size lower bound Omega(N^(1+eps)) for some
  fixed eps > 0 and some explicit language in NP? ... A longer-term target is a superpolynomial lower bound
  for such a language, which would imply NP ⊄ P/poly". The gain is below one log factor (Viola: "For boolean
  functions they are not even a log factor"). Fortnow-Gasarch 29 Nov: for matrix multiplication itself "There
  is no proof of a lower bounds for Boolean circuit".
- Status: [C]. AI-lab base theorem, consequence derived by third parties, one unrefereed 160-page preprint.
  No human verification found. Not a premise.
- Meaning for PATHFINDING. If it holds: (i) Section 0(d) and 5a "4n gates today" are superseded - the first
  superlinear bound for an explicit function in P (hence in NP) against general fan-in-2 circuits; (ii) the
  GHKK gate-elimination barrier is bypassed by a different method, so 5a's "smallest real progress:
  (4+eps)n" is the wrong target; (iii) Section 3's "no source claims a Boolean analogue" is false: the same
  asymptotic-spectrum family is claimed to give Boolean bounds, at N polylog scale; (iv) the natural-proofs
  question is open (Viola: "The techniques, as written, dont' seem to give a natural-proof test"). A bounded
  task follows: read Zhou Section 7.3 (Lemma 7.15, 7.16, Theorem 7.17, 7.22; about 10 pages) and state Lemma
  7.15 on the hub's circuit type. Reading the Weis repository needs the user's yes (third-party).

### N2. Negation-limited circuits: an exact equivalence with NP ⊄ P/poly, gap O(log log n) NOT gates [P] - new line

- Source. Kardes, "Nearly Optimal Negation Bounds for Monotone Boolean Functions", arXiv 2612.00464 = ECCC
  TR26-354 (30 Nov 2026; single author, human-written; AI statement: one connection suggested by ChatGPT).
  Related: Cruz, ECCC TR26-361 (5 Dec) [P]; Cavalar et al., "Negations are powerful even in small depth",
  STOC 2026 [R].
- Exact statements (`arxiv_2612.00464.txt` 118-165, 771-772). Fisch(n) = ceil(log2(n+1)) (Fischer: every
  language in P/poly has polynomial-size circuits with at most Fisch(n) NOT gates).
  "Theorem 1.2. (i) There is an explicit single-output monotone Boolean function family defining an
  NP-complete language such that every polynomial-size circuit family computing it uses at least
  log n - (2 + o(1)) log log n NOT gates for all sufficiently large n. (ii) Every polynomial-size circuit
  family deciding whether an m-vertex graph contains a clique of size ceil(m/2) uses at least
  log m - (4 + eps) log log m NOT gates for all sufficiently large m."
  "Theorem 1.3. For every fixed integer c >= 1, every monotone Boolean function family in P/poly has
  polynomial-size circuits using at most ceil(log n) - c NOT gates for all sufficiently large input lengths
  n." After: "Hence a superpolynomial size lower bound for a monotone function family in NP at any fixed
  additive distance below Fischer's bound would imply NP ⊄ P/poly."
  "Theorem 1.4. (i) There is an explicit single-output Boolean function family (F_n) defining an NP-complete
  language such that, for every sufficiently large n, the minimum number of NOT gates needed to compute F_n
  is Fisch(n) - 2. Furthermore, every circuit computing (F_n) using only Fisch(n) - 2 gates has size at least
  2^(Omega~(n^(1/4))). (ii) The statement NP ⊄ P/poly is equivalent to the existence of a single-output Boolean
  function family in NP whose circuit complexity with at most Fisch(n) - 1 NOT gates is finite at every input
  length but not polynomially bounded."
- Direction: both ways for 1.4(ii) (an iff); 1.3 gives lower bound at ceil(log n) - c negations for a
  monotone NP family => NP ⊄ P/poly. Known unconditionally: superpolynomial size up to
  log n - O(log log n) negations.
- Status: [P], two weeks old, acknowledges feedback from Jukna, Cavalar, Grochow. Not a premise. The older
  facts it builds on (Fischer 1975, Markov 1958, Amano-Maruoka 2005) are refereed.
- Meaning. A route that reaches (b) NP ⊄ P/poly through an equivalence with a concrete combinatorial
  statement, and where the open gap is quantified: O(log log n) NOT gates for monotone NP-complete families.
  It is a magnification-type statement (the last negations carry all of P/poly), so expect the same kind of
  wall; I found no stated barrier specific to it. It is Lean-friendly (Fischer's and Markov's theorems,
  inversion complexity are finite combinatorics) and exactly computable at small n. Add as a new line 5e.

### N3. KRW program: the Dinur-Meir 1-out-of-k conjectures proved [P] - line (c), formulas / NC1

- Source. Chukhin-Kulikov-Mihajlin-Smal, "Solving One of Many Instances Is Almost as Hard as Solving One",
  arXiv 2611.36230 = ECCC TR26-348 (26 Nov 2026; AI methodology statement: ChatGPT and Codex used).
- Exact statement (`arxiv_2611.36230.txt` 125-127): "Theorem 1.1. For every total F : A × B -> {0,1} with
  |A|, |B| <= 2^n, and every 1 <= k <= min{|A|, |B|}, CC(F) <= CC(choose^k_F) + O(log k + log n)." Before: the
  definition of choose^k_F. After: "Previously, the best bound for general F was CC(F) <=
  O((CC(choose^k_F) + log n)^2) [FKNN95]." Also: for U_m ⋄ KW_g every g has a core on which the restricted
  game needs D(g) - O(log n) bits; and a refutation (Theorem 1.8) of Dinur-Meir Conjecture 9.4 in the form
  uniform over n.
- Direction: these are steps inside the KRW program; KRW conjecture => P ⊄ NC1 (abstract: "the KRW
  conjecture ... which would imply P ⊄ NC1"), which gives NP ⊄ NC1. No implication to NP ⊄ P/poly.
- Status: [P]. Meaning: the formula-depth line is live and partly negative (one Dinur-Meir conjecture
  refuted). It reaches only (c). Worth one line in Section 5; no ranking effect.

### N4. Hirahara-Ilango, FOCS 2025: conditional NP-hardness of gap-MCSP [R] - Section 2

- Source: "NP-hardness of the Minimum Circuit Size Problem from Well-Studied Assumptions", FOCS 2025,
  pp. 1648-1664, doi 10.1109/FOCS63196.2025.00087. I did not obtain the paper; the statement below is as
  described in Goldberg-Juvekar-Kabanets, ECCC TR26-091 (`eccc_TR26-091.txt` 103-106, 330-336) [P]:
  "Their main result is that (a certain gap version of) MCSP is NP-hard under quasipolynomial-time
  non-adaptive Turing reductions, if one makes a number of very strong (albeit plausible) assumptions from
  complexity theory and cryptography." Assumptions as listed there: "(1) there exist subexponentially secure
  non-interactive witness indistinguishable proof systems (NIWIs) for SAT, (2) coNP requires
  subexponential-size nondeterministic circuits for almost all input lengths, and (3) P^NP/poly requires
  (deterministic) circuits of close to maximum size delta 2^n/n".
- Direction: assumptions (which already include NP != coNP-type lower bounds) => NP-hardness of gap-MCSP.
  It cannot yield P != NP: its hypotheses are stronger.
- Meaning: corrects "nothing in 2025-26 changes this" and the map's "smallest real progress" for Section 2.
  It supports the Section 2 judgement (equivalences between open statements) rather than changing it.
  TR26-091 itself: under subexponential iO and no i.o.-subexponentially-optimal proof system, Implicit-MCSP
  and total PAC learning are NP-hard under half-Levin but provably not under Levin reductions; the two
  assumptions together "imply NP ⊄ io-SIZE[2^(n^o(1))]" (abstract; exponent read from a garbled superscript) - again hypotheses above the target.

### N5. Hu-Lu-Oliveira, CCC 2026: MINnKT ∈ BPP iff NP ⊆ BPP [R] - Section 2

- Source: "Hardness of Computing Nondeterministic Kolmogorov Complexity", ECCC TR25-203, CCC 2026.
- Exact statement (`eccc_TR25-203.txt` 168-171): "Theorem 1 (Characterizing NP ⊄ BPP by the Worst-Case
  Hardness of nK^t). The following equivalence holds. MINnKT ∈ BPP <=> NP ⊆ BPP." Before: "We are ready to
  state the main result of this paper." After: "Recall that it is a longstanding open problem to show the
  hardness of MINKT [Ko91]. ... this result provides the first non-conditional, non-oracle, non-partial
  version of a natural meta-computational problem whose hardness characterizes NP ⊄ BPP."
- Direction: iff, unconditional. Meaning: the first total meta-complexity problem whose worst-case hardness
  is exactly NP ⊄ BPP; a cleaner statement card than partial MCSP. It restates the target, it does not
  approach it. Companion [P]: GHLLO TR25-215 (R_nKt lower bounds against NTIME[2^o(n)] ∩ coNTIME[2^o(n)]).

### N6. "The Ultimate Karp-Lipton Collapse" [P] - route (b) by contradiction

- Source: Hirsch-Volkovich, ECCC TR26-328 (7 Nov 2026); Hirsch-Volkovich-Williams, ECCC TR26-250 rev. 2 [P].
- Exact statement (`eccc_TR26-328.txt` 249-276): "Theorem 1 ... (2) If NP ⊆ P/poly, then PH = OM = OUM." and
  "Theorem 2 (Corollary 3.11). If NP ⊆ P/poly, then PH = OMIN = OL^P_2." After: "As OL^P_2 ⊆ P/poly, Theorem 2
  also implies that NP ⊆ P/poly iff NP ⊆ OL^P_2 iff PH = OL^P_2". Also: "Fixed-polynomial lower bounds for OM
  remain open"; OMIN has them (TR26-250: "We prove that OMIN contains hard functions against fixed-polynomial
  size circuits").
- Direction: NP ⊆ P/poly => collapse. To prove NP ⊄ P/poly this way one needs PH != OL^P_2, itself open.
  Meaning: the sharpest current form of the Karp-Lipton route and of fixed-polynomial lower bounds near NP
  (NP ⊄ SIZE(n^k) is still open). Reading only.

### N7. Other explicit-bound items for 5a (not in 346's brief)

- Yianni-Allahyar, arXiv 2611.30887 (23 Nov 2026) [P, Lean claimed]: "(17/7)n - O(n log log n/log n) gates
  over the full two-input Boolean basis" for "a specified binary encoding of 3-SAT" (m = 2^w - 1 clauses over
  m variables, n = 3m(w+1) bits). A bound for an NP-complete language itself; below the 4n record for P.
- Braulov-Chukhin-Kulikov-Levitskii-Levtsov-Mihajlin-Smal, arXiv 2612.22834 (14 Dec 2026) [P]:
  multiplicative complexity "C_∧(f_n) >= (3/2)n - O(log n) for an explicit family ... in P" (k-directional
  affine dispersers), first improvement over n - 1 since 1987-88; multi-output (5/2)n - O(log n).
- Tomar, arXiv 2612.00720v5 (1 Dec 2026; single author, 144 pages) [P, parts conditional on [C]]:
  unconditional claims at the ACC/THR frontier - MOD_q needs 2^Omega(n) gates in MOD_m∘MOD_m' circuits for q
  coprime to mm'; "Boolean inner product, an AC0 function, needs 2^Omega(n) gates in SUM∘ETHR and MOD_p∘THR
  circuits with arbitrary weights". Functions in P; no NP content. The linear-circuit bounds assume an OpenAI
  preprint.
- Cao-Qi-Wang, arXiv 2612.21418 (14 Dec 2026) [P resting on [C]; Lean claimed]: "IP ∈ PSPACE^cc \ PH^cc" via
  "R_{H_n}(2^sqrt(n)) > N^2/512" (Razborov rigidity of Walsh-Hadamard, characteristic != 2). Uses OpenAI's
  Euclidean tensor preprints. If true it settles a 1986 question; it gives no Valiant-regime rigidity
  (Theorem 1.2: exponent 1 + sqrt(1 - alpha^2) tends to 1 as alpha -> 1) and no NP statement.
- Refereed 2026 frontier items already in SCOUT3 or D1, unchanged: Chen-Tal-Wang THR∘THR (STOC 2026);
  Cavalar et al. monotone matching (STOC 2026); Ren-Williams (FOCS 2026).

### N8. Proof complexity, new since D1 (17 Dec): nothing

D1 Section 7 already has Xiao 2612.22450, Uezato-Sonoda 2612.06123, Khaniki-Pich-Sokolov ("Efficient
adversaries", now CCC 2026 [R]), Arteche 2612.22676. FOCS 2026 adds as [R]: de Rezende-Engstrom-Ghannane-
Risse (TR26-078), Arteche-de Rezende-Khaniki-Risse, Li-Ren-Zhong. No Frege or Extended Frege lower bound
claim found.

### N9. Lines checked with no new route to NP

- Hardness magnification: no 2025-2026 paper besides Atserias-Mueller 2503.24061 (project 346) and the
  magnification section of Atserias-Mueller 2604.25251 (hardness of proving a.e. lower bounds; Q14).
- Range avoidance / explicit constructions: Li-Yang 2612.15900, Hitchcock TR26-068, Korten-Santhanam
  TR25-104; all at E^NP / S_2E scale. Nothing for NP.
- TFNP: Ghentiyala-Korten-Pitassi TR26-319 (WeakPigeon hierarchy; conditional collapses, black-box
  separation from PPAD), Fleming-Grosser-Pitassi-Robere TR26-109 (proof systems <EF, R>), Egidy-Glasser-
  Pleyer 2612.11447 (oracle: Q' and not Q). Structural; no route.
- NP vs coNP outside proof complexity: nothing.
- ACC / THR: N7 items and TR26-167, TR26-330; none for NP.
- "Anything stronger": no P vs NP claim from any lab. Fortnow, 3 Dec: "If you are expecting AI to settle the
  P v NP question soon, don't hold your breath"; 16 Dec: "Don't expect it to be resolved anytime soon."
  arXiv cs.CC titles with "P = NP" / "P != NP" in 2025-2026 are fringe single-author items (2606.03194,
  2510.08814, 2512.11820 and similar); none has outside support. OpenAI's 11-12 Dec number-theory releases
  (abc, extended RH; "Arithmetic Tensor Geometry") are [C] and outside this scope, except that a verified GRH
  would remove the GRH hypothesis in Q10 for characteristic 0.

---

## (c) Recommended text edits for PATHFINDING.md (old -> new)

**E1. Section 0, first bullet.**
Old:
```
- NEXP not in P/poly does not give P != NP. The other way: P = NP gives EXP = Sigma2-EXP, which is outside
  P/poly (Kannan) [as stated by the coordinator; mem]. So every route here must bound NP itself.
```
New:
```
- NEXP not in P/poly does not give P != NP. The other way: P = NP gives EXP = Sigma2-EXP (padding), which is
  outside P/poly (Kannan; quoted as "Sigma2-EXP not in P/poly" in Aaronson-Wigderson TR08-005, proof of
  Thm 3.17) [347, Q1]. So every route here must bound NP itself.
```

**E2. Section 0, second bullet, last line.**
Old:
```
  bound for an NP function in a general model (4n gates today).
```
New:
```
  bound for an NP function in a general model (4n - O(log n) gates today [P]; N (log N)^eta is claimed [C],
  see 5a).
```

**E3. Section 2, "Strongest implications".**
Old:
```
  randomized reductions [S3]. Ilango, ECCC TR23-165: SAT reduces to MCSP relative to a random oracle [S3].
  Hirahara-Nanashima, ECCC TR26-052: NP hard on average iff approximating a minimum-description-length
  problem is hard on average within about l; no one-way function iff it is easy within O(l) [S3].
```
New:
```
  randomized reductions [347, Q4]. Ilango, ECCC TR23-165: with probability one over a random oracle O, a
  P/poly reduction from approximate hypergraph vertex cover to MCSP for circuits with O-gates [347, Q5].
  Hirahara-Nanashima, ECCC TR26-052 (STOC 2026): NP hard on average iff approximating a
  minimum-description-length problem is hard on average within l/polylog(l); no infinitely-often one-way
  function iff it is easy within O(l) [347, Q6]. Hu-Lu-Oliveira, ECCC TR25-203 (CCC 2026): MINnKT in BPP iff
  NP ⊆ BPP, unconditionally [347, N5]. Hirahara-Ilango (FOCS 2025): constant-gap MCSP is NP-hard under
  quasipolynomial-time Turing reductions, assuming subexponential NIWIs, coNP not in subexponential
  nondeterministic size, and near-maximal circuit size for P^NP/poly (as described in TR26-091; paper not
  read) [347, N4].
```
(Also change "for some polynomial t [S3]" in the line above to "for every polynomial t(n) >= (1+eps)n
[347, Q3]".)

**E4. Section 2, "Barriers".**
Old:
```
  hard disjoint NP pair, a barrier to its NP-completeness [S3]. NP-hardness of total MCSP under deterministic
  reductions would itself separate classes (Murray-Williams) [mem]. Worst-case to average-case reductions must
  be non-relativizing (Goldberg-Hu-Lu-Lyu-Oliveira, ECCC TR26-253) [S3].
```
New:
```
  hard disjoint NP pair, a barrier to its NP-completeness [347, Q7]. NP-hardness of MCSP under polynomial-time
  reductions gives EXP != ZPP, and under logtime-uniform AC0 reductions gives NP not in P/poly
  (Murray-Williams, TR14-164, Thms 1.2-1.3) [347, Q8]. Excluding PH-Heuristica is equivalent to the implication
  "Gap-MINpKT^PH in prBPP => Mild-Gap-MINpKT^PH in prBPP", and an oracle makes that implication fail
  (Goldberg-Hu-Lu-Lyu-Oliveira, ECCC TR26-253, Thms 1.1 and 1.3; a statement about PH, not NP) [347, Q9].
```

**E5. Section 2, "Smallest real progress".**
Old:
```
- Smallest real progress: NP-hardness of total MCSP for one more restricted circuit class than is known, or
  an exact statement of which gap (l^(1-o(1)) against O(l), Hirahara-Nanashima) excludes Pessiland.
```
New:
```
- Smallest real progress: remove or weaken one assumption of Hirahara-Ilango (FOCS 2025), or make its
  reduction polynomial-time or many-one (the open questions listed in TR26-091); or close the
  l/polylog(l) against O(l) gap of Hirahara-Nanashima, which excludes Pessiland.
```

**E6. Section 3, "Direction".**
Old:
```
- Direction: Boolean => algebraic only. Buergisser (2000): a Boolean separation such as #P not in P/poly gives
  VP != VNP over C under GRH [S3, quoted there from a survey; original not read]. The converse is not known,
  so VP != VNP, even if the 2026 claims hold, gives no statement about NP [S3 1.5 and C.2].
```
New:
```
- Direction: Boolean => algebraic only. Buergisser (2000): VP_k = VNP_k implies NC/poly = PH/poly, for finite
  fields unconditionally and for characteristic 0 under GRH. So NP not in P/poly gives VP_F != VNP_F for
  every finite field F with no hypothesis [347, Q10: abstract and two quoting sources; original not read].
  The converse is not known, so VP != VNP, even if the 2026 claims hold, gives no statement about NP; it
  would only confirm a necessary condition for NP not in P/poly.
```

**E7. Section 3, "Barriers".**
Old:
```
- Barriers: occurrence obstructions cannot separate (Ikenmeyer-Panova; Buergisser-Ikenmeyer-Panova) [S3];
  rank methods (Kush TR26-043; Garlik-Gryaznov-Lu-Santhanam-Tzameret TR26-277) [S3].
```
New:
```
- Barriers: occurrence obstructions cannot separate determinant from padded permanent (Ikenmeyer-Panova;
  Buergisser-Ikenmeyer-Panova); multiplicity obstructions are not ruled out [347, Q12]. The min-partition
  rank method cannot give superpolynomial multilinear-ABP bounds (Kush TR26-043, unconditional). GGLST
  TR26-277 is a provability result (rank-based bounds formalize in VNC^2; PCR cannot prove them) and a
  barrier only under an algebraic Krajicek-Razborov conjecture [347, Q13].
```

**E8. Section 3, "Smallest real progress".**
Old:
```
- Smallest real progress toward NP: a Boolean analogue of the claimed "compression + asymptotic spectrum +
  diagonalization" technique. No source claims one [S3 C.3].
```
New:
```
- Smallest real progress toward NP: a Boolean analogue of the claimed "compression + asymptotic spectrum +
  diagonalization" technique. One is now claimed [C]: Omega(N (log N)^eta) fan-in-2 circuit size for list
  distinctness (Weis, 25 Nov 2026) and for SAT on unit clauses (Zhou, arXiv 2611.38525, Thms 1.16, 7.22), via
  the "volume" of exact tensor networks. It is below one log factor and uses nothing about NP; Zhou's
  Problem 8.7 asks for N^(1+eps) for a language in NP [347, N1]. Moved to 5a.
```

**E9. Section 5a.**
Old:
```
- 5a. Explicit lower bounds for NP functions in general models. Best: 4n - O(log n) gates over the full binary
  basis (Mishra-Santhanam, ECCC TR26-260, Lean in cslib-frontier) [S3]; formulas n^(3-o(1)) [S3]. Barrier:
  4n is the limit of the potential-function form of gate elimination (Golovnev-Hirsch-Knop-Kulikov) [S3].
  Smallest real progress: (4+eps)n for any explicit function, or a gate-elimination argument outside that
  form. Hub: the MetaComplexity gate-elimination library. Value per effort: MEDIUM (concrete, Lean-friendly,
  but the barrier is exactly at the current record).
```
New:
```
- 5a. Explicit lower bounds for NP functions in general models. Best by gate elimination: 4n - O(log n) gates
  over the full binary basis for a function in P (Mishra-Santhanam, ECCC TR26-260 rev. 1, Lean in
  cslib-frontier); for an NP-complete language itself, (17/7)n - o(n) for a binary encoding of 3-SAT
  (Yianni-Allahyar, arXiv 2611.30887) [P]; De Morgan formulas n^(3-o(1)) (Tal TR14-048). Barrier: 4n is the
  limit of the potential-function form of gate elimination (Golovnev-Hirsch-Knop-Kulikov) [S3; project 346].
  Claimed outside that form [C, 347 N1]: Omega(N (log N)^eta) for a logspace-uniform AC0 language (list
  distinctness; Weis, from OpenAI's omega = 9/4 paper) and for SAT on unit clauses (Zhou, arXiv 2611.38525,
  Thm 1.16), by bounding the volume of exact tensor networks of the truth table. Unrefereed, no human check;
  not a premise. Smallest real progress: a checked statement of the circuit-to-network lemma (Zhou Lemma
  7.15) on the hub circuit type and an independent reading of Theorem 7.17; or (4+eps)n by gate elimination.
  Hub: the MetaComplexity gate-elimination library. Value per effort: MEDIUM, rising to HIGH if the claim
  survives a reading (then the record is no longer at a known barrier).
```

**E10. Section 5d and the closing line of Section 5.**
Old:
```
- 5d. Wire lower bounds for E^NP (ECCC TR26-167, listing seen [today], not read): not NP.
I know of no line stronger than 4 for our means.
```
New:
```
- 5d. Wire lower bounds for E^NP (Nag, ECCC TR26-167, single author, [P]): almost-everywhere n^3/polylog
  wires against SYM∘THR and THR∘THR, with correlation 1/2 + n^(-c). Not NP [347, Q16].
- 5e. Negation-limited circuits. Fischer: P/poly needs at most Fisch(n) = ceil(log2(n+1)) NOT gates.
  Kardes, arXiv 2612.00464 [P]: NP not in P/poly iff some single-output NP family has superpolynomial size
  with Fisch(n) - 1 NOT gates (Thm 1.4(ii)); for monotone NP families any fixed additive distance below
  ceil(log n) suffices (Thm 1.3); known: superpolynomial size for a monotone NP-complete family up to
  log n - (2+o(1)) log log n NOT gates (Thm 1.2). Direction: bound at the last O(log log n) negations =>
  NP not in P/poly. A magnification-type gap; no specific barrier found. Hub cards: Markov's and Fischer's
  theorems, inversion complexity, exact small-n data. Value per effort: MEDIUM [347, N2].
- 5f. KRW / formula depth. Chukhin-Kulikov-Mihajlin-Smal, arXiv 2611.36230 [P]: CC(F) <= CC(choose^k_F) +
  O(log k + log n), proving two Dinur-Meir conjectures and refuting a third in its uniform form. KRW gives
  P not in NC1, hence only route (c). Value per effort: LOW-MEDIUM (reading) [347, N3].
- 5g. Karp-Lipton. Hirsch-Volkovich, ECCC TR26-328 [P]: NP ⊆ P/poly implies PH = OL^P_2 = OM; fixed-polynomial
  lower bounds are known for OMIN, open for OM and for NP. Reading only [347, N6].
I know of no line stronger than 4 for our means. After the 347 pass: no claim on P vs NP, NP vs coNP or
NP vs P/poly from any lab or refereed source; the only new content that touches a general model is 5a [C].
```

**E11. Section 6.**
Old:
```
2. Explicit lower bounds for NP functions (5a) - small, concrete, on existing hub code.
3. Meta-complexity (2) - definitions and exact reading; feeds 1 and 4.
4. Hardness magnification (1) - one audit card (localization test), otherwise reading.
5. Algebraic (3) and fine-grained (5c) - maintenance only.
The ranking rests on [S3] and memory for several exact statements; project 345 starts by replacing those
with quotes.
```
New:
```
2. Explicit lower bounds for NP functions (5a) - small, concrete, on existing hub code; first task now is
   the reading of the claimed superlinear bound (Zhou Sec. 7.3), which decides whether the 4n barrier still
   frames this line.
3. Meta-complexity (2) - definitions and exact reading; feeds 1 and 4. MINnKT (TR25-203) is the cleanest
   statement card.
4. Negation-limited circuits (5e) and hardness magnification (1) - both are "small gap => NP not in P/poly"
   statements; 5e has elementary, formalizable ingredients, 1 has the localization audit.
5. Algebraic (3), fine-grained (5c), KRW (5f), Karp-Lipton (5g) - maintenance and reading only.
Sections 0, 2, 3, 5 were re-read against sources in project 347 (side-project347_workdir/LITREVIEW.md);
Section 4 in project 345.
```

**E12. Section 9.**
Old:
```
No paper was opened today; exact statements marked [S3] or [mem] are not re-read. The two searches were
shallow. Line 5 may miss something; "anything stronger" would need a proper literature pass.
```
New:
```
Done in project 347 (LITREVIEW.md): [S3]/[mem] statements of Sections 0, 2, 3, 5 re-read; ECCC 2025-2026,
arXiv cs.CC, STOC/FOCS/CCC/ITCS 2026 lists and three blogs searched. Still not read: Kannan 1982 and
Buergisser 2000 in the original; Hirahara-Ilango FOCS 2025; the Weis manuscript and the lab preprints
(GitHub); the ITCS 2027 list. Magnification statements of McKay-Murray-Williams, Chen-Jin-Williams and
Atserias-Mueller are project 346's.
```

---

## Summary

- Wrong or out of date in the map: (1) Section 3 "no source claims a Boolean analogue" - one is claimed since
  25 Nov; (2) Section 2 "nothing in 2025-26 changes" MCSP hardness - Hirahara-Ilango (FOCS 2025) and
  Hu-Lu-Oliveira (CCC 2026) do; (3) the GHLLO barrier was overstated (it is about PH and one gap
  implication); (4) GGLST is not a plain rank-method barrier; (5) Buergisser's theorem is stronger than
  stated (NC/poly = PH/poly; no GRH over finite fields); (6) line 5 missed negation-limited circuits, KRW
  and Karp-Lipton. Everything else re-read was confirmed, with sharper wording for Ilango, Hirahara-Nanashima,
  Liu-Mazor-Pass and Murray-Williams.
- Top 3 new items: N1 claimed superlinear Boolean circuit bounds (Weis; Zhou 2611.38525) [C]; N2 Kardes'
  negation-limited equivalence with NP ⊄ P/poly [P]; N4+N5 conditional NP-hardness of gap-MCSP [R] and
  MINnKT ∈ BPP iff NP ⊆ BPP [R].
- Ranking: order of the top three unchanged (proof complexity, explicit bounds, meta-complexity). Changes:
  5a's first task becomes reading the claimed superlinear bound, and its value rises if the claim survives;
  a new line 5e joins magnification at rank 4. No line stronger than line 4 was found; nothing reaches
  NP != coNP or NP ⊄ P/poly.
