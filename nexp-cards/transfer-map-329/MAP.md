# Transfer map: solved results elsewhere against open NEXP cards (Fable, 2026-12-15 17:03 local)

Question (coordinator's owner): are there results solved in other areas that could be carried over to open
NEXP questions on the hub?

Short answer. Of the five items, none settles an open card as it stands. Three (range avoidance, the
algorithmic method, Kabanets-Impagliazzo) are already in use on the hub, and their known gap to NEXP is exactly
the hub's open link. Marton/PFR gives one conditional corollary for the flat-cover family, written out in 1.3,
which is weaker than what the cards ask. No item justifies an executor; I wrote no plan 330/331.

How each source was read is stated per item. "Read" = text seen by me or quoted to me verbatim by the fetch
agent today; "abstract only" and "not read" are said where they apply; "from memory" marks unverified recall.
Hub cards were read with ogx show (asks, and threads where stated).

## 1. Marton's conjecture / polynomial Freiman-Ruzsa over F2^n

Source: Gowers, Green, Manners, Tao, "On a conjecture of Marton", arXiv:2311.05762v2. Read: abstract and all of
Section 1 (HTML). Not read: Sections 3 on. The formalization at teorth.github.io/pfr was not opened (third-party
code).

1.1 Statements (Section 1; the paper's numbering, which has no "Theorem 1.1"):
- Lead-in: "In this paper we prove a conjecture of Katalin Marton ... widely known in the literature as the
  polynomial Freiman-Ruzsa conjecture in characteristic 2." Then "Our main result is the following."
- Theorem 1.2: if A in F2^n has |A+A| <= K|A|, then A is covered by at most 2K^12 cosets of some subgroup H of
  F2^n of size at most |A|. (Sentence after: an elaboration gives F_p, p odd, in a separate paper. The intro
  also notes an improvement of the exponent to 11 by Liao.)
- Remark after Conjecture 1.1 (converse, elementary): covered by r cosets of H with |H| <= |A| implies
  |A+A| <= (C(r,2)+1)|A|.
- Corollary 1.5: if f: F2^m -> F2^n has P(f(x+y) = f(x)+f(y)) >= 1/K, some homomorphism g has
  P(f = g) >> K^-C4.
- Corollary 1.6: a 1-bounded f with U^3 norm >= 1/K correlates >> K^-C5 with a quadratic phase.
- The paper says: "A formalization of Theorem 1.2 in the proof assistant language Lean4 may be found at" the
  project page. Whether Theorem 1.2 is in Mathlib itself I do not know (from memory: it lives in the separate
  PFR project, with parts upstreamed); this decides the hub fit and must be checked before any hand-in plan.

1.2 f99c2ef1689e (20n shifts in S+S, S far from 2n-flats). Read: ask and both replies. Already answered without
PFR: tommaso-cesari's proposal of 02:27Z proves 4n shifts from "S not closed under x+y+z" by the elementary
3/2 doubling step (my plan 327 re-derives it by hand). PFR would add nothing: the card's hypothesis does not
bound the doubling of S either way (half of a (2n+1)-flat has doubling 2 and is far from every 2n-flat).

1.3 Flat-cover family (c671380d7585, 517c37335864, 427a909e1286, 357f5919013d, 8aabdec7d758, 1f305f85e745).
Read: all six asks; threads of c671 and 1f30 earlier today.
- What PFR gives (my derivation, by hand): let S be the support of a word of weight <= 4^n on 3n bits. If
  |S+S| <= K|S| then S lies in at most 2K^12 cosets of one subgroup H with |H| <= |S| <= 4^n, that is, in at
  most 2K^12 flats of codimension >= n. So c671 holds, with codimension n instead of n/2, for every word whose
  support has doubling at most n^C. Direction: small doubling implies the cover; not the converse.
- Why this does not settle c671: (a) the card allows flats in different directions and flats much larger than
  S (codimension n/2 means up to 2^(n/2) times |S|), while PFR's cover uses one direction space no larger than
  S. Already the Kasami-Tokura form (1) at d = n is two flats with |F1+F2| = 2^n |F1|: doubling about 2^n/2,
  yet two flats cover it. So "doubling <= poly(n)" is far from necessary. (b) Nothing known to me bounds the
  doubling of a low-weight Reed-Muller support.
- What would have to be proved for a real transfer: a statement of the kind "every support in the open range
  (weight between (5/8)4^n and 4^n, degree n+2; see 322) splits into n^C parts of doubling n^C each". I see no
  route to that from the degree bound; the derivative D_a f has degree n+1 and weight 0 or >= 2 * 4^n/4, which
  bounds |S n (S+a)| from above, not below.
- 357f5919013d and 8aabdec7d758 (degree-5 words of density <= 1/8 as sums of structured terms): Corollary 1.6
  is for degree 2 only. The right tool would be a bias-implies-low-rank theorem for degree 5 over F2
  (from memory: Kaufman-Lovett 2008 and Bhowmick-Lovett for degree >= characteristic; NOT read, and my memory
  of this literature was wrong once in project 322). It would give "a function of boundedly many polynomials
  of degree <= 4", not the L Q1 Q2 / L1 L2 C shape the card asks for.
- Hub fit: no. A hand-in using Theorem 1.2 would need it in Mathlib.

## 2. Kabanets-Impagliazzo; Mulmuley's explicit Noether normalization

Sources. (a) Kabanets, Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower
Bounds", ECCC TR02-055 rev. 1. Read: abstract only (the PDF text was not extracted). (b) Mulmuley, "Geometric
Complexity Theory V: Efficient algorithms for Noether Normalization", arXiv:1209.5993v5. Read: abstract, pages
1-3, Section 1.5 paragraph (quoted by the agent). Not read verbatim: Theorems 1.7-1.9 and Section 2.

2.1 Statements.
- KI abstract: "if one can test in polynomial time (or, even, nondeterministic subexponential time, infinitely
  often) whether a given arithmetic circuit over integers computes an identically zero polynomial, then either
  (i) NEXP not in P/poly or (ii) Permanent is not computable by polynomial-size arithmetic circuits." Partial
  converse in the abstract: superpolynomial arithmetic circuits for Permanent give subexponential-time identity
  testing of arithmetic FORMULAS.
- Mulmuley abstract, item (5): "NNL for every explicit variety in zero or large enough characteristic can be
  solved deterministically in quasi-polynomial time, assuming the hardness hypothesis for the permanent in
  geometric complexity theory." One direction. Base field: algebraically closed, characteristic zero until
  Section 10. The only equivalence in Section 1 (Theorem 1.9, not read verbatim) is between an e.s.o.p. for one
  specific variety and a hardness statement; "NNL <=> black-box PIT" in general is not what the intro states.
- Related and already in the local record: Chukhin-Gajulapalli-Golovnev-Mihajlin, arXiv:2611.07972 (NE not in
  SIZE[2^n/(2n)] or VP0 != VNP0; tt-PIT in NSUBEXP gives NEXP not in P/poly or VP != VNP), see
  pnp-tools/research/CGGM-2611.07972-note.md and SCOUT-2026-12-11.md item 3.

2.2 Against the GF(2^n) hitting-set cluster (3e7ee2311bf0, ea3b285a9878, e1e5d782adbc and kin). No transfer, for
a structural reason (my analysis, by hand):
- PIT hitting sets find a point where a nonzero low-degree polynomial does NOT vanish. Our cards want a point
  that lies IN every image D(G), i.e. a common-zero point of n quadrics for every invertible D, with the set
  far smaller than the trivial bound.
- Written over K = GF(2^n), D(G) is the zero set of one K-polynomial P_D(X,Y,Z) with O(n^2) monomials (at most 9n^2+3n), each of
  the form U^(2^j) V^(2^k) or U^(2^j). So the question is: an explicit small set containing a K-rational root of
  every such sparse linearized-bilinear polynomial. That is a rational-points question, not identity testing.
- The Noether-normalization analogue points the wrong way as well: a normalizing map is a linear space that
  AVOIDS the variety; the dual fact over the algebraic closure (a space of dimension n+1 meets it) has no
  F2 analogue: over F2 one needs dimension 2n+1 (Chevalley-Warning, above the degree sum 2n), which is our
  trivial 2^(2n+1) bound, and it is what the cards ask to beat.
- KI needs identity testing for all arithmetic circuits of polynomial size; no hub hitting-set card states a
  class of circuits at all.

2.3 Against the algebraic route ecc34277ca1d. Read: ask, the seven children's asks, the thread of 9275fa6f7d63.
KI is already there: 9275fa6f7d63 ("N33 KI-PERM-SELFRED") asks for its two bricks, and the thread holds
Schwartz-Zippel grid statements and a permanent row-expansion size bound as proposed Lean tasks. What is missing
on the record, per that thread: an arithmetic circuit model in Defs (the thread says brick 1 "cannot be stated
today"). That is a definitions decision for the hub's owner, not a transfer.
Hub fit: the finite bricks are Mathlib-only; the theorem itself needs the hub's complexity definitions.

## 3. Range avoidance and symmetric exponential time

Sources. (a) Chen, Hirahara, Ren, "Symmetric Exponential Time Requires Near-Maximum Circuit Size",
arXiv:2309.12912v1. Read by me: pages 1-4 of the PDF. (b) Li, "Symmetric Exponential Time Requires Near-Maximum
Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762. NOT read; one search summary only, which says: a
single-valued FS2P algorithm for Avoid on all input lengths, so the advice bit goes; it also says the arXiv
abstract and the ECCC revision differ on an "i.o." qualifier, so the exact form must be read before quoting.

3.1 Statements (CHR, Section 1.1).
- Lead-in: "we overcome the half-exponential barrier mentioned above and resolve Open Problem 1.1 by showing
  that both Sigma2E and (Sigma2E n Pi2E)/1 require near-maximum (2^n/n) circuit complexity. Moreover, our proof
  indeed relativizes".
- Theorem 1.2: Sigma2E not in SIZE[2^n/n] and (Sigma2E n Pi2E)/1 not in SIZE[2^n/n]; "they hold in every
  relativized world". Theorem 1.3: S2E/1 not in SIZE[2^n/n], relativizing. Corollary 1.4: ZPE^NP/1.
- Theorem 1.5: for every d there is a randomized algorithm with an NP oracle such that for INFINITELY MANY n,
  for every circuit C: {0,1}^n -> {0,1}^(n+1) of size <= n^d there is a canonical y_C outside the range that the
  algorithm outputs with probability >= 2/3 (else it outputs "fail").
- After Theorem 1.5: "since an FP^NP algorithm for range avoidance would imply near-maximum circuit lower
  bounds for E^NP, we expect that it would require fundamentally new ideas to completely derandomize our
  algorithm."
- Section 1.2.1: a lower bound for a class is the same as a SINGLE-VALUED construction of a hard truth table in
  the matching function class; for an NP machine that means one canonical output on every accepting path.

3.2 Gap to NEXP.
- CHR's tables are certified by two competing provers (S2) or an NP oracle. For NEXP not in P/poly the hub
  needs less in one way and more in another: by the proved card 38bb02861cae (Williams 2013 direction) a
  polynomial-time verifier on 2^n-bit tables that accepts at unboundedly many n and accepts only tables of
  more than n^k gates, for every k, suffices. No single-valuedness and only superpolynomial hardness, but the
  certificate must be checkable in deterministic polynomial time in the table length, with no oracle.
- So the gap is: replace the S2 / NP-oracle check of "this table is outside the range" by an NP-type
  certificate. That is the hub's own open link (route-map replies on 45b8128cc4bc: "Unproved: the test
  itself"; variants 9d7fa5df8894, 978d60765f05, cbee04c7c04a).
- CHR's proof relativizes. From memory (not checked today): NEXP in P/poly holds relative to some oracle, so a
  relativizing argument cannot close the gap. The local scout note says the same and adds Ren-Williams
  (arXiv:2607.09963), whose Claim 3.3 and Theorems 3.5, 4.1 are already being formalized on the root thread.
- Transfer value: none new. Hub fit: n/a.

## 4. Williams' algorithmic method: recent algorithms not yet on the hub

Method of this item: hub threads and the local scout notes of 2026-12-11, plus ONE web search today. This is
not a literature survey, and I found nothing new that is usable.
- On the hub already: the ACC0-SAT algorithm and the uniform Williams chain (proved cards f9b4d971613f,
  5d30868f6e30, 09b0d53881c6 per pnp-tools/TASK-TYPES.md); Williams 2016 Theorems 1.3 and 3.1; Ren-Williams
  2607.09963; open algorithm cards on the root thread (acceptance estimation for depth-2 threshold circuits
  past n^2.5; log-shaving for bichromatic MAX-IP).
- From today's search, by title or summary only, none read: Chen-Hu-Ren, arXiv:2511.14038 (algebrization
  barriers for circuit lower bounds, via XOR-Missing-String); Vyas-Williams, "On Oracles and Algorithmic Methods for Proving Lower Bounds"
  (ITCS 2023; ECCC TR24-113), which introduces Missing-String and gives an oracle relative to which SAT is in
  half-exponential time yet EXP has polynomial-size circuits (the NEXP version is open there; the
  conference Theorem 1.10 is false; an erratum with Jiatu Li proves its negation). These are barrier
  results: they constrain routes, they do not supply an algorithm.
- One search hit (a preprints.org manuscript citing an OpenAI preprint with a #k-SAT algorithm) is unverified
  and I do not rely on it; pnp-tools notes already track the OpenAI November 2026 preprint separately.
- What a transfer needs here is always the same: a circuit-analysis algorithm (SAT, CAPP or estimation) for a
  class C beating 2^n by a superpolynomial factor, which gives NEXP (or NQP) not in C. Whether a 2026 algorithm
  for a class beyond ACC0 o THR exists I could not establish with one search. If the owner wants this item
  done properly it is a literature task (one extended search pass plus reading), not a proof task.

## 5. Hardness magnification

Sources. (a) Oliveira, Santhanam, "Hardness Magnification for Natural Problems", ECCC TR18-139. Read: abstract
only. (b) Chen, Hirahara, Oliveira, Pich, Rajgopal, Santhanam, "Beyond Natural Proofs: Hardness Magnification
and Locality", arXiv:1911.08297v1. Read (by the agent, verbatim HTML): abstract, Section 1, Theorem 14.

5.1 Statements.
- OS abstract: "if MCSP[2^sqrt(n)] cannot be solved on average with zero error by formulas of linear (or even
  sub-linear) size, then NP does not have polynomial-size formulas"; and: if for some delta > 0 and every
  eps > 0, MKtP[N^eps, N^eps + 5 log N] requires circuits of size N^(1+delta), then EXP is not in SIZE(poly).
- CHOPRS Section 1.1, B1: MCSP[2^(n^(1/3)), 2^(n^(2/3))] not in Formula-XOR[N^1.01] implies NQP not in NC^1.
  Theorem 14: for a constant c and every large d, MKtP[(log N)^d, (log N)^d + c log N] not in
  AC0-XOR[N^1.01] implies EXP not in NC^1.
- Locality barrier (Section 1.3): the magnification theorems give, unconditionally, circuits for the problem
  with oracle gates of small fan-in, while the known lower-bound techniques for the weak models "quite easily
  handle ... the presence of oracles of small fan-in"; so those techniques cannot give the needed bound.
- No statement with conclusion "NEXP not in P/poly" appears in the text read. The conclusions are about NP,
  NQP, EXP against formulas / NC^1 / SIZE(poly).

5.2 Hub cards touched. I could not list the hub's MetaComplexity cards: ogx show reads one card at a time and
I use no other hub command. What I can say from local notes: PEqualNP.Defs.MetaComplexity exists in the hub
library with gate-elimination lemmas (TASK-TYPES.md lines 648-662, 1232). Under the NEXP root, none of the
cards read today (the eight children of 45b8128cc4bc, the eleven of this afternoon's triage, the six of item 1)
states an MCSP/MKtP lower bound. A magnification transfer would need, on the hub: (i) MCSP or MKtP with gap
parameters as a language in Defs, (ii) a weak model (formula-XOR or N^(1+eps) circuits), (iii) the
magnification theorem itself, whose proofs go through error-correcting codes and hash families. Its conclusion
(EXP or NQP against NC^1) is not the NEXP target, and the locality barrier says the weak bound is out of reach
of the gate-elimination style the hub library has. No transfer. If the coordinator can name the
MetaComplexity card ids I will check them against 5.1.

## Verdict
- Settles a card: nothing.
- Moves a card: 1.3 gives a conditional corollary for c671380d7585 (supports of polynomial doubling). It could
  be posted as a note; it is by hand and rests on Theorem 1.2 as quoted.
- Already used on the hub: items 2 (KI), 3, 4.
- Plans: none for 330/331. The honest reason is that each of these results is either already the hub's
  starting point, or fails on a structural mismatch stated above; an executor would have nothing definite to
  prove.
