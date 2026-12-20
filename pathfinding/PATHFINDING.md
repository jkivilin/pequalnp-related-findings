# PATHFINDING toward P != NP: lines, barriers, first projects (Fable plan, 2026-12-17 14:27Z)

Purpose: rank the routes that reach NP itself, and brief the first two executor projects (345, 346).
This is a plan, not a result. No step was executed.

Source labels: [S3] = pnp-tools/research/SCOUT3-pnp-landscape-2026-12-11.md (our own scout of 12-11; abstracts
and landing pages read then, proofs not); [M329] = quotes obtained for side-project329_workdir/MAP.md (12-15);
[today] = two web searches on 12-17, which found nothing new on magnification and nothing on NP since 12-11;
[mem] = from memory, to be re-read before any use; [C] = unrefereed 2026 claim. Hypothesis status, per the
standing rule: ETH and fixed-k SETH are reported refuted [S3: OpenAI and Anthropic claims of 26 Oct, plus the
independent Mazor-Pass ECCC TR26-347]; our 311/373 reading of the Anthropic eth folder found the Lean statement
faithful (s_3 = 0) and not vacuous; two AI readers re-derived Lemmas 1-2 and Prop. 3 with no error found (sparsification cited); no build, kernel check not reproduced by us; VP != VNP is claimed by two labs with Lean but no human check [S3]; our 374 reading found the Anthropic statement
faithful and not vacuous (proof read in outline only, no build).
Nothing below uses ETH, SETH or VP != VNP as a premise.

## 0. Frame
- NEXP not in P/poly does not give P != NP. The other way: P = NP gives EXP = Sigma2-EXP (padding), which is
  outside P/poly (Kannan; quoted as "Sigma2-EXP not in P/poly" in Aaronson-Wigderson TR08-005, proof of
  Thm 3.17) [347, Q1]. So every route here must bound NP itself.
- What "reaching NP" can mean, weakest hypothesis first: (a) NP != coNP (gives P != NP); (b) NP not in P/poly;
  (c) NP not in a restricted class (NC1, formulas, AC0[p]) - progress, not the theorem; (d) a concrete lower
  bound for an NP function in a general model (best verified for general fan-in-2 circuits: 4n - O(log n) by
  gate elimination [P]; claimed, unrefereed, not checked by us: Omega(N (log N)^eta) for an explicit AC0
  language (Weis; Zhou arXiv 2611.38525 Sec. 7.3), conditional on one imported bound (OpenAI manuscript,
  Thm 2.2); we followed every step from that bound to the circuit bound, project 357; see 5a).
- Barriers that apply to all lines: relativization, natural proofs (if strong pseudorandom functions exist),
  algebrization [S3 table 1.15].

## 1. Hardness magnification
- Strongest implications (exact, as quoted in [M329]):
  - Oliveira-Santhanam, ECCC TR18-139, abstract: "if MCSP[2^sqrt(n)] cannot be solved on average with zero
    error by formulas of linear (or even sub-linear) size, then NP does not have polynomial-size formulas".
  - Same abstract: if vertex cover of size (log n)^c is not in depth-d AC0 of size m^(1+eps) (for each d some
    eps), then NP does not have polynomial-size formulas.
  - Chen-Hirahara-Oliveira-Pich-Rajgopal-Santhanam, arXiv 1911.08297, Sec. 1.1 (C1): MCSP[2^(n^(1/2))/10n,
    2^(n^(1/2))] not in N^0.01-almost-formulas of size N^1.01 implies NP not in NC1; (E1): (n-k)-Clique not in
    AC0[m^1.01] for some k = (log n)^C implies NP not in NC1.
  - McKay-Murray-Williams (STOC 2019) and Chen-Jin-Williams (FOCS 2019): magnification to NP not in P/poly
    from near-linear lower bounds for search-MCSP-type and sparse problems [mem; exact statements to be read].
  Direction: weak lower bound for a meta-problem => NP not in NC1 or P/poly. Never the converse.
- Barrier: locality [M329, CHOPRS Sec. 1.3]: the magnification theorems give circuits with small fan-in
  oracle gates for the problem, and the known weak-model lower-bound proofs "quite easily handle ... the
  presence of oracles of small fan-in". Atserias-Mueller, arXiv 2503.24061, "Simple general magnification",
  is said to give a uniform version that "seems to" avoid it. Read in full (370): Thm 27 (implies Thm 11): for all
  eps, delta > 0 there is gamma = gamma(eps, delta) such that, for sigma(l) <= 2^(gamma l) computable in poly(2^l),
  no P-uniform circuits of size n^(1+eps+delta) for n^(-eps)-MCSP[sigma] => P != NP^(parity P) (one-way; weaker
  than P != NP). Parity P is needed by this proof [by hand]. The hypothesis is implied by "not in P" and rules out
  multitape time n^(1+eps) [by hand, mem]; known for the problem: linear. Santhanam-Williams (P not in
  P-uniform-SIZE[n^k]) exhibits no language; no way seen to aim it at MCSP. Locality is restated inside the
  proof, not removed. Reopens with: an explicit hard language in P by a method that reaches sparse problems, or
  removal of parity P.
- Smallest real progress: one weak lower bound, in any magnification frontier, whose proof provably fails with
  small fan-in oracle gates; or the exact statement and status of the Atserias-Mueller version.
- Hub now: Defs/MetaComplexity has MCSP, HasCircuitSize, natural properties and a gate-elimination library.
  Lean cards: gap-MCSP as a language; the anti-checker lemma (Lipton-Young type: a function without size-s
  circuits has a small set of inputs on which every size-s circuit errs) [mem; to be read]; a "localization
  test" card for the hub's own gate-elimination lemmas: done in project 346 (they fail already at fan-in 3;
  known on 5da8682d08d2; pathfinding/sp346).
- Swarm: exact small-n data on MCSP gap instances; reading tasks with exact quotes.
- Value per effort: MEDIUM-LOW. The theorems need codes and hash families to formalize, and the barrier says
  the missing step is a new lower-bound technique, which no card can order.

## 2. Meta-complexity
- Strongest implications: Liu-Pass, arXiv 2009.11514: one-way functions exist iff K^t is mildly hard on
  average for some polynomial t [S3]. So average-case hardness of K^t => one-way functions => P != NP; the
  converse direction of the last step is not known. Hirahara (FOCS 2022): partial MCSP is NP-hard under
  randomized reductions [347, Q4]. Ilango, ECCC TR23-165: with probability one over a random oracle O, a
  P/poly reduction from approximate hypergraph vertex cover to MCSP for circuits with O-gates [347, Q5].
  Hirahara-Nanashima, ECCC TR26-052 (STOC 2026): NP hard on average iff approximating a
  minimum-description-length problem is hard on average within l/polylog(l); no infinitely-often one-way
  function iff it is easy within O(l) [347, Q6]. Hu-Lu-Oliveira, ECCC TR25-203 (CCC 2026): MINnKT in BPP iff
  NP ⊆ BPP, unconditionally [347, N5]. Hirahara-Ilango (FOCS 2025): constant-gap MCSP is NP-hard under
  quasipolynomial-time Turing reductions, assuming subexponential NIWIs, coNP not in subexponential
  nondeterministic size, and near-maximal circuit size for P^NP/poly (as described in TR26-091; paper not
  read) [347, N4].
- Barriers: Liu-Mazor-Pass, ECCC TR26-051: under derandomization assumptions, hardness of Gap-pMK^tP gives a
  hard disjoint NP pair, a barrier to its NP-completeness [347, Q7]. NP-hardness of MCSP under polynomial-time
  reductions gives EXP != ZPP, and under logtime-uniform AC0 reductions gives NP not in P/poly
  (Murray-Williams, TR14-164, Thms 1.2-1.3) [347, Q8]. Excluding PH-Heuristica is equivalent to the implication
  "Gap-MINpKT^PH in prBPP => Mild-Gap-MINpKT^PH in prBPP", and an oracle makes that implication fail
  (Goldberg-Hu-Lu-Lyu-Oliveira, ECCC TR26-253, Thms 1.1 and 1.3; a statement about PH, not NP) [347, Q9].
- Smallest real progress: remove or weaken one assumption of Hirahara-Ilango (FOCS 2025), or make its
  reduction polynomial-time or many-one (the open questions listed in TR26-091); or close the
  l/polylog(l) against O(l) gap of Hirahara-Nanashima, which excludes Pessiland.
- Hub now: Lean cards on Defs/MetaComplexity: Shannon and Lupanov bounds on the house circuit type; the
  truth-table conventions (our SP341.table_form links EW-TOP to tableFun); statement cards for partial MCSP.
  Machine-level cards (MCSP in NP on the house Turing model) are expensive; avoid them first.
- Value per effort: MEDIUM. Active in 2026, but its theorems are equivalences between open statements; the
  bounded work is definitions and reading, not progress.

- Status after projects 353-356 (2026-12-18): the oracle reading of Hu-Lu-Oliveira gives MINnKT in P/poly <=>
  NP in P/poly (two readers), the conditional gap version likewise, and sketches for MINpnKT, Mild-Gap-MINpKT^SAT
  and (average-case) DistPH. These are equivalences (plus a one-way average-case sketch): a superpolynomial circuit lower bound for MINnKT is equivalent to NP not in P/poly,
  and MINnKT (in Sigma2, no known combinatorial structure) is a worse target for known techniques. Line closed
  for now; all of it rests on others' proofs and on AI readers, not refereed (pathfinding/sp353-sp356).

## 3. Algebraic (VP vs VNP, permanent vs determinant, GCT)
- Direction: Boolean => algebraic only. Buergisser (2000): VP_k = VNP_k implies NC/poly = PH/poly, for finite
  fields unconditionally and for characteristic 0 under GRH. So NP not in P/poly gives VP_F != VNP_F for
  every finite field F with no hypothesis [347, Q10: abstract and two quoting sources; original not read].
  The converse is not known, so VP != VNP, even if the 2026 claims hold, gives no statement about NP; it
  would only confirm a necessary condition for NP not in P/poly.
- Kabanets-Impagliazzo and the 2026 low-degree-PIT dichotomies have an algebraic branch; if the VP != VNP
  claims hold, that branch is true and the dichotomies say nothing Boolean [S3 C.2; own derivation there].
- Barriers: occurrence obstructions cannot separate determinant from padded permanent (Ikenmeyer-Panova;
  Buergisser-Ikenmeyer-Panova); multiplicity obstructions are not ruled out [347, Q12]. The min-partition
  rank method cannot give superpolynomial multilinear-ABP bounds (Kush TR26-043, unconditional). GGLST
  TR26-277 is a provability result (rank-based bounds formalize in VNC^2; PCR cannot prove them) and a
  barrier only under an algebraic Krajicek-Razborov conjecture [347, Q13].
- Smallest real progress toward NP: a Boolean analogue of the claimed "compression + asymptotic spectrum +
  diagonalization" technique. One is now claimed [C]: Omega(N (log N)^eta) fan-in-2 circuit size for list
  distinctness (Weis, 25 Nov 2026) and for SAT on unit clauses (Zhou, arXiv 2611.38525, Thms 1.16, 7.22), via
  the "volume" of exact tensor networks. It is below one log factor and uses nothing about NP; Zhou's
  Problem 8.7 asks for N^(1+eps) for a language in NP [347, N1]. Moved to 5a.
- Hub now: the algebraic route card ecc34277ca1d and its children (Baur-Strassen, permanent row expansion);
  our 337/340 PIT bricks. The statement-fidelity audit of the Anthropic VP != VNP Lean statement is done (sp374; reading only).
- Value per effort for P != NP: LOW. Keep on maintenance.

## 4. Proof complexity
- Strongest implications: Cook-Reckhow: NP != coNP iff no propositional proof system is polynomially bounded
  [S3]; NP != coNP gives P != NP. Pich-Santhanam, "Towards P != NP from Extended Frege lower bounds",
  arXiv 2312.08163 [S3: title and listing only]: a route from lower bounds for ONE system, Extended Frege, on
  specific formulas, to P != NP [mem for the shape; exact hypotheses to be read in project 345].
- Frontier 2026 [S3 1.3]: Braun, arXiv 2609.23015 (Lean-checked): exp(n/(32768 l^2)) lines for DAG-like
  Res(xor) refutations of bit-PHP, with a generic criterion (Theorem 9.1) that turns a lower bound into the
  dimension of a "separated" space of low-degree polynomials. Pang, arXiv 2610.00837; Alekseev-Gryaznov-
  Itsykson-Pitassi-Robere-Tzameret, ECCC TR26-316 (first hard instances for AC0[2]-Frege, for deep formulas).
  Open: AC0[p]-Frege lower bounds for CNFs; unary PHP in Res(xor); Frege and Extended Frege (nothing known).
- Barriers: Davis-Robere, ECCC TR26-055 (systems prove lower bounds against themselves; limits one family of
  routes) [S3]; feasible interpolation fails for strong systems under cryptographic assumptions [mem];
  natural-proofs-type limits do not apply directly, which is one reason this line is attractive [mem].
- Smallest real progress: a separated space of useful density for one formula other than bit-PHP (Braun's
  Remark 9.3 says none is known) [S3]; or an AC0[2]-Frege lower bound for a CNF (Xiao claims one, unrefereed; sp365 formalizes its q = 3, p = 2 case in the printed system).
- Hub now: the merged library already has Defs/ProofComplexity{,Bit,Lin,LinK,PC,PC3,ResK,Moment,Lift,
  Restrict,Chain,General} (seen in pequalnp-proofs/lean/PEqualNP/Defs today; e.g. BPHP and linRank in
  ProofComplexityBit). So Lean cards can be stated against existing definitions.
- Swarm: exact F2 linear algebra per formula and degree is parallel and checkable.
- Status after project 345 (2026-12-17, quotes in side-project345_workdir/D1.md, Fable-reviewed):
  - Unary PHP in Res(xor) is NOT open: Pang Thm 7.2(d) covers it, and the hub has L-pcx-017 (explicit
    exp(cn) as php_exp in its assembly).
  - Braun Thm 9.1 runs: separated space => size lower bound. It is vacuous at every exactly computable size
    (PC degree <= 5 < 6); for bit-PHP it first gives a positive bound at l = 21 (floating point).
  - Davis-Robere TR26-055 is a positive result, not a barrier.
  - AC0[p]-Frege for CNFs: claimed 14 Dec (Xiao 2612.22450, single author, unrefereed); not a premise.
    No gap found in our independent line-by-line read of 17-18 Dec (project 349; paper only; Section 5.2
    random-matrix inputs checked against Ramirez-Rider-Virag; Appendix B and the Lean part not verified; sp365 proved an Appendix-B-style gap b^(-63/80) in Lean).
    Status: unrefuted, not certified.
  - Spectral decoders for Tseitin mod q (351-363, findings repo sp351-sp363): formal in Lean end to end,
    conditional only on the per-labeling spectral hypotheses ((S1)-(S3) with (A) for q = 2; (C1)-(C3), (D)
    and failure bound deltaF for q >= 3) on at least (1 - deltaS) of the labelings; G connected, n >= 2,
    p not dividing q. Chain:
    Theorems A/B with the by-hand constants (360/361) -> premise of Xiao Lemma 4.2 (361) -> Lemma 4.2 on
    any graph with n >= 2 (362) -> Prop 3.2 over all refutations, paper's constants, on the printed
    Section 2.2 rules (363; second reader: at least as strong as printed, simulates resolution). Open:
    the spectral statement itself (no graph shown; Fable: no checkable restricted form known; cycles fail
    (D), unsigned expanders cover one gauge class only); whether Xiao's printed rules = Pang Def 8.1.
    A conditional theorem, not a lower bound. On Xiao's own G_b (364) the sparse-graph premise is
    replaced by two GUE statements (top gap >= b^(-3/4), RRV only for large b with no explicit b; law of
    the top eigenvector's coordinate moduli), for a free L meeting numeric conditions and a failure budget
    <= 1/2, d >= 1. Depth 1 is resolution (2^Omega(b) classical for q = 2 on expanders; transfer to G_b is ours;
    q = 3 on expanders: BGIP Cor. 21 + size-degree (sp366)); new information starts at depth 2, b ~ 1e123 (q = 3), 1e128 (q = 2).
  - sp365 (2026-12-19): both GUE statements proved; unconditional for b >= 1e160 (leanchecker + nanoda).
    New information from depth 2 at b ~ 1e241 (q = 3) / 1e250 (q = 2); later than 364's 1e123/1e128 because
    365 fixes L = b^(7/80)/2e11, a crude explicit choice (loss about b^(1/80) log b, sp365 NOTES), where 364 left L free.
  - Depth threshold (sp366): by Filmus-Pitassi-Santhanam Thm 3.1, a depth-d bound exp(n^(omega(1/d))) for a
    CNF gives superpolynomial Frege bounds (one-way). 365's exponent is (7/160)/d, the 1/d shape, and by
    Galesi-Itsykson-Riazanov-Sofronova (Thm 1 upper half, large d) Tseitin mod 2 on G_b has depth-d proofs of
    size exp(b^(O(1/d))): no method crosses the threshold with Tseitin mod 2 on G_b, and local evaluation as a black box
    cannot beat D^(O(1)/d). For q = 2 the lower-bound shape was known (GIRS 2019, no MOD gates); Xiao adds
    MOD_p gates. The decoder line's remaining value is the method on a formula hard for Frege; none known.
  - sp367: Prop 3.2 needs only a 2^(-89(p+1)) good fraction (dim V <= 2^k dim U) at no cost, 2^(-k) at cost
    (k-1)a; Lean (prop32_rho, prop32_rho_free). Lowers what a candidate formula must supply; none named.
  - sp368: the shift construction gives no local evaluation for random unsatisfiable 3-CNF (W-subsystem
    inconsistent; computed, not proved for all n). Verdict: decoder line PARKED as a route toward NP; other
    constructions and formulas (PHP, clique) untouched; 360-367 stand as Lean results in the printed Section 2.2
    system (360-364 conditional; 365 unconditional on G_b for b >= 1e160; not certified as the literature's AC0[p]-Frege).
  - Pich-Santhanam: hypotheses are S^1_2-provability statements and EF lower bounds for truth-table
    formulas; nothing computable.
  - The merged hub already has Braun Thm 1.1 (L-pcx-036), a CNF form of Thm 9.1 (L-pcx-041) and Pang's
    degree-to-size relation (L-pcx-042). Remaining value: definitions (AC0[p]-Frege per Pang Def 8.1;
    Tseitin, open defs-draft 810097987478). Res(+) consolidation was posted on ae6342909cfd.
- Value per effort: HIGH. It is the only line where (i) the target statement is equivalent to a statement
  about NP (NP != coNP), (ii) 2026 brought new techniques that are AI-friendly and Lean-checked, (iii) the
  hub has definitions, and (iv) our own strengths (exact linear algebra over F2, moments) apply.
  Distance to P != NP remains very large: Res(xor) is far below Frege.

## 5. Other lines
  sp377 (moonshot, reading of CHOPRS TR19-168): non-localizable bounds exist (CHOPRS Thm 49: a language in E above
  frontier D; TC0_d parity wires; gate elimination's n-1 for parity), none for a problem at an NP-tied frontier.
  Frontier D concludes NQP not in NC1 (and parity P not in NC1, NP not in Formula[n^k] via Atserias-Mueller), nothing for NP not in NC1. Thm 49 fails with oracles only at its final brute-force inner
  function. A weakening suffices in principle, but at frontier D an additive per-oracle
  measure needs at least about N^0.01 per gate (for formulas the charge is multiplicative); gate elimination charges
  linearly and gives only O(N) (GHKK) anyway. Non-localizing is necessary, not sufficient (the paper's
  own reasoning).
  sp379 (bridge, stages 1-3): exact MCSP_3 sizes at N = 8 stay near input-count bounds (no signal); frontier D stated
  in Lean (statements only); threshold table: besides D, Atserias-Mueller Thm 10 vs Thm 25 is a same-model sharp
  frontier (PFML n^(2 eps -/+ delta)) whose conclusions are parity P not in NC1 (equivalently NP^(parity P)) and, by AM Thm 9(b), NP not in Formula[n^k] for all k; not NP not in NC1.
  Chen-Jin-Williams STOC 2020 (379 stage 4): MCSP[(log n)^c] proven n^(2-K/log log n)/s against probabilistic formulas;
  n^(2+eps) would give NP not in Formula[n^k] for all k (MCSP is sparse; Thm 1.3(3)), n^2 superpolylog only parity P not in NC1.
  sp380 (frontier C, almost-formulas, conclusion NP not in NC1): fix-shared-gates + correlation is capped at
  gamma = O(2^sqrt(n)/sqrt(n)) shared gates by a one-line formula (advantage 1/(2|YES|)); Thm 29 needs ~n^1.5 2^sqrt(n). Known: gamma ~ 0.98 log2 N.
  sp381 (frontier E, (n-k)-Clique vs AC0): bounds die above depth ~C (k = (log n)^C); at large depth the hypothesis implies a
  depth-independent 2^(l^delta) bound for the NP kernel language (=> NP not in NC1), so E adds no leverage there (CHOPRS Thm 14 template).
- 5a. Explicit lower bounds for NP functions in general models. Best by gate elimination: 4n - O(log n) gates
  over the full binary basis for a function in P (Mishra-Santhanam, ECCC TR26-260 rev. 1, Lean in
  cslib-frontier); for an NP-complete language itself, (17/7)n - o(n) for a binary encoding of 3-SAT
  (Yianni-Allahyar, arXiv 2611.30887) [P]; De Morgan formulas n^(3-o(1)) (Tal TR14-048). Barrier: Golovnev-Hirsch-
  Knop-Kulikov (ECCC TR16-119 rev. 1): gate elimination with m-substitutions and measures gates + alpha *
  inputs proves only O(n). For 1-substitutions and plain gate count they give at most 5 gates per
  substitution on f o MAJ3 (4 with a 4-gate MAJ3 circuit, project 346, Lean), and at most 11 + alpha on
  f o g1st. Mishra-Santhanam Remark 4.3 says the weights of their own potential cannot improve their
  coefficient 4; that is about their analysis, not a barrier theorem. The hub's elimination step fails
  with fan-in-3 oracle gates (5da8682d08d2; dubovikmaster first, 8 Dec) [project 346, Fable-reviewed].
  Claimed outside that form [C, 347 N1]: Omega(N (log N)^eta) for a logspace-uniform AC0 language (list
  distinctness; Weis, from OpenAI's omega = 9/4 paper) and for SAT on unit clauses (Zhou, arXiv 2611.38525,
  Thm 1.16), by bounding the volume of exact tensor networks of the truth table. Unrefereed; no independent
  check found (Weis reports a Lean check of his own; a secondary report credits Zamir and Williams with the
  Boolean consequence); not a premise. Project 357 followed every step from the imported bound (49) to the
  circuit bound; the claim holds only on condition of (49). Project 359: the conditional Lean theorem.
  Project 372 (source read, user's permission): (49) is Theorem 2.2 of OpenAI's "The matrix multiplication
  exponent is nine fourths" (24 Nov 2026, unrefereed) at k = F_2, t = 1 (networks agree after absorbing
  loops/parallel wires). Its proof: a reduction to tagged-permutation tensors (checked by hand and
  exhaustively for h = 1, 2) and two cases by whether the characteristic "has ports" (undecided for F_2; the
  texts say no classification is needed). Five top-level imports from two companion manuscripts (price
  calculus, a product theorem, an entropy bound, a descent proposition, an exact batch bound vol > k
  n^(1+delta)); statements read, proofs not checked. If characteristic 2 has ports, the batch bound gives
  circuit size > (n^(1+delta) - 2n - 4)/9 for a parity-P function. 357/359 stay conditional on unrefereed
  manuscripts; no bearing on NP vs P/poly.
  The 4n barrier frames gate elimination, not the record, if (49) holds. 5a stays work on verified bounds;
  no record-chasing on (4+eps)n until (49) is checked by others. The claimed bound is below N^(1+eps),
  concerns AC0-type functions (the hard SAT instances are unit clauses), and is not a route to NP. Over F_2
  the network volume is Theta(gates + witness bits + N) of a parity-nondeterministic circuit (two readers,
  possibly known), so (49) is a parity-circuit bound. Hub: the MetaComplexity gate-elimination library.
  Value per effort: MEDIUM.
  375 (reading of [C] Sec 12-15, OpenAI's Euclidean paper E, and the Anthropic vp-vnp contracting case; AI-written,
  unrefereed): the 2026 "compress, then diagonalize" arguments bound a universal GapP-type function. Run compression
  is common; the device is evaluated gate by gate ([C] Thm 12.1: n^(1+delta), Boolean only for parity-P-type functions
  and, as derived by us, only for characteristic 2, if it admits ports) or via parse trees (superpolynomial algebraic bounds, not Boolean). Our
  inference, not the texts': the compressor is ring identities, so existential (NP) acceptance is not covered; the
  gate-by-gate form seems to tolerate oracle gates of fan-in n^o(1), and if so would not be the technique magnification
  needs. E reaches flats by the same device (refuting the non-flat case), matching A's flat/contracting split (price definitions not compared).
- 5b. Bounded arithmetic. Atserias-Mueller, arXiv 2604.25251: S^1_2 is consistent with EXP not in P/poly;
  their open question: is S^1_2 consistent with superpolynomial lower bounds for NP? [S3]. This is evidence
  and guidance, not a route to a proof. Value per effort: LOW-MEDIUM (reading only).
- 5c. Fine-grained. With ETH reported refuted (statement and core proof read by us in 373), routes "from ETH" are closed; the refutations give only
  E^NP not in linear size [S3]. No route to NP.
- 5d. Wire lower bounds for E^NP (Nag, ECCC TR26-167, single author, [P]): almost-everywhere n^3/polylog
  wires against SYM∘THR and THR∘THR, with correlation 1/2 + n^(-c). Not NP [347, Q16].
- 5e. Negation-limited circuits. Fischer: P/poly needs at most Fisch(n) = ceil(log2(n+1)) NOT gates.
  Kardes, arXiv 2612.00464 [P]: NP not in P/poly iff some single-output NP family has size with Fisch(n) - 1
  NOT gates that is finite at every length and superpolynomial (Cor. 6.4); for monotone NP families the same at
  any CONSTANT distance c below ceil(log n) (Thm 1.3). At a growing distance the implication needs a size
  threshold (369, by hand from her Lemma 5.1 and Thm 5.2): with block width D, if a monotone NP family has, for
  every constant c, size above n^(D+c) with ceil(log2(ceil(n/D))) NOT gates for infinitely many n, then NP is
  not in P/poly; the converse is not implied for growing D. At log n - log log n + O(1) NOT gates the threshold
  is quasi-polynomial. Known: superpolynomial size up to log n - (2+o(1)) log log n NOT gates (Thm 1.2), of the
  form 2^(Omega(sqrt D / log D)) at width D [by hand], never above n^D. Barrier for the known method (348
  Prop. B, 369 S2): subcube-fibre arguments prove at most (D+1) 2^(D+1), below the threshold at every width;
  Rossman 2015 (depth O(log n), (1/2 - eps) log n NOT gates) is a different method, also far from it. The gap
  is the monotone cost of a band of D weight layers, between 2^(D^(1/2-o(1))) and n^(D+O(1)) s (thin
  interpolation; open at D = 2 whether a band costs more than a slice by a factor growing with n; 348, 358).
  sp371 (suggestive, exact SAT at n <= 7): with thresholds of x minus up to two variables as free inputs, gluing
  two adjacent slices costs at most 1 gate beyond the slices on 485 non-trivial instances; which thresholds are free
  matters (about n^D of them at width D).
  Value per effort: LOW until thin interpolation moves.
- 5f. KRW / formula depth. Chukhin-Kulikov-Mihajlin-Smal, arXiv 2611.36230 [P]: CC(F) <= CC(choose^k_F) +
  O(log k + log n), proving two Dinur-Meir conjectures and refuting a third in its uniform form. KRW gives
  P not in NC1, hence only route (c). Value per effort: LOW-MEDIUM (reading) [347, N3].
- 5g. Karp-Lipton. Hirsch-Volkovich, ECCC TR26-328 [P]: NP ⊆ P/poly implies PH = OL^P_2 = OM; fixed-polynomial
  lower bounds are known for OMIN, open for OM and for NP. Reading only [347, N6].
I know of no line stronger than 4 for our means. After the 347 pass: no claim on P vs NP, NP vs coNP or
NP vs P/poly from any lab or refereed source; the only new content that touches a general model is 5a [C].

## 6. Ranking (value per effort for pathfinding toward P != NP)
1. Proof complexity (line 4).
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

## 7. Project 345 (first): the proof-complexity route, exact statements and one computation
Target: turn line 4 into cards. Executor: Opus xhigh, about 4 h, 8 GB per job, own code only, papers only
(no third-party repositories; Braun's Lean repository is third-party and is NOT to be opened).
Deliverables:
- D1 [literature check, quotes with the sentence before and after]: Pich-Santhanam arXiv 2312.08163: the
  main theorems, which formulas, which system, which theory, and the exact direction to P != NP; Braun
  arXiv 2609.23015: Theorem 1.1, Theorem 9.1, Corollary 9.2, Remarks 9.3 and 9.4, Section 9.1; Pang
  arXiv 2610.00837 and ECCC TR26-316: main theorems and stated open problems; Davis-Robere TR26-055: what
  exactly is limited. Search 2026 arXiv/ECCC for anything newer.
- D2 [reading of hub code, read-only]: what the Defs/ProofComplexity* modules define, and which of D1's
  statements can be stated on them without new definitions.
- D3 [exact computation, own code]: Braun's separated-space dimension from Theorem 9.1 for bit-PHP at the
  smallest sizes (control: must reproduce his density) and for Tseitin (negative control: must be 0), then
  for unary PHP and one more candidate. Report dimensions exactly; say which runs are exhaustive.
- D4 [Lean, only if D2 allows]: the statement (not the proof) of the criterion against the hub's
  definitions, plus one small proved lemma it needs. No sorry in anything called proved.
- D5: a ranked list of five to ten hub cards (question or prove), each with its exact statement and why it is
  bounded; DONE.md; one post-ready text.
Stop conditions: if D1 shows the Pich-Santhanam hypothesis is about formulas far from anything computable,
say so and keep only the Res(xor) part.

## 8. Project 346 (second): explicit NP lower bounds and the localization test
Target: lines 5a and 1 on the hub's existing circuit code. Executor: Opus xhigh, about 3 h.
Deliverables:
- D1 [literature check with quotes]: Mishra-Santhanam TR26-260 (statement, function, basis, what is in Lean);
  the Golovnev-Hirsch-Knop-Kulikov barrier (exact form of the excluded arguments); the best bounds for
  affine dispersers and for the De Morgan basis; Atserias-Mueller arXiv 2503.24061 (exact magnification
  statement and what it says about locality); McKay-Murray-Williams and Chen-Jin-Williams main theorems.
- D2 [reading of hub code, read-only]: the gate-elimination lemmas in the MetaComplexity library and which
  explicit bound the hub already holds.
- D3 [by hand, then Lean if short]: the localization test: does the hub's strongest gate-elimination lemma
  still hold when the circuit may use oracle gates of fan-in n^eps? A yes or no with the failing step named.
- D4 [exact computation]: minimal circuit sizes by exhaustive search for two or three candidate functions at
  n <= 5 over the full binary basis, to test any proposed potential function. Label exhaustive runs.
- D5: three to six hub cards with exact statements; DONE.md; one post-ready text.

## 9. What I did not do
Done in project 347 (LITREVIEW.md): [S3]/[mem] statements of Sections 0, 2, 3, 5 re-read; ECCC 2025-2026,
arXiv cs.CC, STOC/FOCS/CCC/ITCS 2026 lists and three blogs searched. Still not read: Kannan 1982 and
Buergisser 2000 in the original; Hirahara-Ilango FOCS 2025; the Weis manuscript and the lab preprints
(GitHub); the ITCS 2027 list. Magnification statements of McKay-Murray-Williams, Chen-Jin-Williams and
Atserias-Mueller are project 346's.
