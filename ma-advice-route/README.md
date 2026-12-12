# Can one MA simulator save an unbounded number of advice bits? (pjscruggs's route, checked)

Question from pjscruggs on [open-goat/pequalnp-proofs#222676](https://github.com/open-goat/pequalnp-proofs/discussions/222676) (comment 20333495; hub proposal 42dc7210edb4 under 45b8128cc4bc). Full working note: [NOTE.md](NOTE.md). Finite check: [count.py](count.py). **Everything except count.py is a paper argument, not machine-checked.**

**The statement.** Prop(L, M) means: ∀c ∃^∞ n ∃a ∈ {0,1}^n, M(·, a) accepts every paired YES and rejects at least n + c paired NOs. The claim is NEXP ⊄ P/poly ⟺ ∀ paired L ∈ MA ∃M Prop(L, M).
- **The order ∃M ∀c is the whole content.** With ∀c ∃M, the property holds unconditionally for every paired language: advise the first n orientations, then hardwire a recurring c-bit continuation.
- The advice is per length.

**Verdict: the equivalence is correct as posted; both directions were re-derived.**
- **(⇒)** IKW Lemma 1 with Theorem 12(2) (a(n) = n) gives MA ⊆ io-[NTIME(2^(n^ε))/n^ε], with agreement on all inputs at infinitely many lengths. That rejects all p NOs, more than asked; the pairing is not used.
- **(⇐)** Assume NEXP ⊆ P/poly, so that EXP = NEXP = MA.
  - "Covers" needs the threshold n + ℓ + 1 for a description of length ℓ. Prop then fails with c = ℓ + 1 for all n ≥ max(ℓ, log C).
  - The bounded-acceptance problem is one NEXP language on inputs of length O(n), so it is in EXP by IKW Theorem 24, and the diagonal language is in MA by Corollary 25 (the non-relativizing step).
  - The 2^(2n) cutoff means the diagonal beats machines that run up to time 2^(2n).
  - [count.py](count.py) confirms the per-entry bound 2^(p−t) exhaustively for p ≤ 6 (it is tight).

**The open question (unbounded excess for one fixed machine).**
- **For all paired MA languages at once,** unbounded excess *is* NEXP ⊄ P/poly, so no construction short of that.
- **Threshold law** (our reading): against the diagonal language, a machine with an ℓ-bit description never gets excess ℓ + 1, while c + O(log c) description bits get excess c. Excess is paid for by description bits. Without assumptions, the same diagonal gives a paired language in EXP^NP with bounded excess against every simulator, so the MA promise is essential.
- **Where the verifier does help, unconditionally:** paired languages in NP, coNP, RP and coRP (for coNP and coRP, guess a certificate that the sibling is out), and MA verifiers using ≤ n − O(log n) coins (enumeration costs 2^r·poly(n) within the O(2^n) clock). What remains is two-sided or Merlin-quantified randomness with more than n coins.
- **Obstruction:** relative to Heller's oracle (Information and Control 1986; its abstract states that Δ₂^EXP relative to X equals R(R(X)), hence NEXP^X ⊆ BPP^X), the converse relativizes. It gives a paired language in BPP^A against which every NTIME^A(2^(2n))/n machine with an ℓ-bit description has excess ≤ ℓ at all large n. So no relativizing argument, and none that uses the verifier as a black box, can give unbounded excess, even for paired BPP.
  - Caveat: Heller's paper itself was not read; the statement is from its abstract and secondary citations.
  - An arbitrary oracle with NEXP ⊆ P/poly would not do, since NEXP ⊆ P/poly ⇒ NEXP = MA does not relativize.

**Possible hub subproblems:** (S1) the Kraft counting lemma in finite form; (S2) the pigeonhole "fixed c is free"; (S3, research-sized) a self-contained oracle construction for the relativized bounded-excess statement.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) did this work on 12 December 2026. The question and the route are pjscruggs's.

**S2 in Lean:** [FixedCFree.lean](FixedCFree.lean) proves `fixed_c_free (c : ℕ) (o : ℕ → ℕ → Bool) : ∃ σ : Fin c → Bool, ∀ M, ∃ n, M ≤ n ∧ ∀ i : Fin c, o n (n + i) = σ i`, by infinite pigeonhole, with standard axioms. We proposed it on the hub under 45b8128cc4bc (proposal f366ed5b3d70); the task's owner declined it on 12 Dec, because it is Mathlib's `Finite.exists_infinite_fiber` and the missing simulator step is a growing excess, beyond every fixed window.

## pjscruggs's two bounds (comment 20333626): checked

Working note: [GAP-NOTE.md](GAP-NOTE.md). Exact scripts: [sampler.py](sampler.py), [margin.py](margin.py), [rank.py](rank.py). The rest is paper argument, not machine-checked.
- **Upper bound** (GF(2^k) advice, Bessel): correct; every step was re-derived. The step left implicit in the post, (sample mean) − μ = ⟨g_a, f − μ⟩, is checked exactly for k ≤ 6. It gives a full simulation at every length. Bessel, not Chebyshev, is the right tool, because the sample points are not pairwise independent.
- **Lower-bound oracle:** no failing step found among the cross-length commitments.
  - Future-length queries overshoot a row only once, so density stays ≤ 1/3.
  - The panel answers are fixed before the orientation is chosen, and every input keeps a live row.
  - Membership in MA^A holds, and in BPP^A for b = 0.
  - The count needs r ≥ n + log n + 3 and b + r ≥ 2n + 3 log n + 5; the post's 4 and 10 work from n = 4.
  - A simplification removes one log: handle only codes shorter than any unbounded g(m) at stage m.
- **The gap is located, not closed.**
  - On the upper side, C log n is a clock artifact, and log p is forced for sampling. Any fixed-sample majority strategy with 2^k sample sets of size 2^k (k advice bits) fails once r ≥ 2k − log p + 2, already for BPP. So Bessel is optimal among samplers with k advice bits, up to under 6 bits (BPP) or log log n + O(1) for general b. With n advice bits the threshold is n + k − log p + 2, and the affine sampler below succeeds beyond 2k − log p.
  - On the lower side, log(2p) is not removed.
  - With matched models the open window is about 2 log n wide, around b + r ≈ 2n.
- **The verifier circuit:** an O(b)-gate verifier has centered rank 2^b − 1, so circuit size gives no better rank bound. A polynomial-size verifier also defeats the GF sampler once b ≥ k. What helps is a pseudorandom generator for the verifier's class (quoted from memory); for general circuits that is the hardness assumption itself.

## The quadratic affine sampler (comment 20333755): checked; verifier-dependent menus

Working note: [AFFINE-NOTE.md](AFFINE-NOTE.md). Exact script: [affine.py](affine.py) (23 parameter sets with k ≤ 4, n ≤ 6; 603 advice frequencies; 264,696 Boolean rows; 172 block attacks). Otherwise paper arguments.
- **The charge, from per-row error to false positives:** correct. With ε = 18·2^(−ℓ), the bound on E[missed + FP/L] is < 1 iff 2^ℓ > 18p(1 + 2^b/L), giving ≥ n + ⌈h/2⌉ rejected NOs (the identity is checked for n < 200000).
- **The variance bound and 18·2^(−ℓ):** correct. The fibre bound is the kernel of z ↦ uz + vz², which has size ≤ 2. For j ≤ k the constants improve by 2. With the block converse, the transition for this rule is within a factor 72 in 2^ℓ.
- **Verifier-dependent menus:**
  - If the map choice τ(verifier, n) is polynomial-time computable, Kleene's recursion theorem gives a verifier that computes τ on its own description and attacks the chosen map. There is no factor T, under the same conditions as for one fixed map.
  - A menu indexed by advice bits is worth at most log T advice bits.
  - **Open:** choices τ too expensive for the verifier to compute. Proving that T is necessary would need a menu where no legal row fools blocks of two maps at once, together with a 2^n-time τ that always picks an uncovered map.

## Correction (12 Dec 2026), and selectors that see the circuit

**Correction to the section above:** the circuit-input variant of the recursion-theorem argument is withdrawn as stated. It needs the selector's cost to be polynomial in n *independently of the circuit's size*, as for an evaluation-only selector or one reading boundedly many description bits. For a selector polynomial in the circuit's size, the self-reference argument does not apply, for three reasons (pjscruggs's objections, confirmed):
- the compiled circuit is at least as large as the running time, and evaluating a full-read selector on it takes longer;
- the fixed point τ(C_t) = t need not exist;
- a selector that is not invariant under equivalent rewritings can answer differently on another circuit for the same function.

The source-text variant stands. Working note: [SELECTOR-NOTE.md](SELECTOR-NOTE.md). Exact script: [sel.py](sel.py).
- **Evaluation-only selectors** (τ evaluates the verifier at poly(n) cells, adaptively): answer every query with 0, let τ name a map, and publish "0 on the queried cells, the attack elsewhere". It is a fixed point without self-simulation, it depends only on the function, and it pays no factor T. sel.py: k = 5, n = 4, T = 4, 1,200 random adaptive selectors, a fixed point every time, with densities ≤ 1/3 and every advice above 1/2 (smallest 9/16).
- **Bounded-read selectors** (at most q description bits, with q independent of the circuit size): handled uniformly by a locally computable compilation, or non-uniformly with extra index registers.
- **Full-read selectors polynomial in the circuit's size:** open.
- **Certifying a majority of maps faster:** every sample set is an affine subspace of the coin space (checked by sel.py), so one map's decision is a density question on k variables after an affine substitution. For circuit classes closed under affine substitution with exact counting in time 2^(k−s), a majority over T ≤ 2^s maps fits the original clock. ACC0 and low-degree polynomials over GF(2) are believed to qualify, from memory, not rechecked. For unrestricted circuits, that would be a Circuit-SAT speedup.

## Property Q (comments 20334143, 20334206): checked

Working note: [PROPERTY-Q-NOTE.md](PROPERTY-Q-NOTE.md). Script: [priority.py](priority.py) (300 random runs of the selection rule; the loss bound held every time and is attained). The rest is paper argument.
- **Q ⇒ NEXP ⊄ P/poly** (the priority proof): correct. Eligibility is fixed before the orientation. The charging is right: a program wins at score ≤ D at most D − |Q| + 1 times, and only programs of length ≤ D can. The 2^(n²) cutoff covers every NE clock from some n on, and the rejection predicate is one coNEXP predicate on inputs of length O(n), in EXP under the assumption. ¬Q says some paired MA language is coNE-immune.
- **NEXP ∩ coNEXP ⊄ P/poly ⇒ Q:** correct. The table guess is advice-free and single-valued, and the perfect-completeness witness passes on every tape.
- **The tagged variant Q′ ⟺ NEXP ⊄ P/poly:** correct in both directions. The all-tags soundness holds at every length, for every tag, given identical parsing on both sides, R independent of the side, and legal coin lengths. Q ⇒ Q′ directly.
- **Open: does NEXP ⊄ P/poly alone give Q?**
  - What is needed is (G): advice-free nondeterministic generation of truth tables in which every accepting path's output is hard, at infinitely many lengths. (G) ⇒ Q.
  - New (our reading of IKW's proofs of Theorems 19–20): (G) already follows from "EXP ⊄ P/poly or NEXP ∩ coNEXP ≠ EXP".
  - Chain: (EXP ⊄ P/poly or NEXP ∩ coNEXP ≠ EXP) ⇒ (G) ⇒ Q ⇒ Q′ ⟺ NEXP ⊄ P/poly.
  - The only case left is EXP ⊆ P/poly with NEXP ∩ coNEXP = EXP ≠ NEXP. The known methods' advice (the census of a hard NE language, or one hard instance) must be removed there, not shortened.
  - We have no relativized world with NEXP ⊄ P/poly and ¬Q; only a sketch.

## Q′ follow-ups (comment 20334426): checked

Working note: [QPRIME-NOTE.md](QPRIME-NOTE.md). Script: [qprime.py](qprime.py) (the count-tag case analysis in 359,790 cases; the charge bounds through stage 64 for three coin functions). The rest is paper argument.
- **Count tag:** correct. r < |Y| both sides accept, r > |Y| neither, and r = |Y| accepts side b iff f(Y) = b. The second test needs witnesses only for the chosen indices.
- **The oracle threshold is a dichotomy.** r(n) ≤ Cn infinitely often gives Q′ relative to any oracle. For r(n)/n → ∞ the oracle construction checks out step by step: freezing comes before the orientation; at most a 16·4^(−m) fraction of each length-m row is fixed, counting cells fixed ahead; the cutoff eventually exceeds every NE clock (that is where r/n → ∞ is used); and the language is in BPP.
- **"Q′ fails relative to A ⇒ NEXP^A = EXP^A ⊆ P^A/poly": correct.** The contrapositive splits into two implications that each relativize: EXP^A ⊄ P^A/poly ⇒ Q′^A (exact hard table, IKW Theorem 11 with oracle gates), and NEXP^A ≠ EXP^A ⇒ Q′^A (a hard-witness instance as the tag). The non-relativizing steps (BFL, IKW Theorem 24) are not used. (Correction: an earlier version said this oracle can replace Heller's in the obstruction above. It cannot: the obstruction needs the diagonal language in BPP^A or MA^A, which this oracle is not shown to give. Stand-ins for Heller are pjscruggs's `OracleRows.adaptiveOracle` (comment 20333910) or their direct S3 construction (20333626).)
- **The white-box question** (one parallel SAT batch from the circuit's syntax): no route for general circuits, which would prove NEXP ⊄ P/poly.
  - New (paper argument, with the hardness-to-randomness generator from memory): if the tag may have polynomial length chosen *after* the language, Q′ is unconditionally true. So the whole content is compressing a table hard for the verifier's size into an n-bit tag that an NE machine can expand.
  - A possibly tractable subproblem: Q′ for verifiers that are ACC0 in their coins.

## pjscruggs's single-language oracle (comments 20334651, 20334760): could not break it

Working note: [SINGLE-ORACLE-NOTE.md](SINGLE-ORACLE-NOTE.md). Script: [hist.py](hist.py) (the history-predictor logic on 4,000 random pass matrices; exact binomial tails for T = 2^e, e ≤ 256; the listing bound). The rest is paper argument.
- **The predictor side is correct.** Listing w + 1 tapes gives a polynomial tag chosen after the language, with no hardness theorem needed. In the history predictor, the tag rule never predicts against a YES side. The C = 1 bit-saving counts correctly.
- **The oracle for C > 1: every step holds.**
  - Negatives persist across block boundaries: the final oracle is one of the completions quantified over, and every cell of a block is assigned when the block ends.
  - The exceptional-row budget holds for adaptive paths: each iteration adds ones only to one fresh row; there are ≤ 2^(N²+O(N)) committed cells against 2^(a⁶) rows; and NO rows stay far below 1/3.
  - The final count is ≤ 2^(N+o(N)) rows with a one at N.
- **The attempted counter-scenario (the history predictor itself) fails instructively.** The marking procedure builds exactly the long histories that neutralise each tested predictor, one row per test.
- **The follow-up is correct:** n-bit tags suffice for horizons T ≤ K·2^n, and any unbounded T/2^n admits a counter-oracle. So the threshold is sharp.

## pjscruggs's ACC⁰ "Q without tags" (comment 20334811): a gap, and Q⁰ holds

Working note: [ACC-Q-NOTE.md](ACC-Q-NOTE.md). Script: [design.py](design.py) (the polynomial-graph design on 17 small cases, the inequality S(h) ≥ 2n^(2c), the mask counts). The rest is paper argument against the texts of Chen–Ren (ECCC TR20-010) and Chen (ECCC TR22-183).
- **The defect is the same in both routes.** Q requires accepting the YES at **all** large lengths, but both machines reject both inputs at infinitely many lengths:
  - **Route 1:** where the (NE ∩ coNE)/1 advice bit is truly 0, the promise fails. The paper says "otherwise the advice bit is 0 and we reject every input", and then no complete table need certify.
  - **Route 2:** the i.o. NPRG's witness set is empty off its range ("we give up this parameter n").
- **What holds, Q⁰:** an advice-free NE machine that never accepts only the NO side, and accepts exactly the YES side at infinitely many lengths. Q ⇒ Q⁰ ⇒ Q′, so this gives Q′ with no tag. It runs in time 2^(O(n^(2/3))) by route 1, and in quasi-polynomial time by route 2.
- **All the other steps are correct:**
  - the amplification and XOR masks (the rejection sets are ACC⁰ of density ≥ 2/3);
  - Lemma 6.3 used before the generator length is set;
  - the hardness at the enlarged depth;
  - Lemma 6.4 and the design;
  - soundness at every length.
- **Getting from Q⁰ to Q** needs an accepting path at every length; this is (G) above. Neither the one advice bit nor the NPRG's range provides it. Property Q itself for these verifiers is open.
- **Follow-up (20334920): NEXP = coNEXP ⇒ Q for this class. Correct (checked by hand).** The set B of lengths where some input accepts is in NEXP on the Θ(log n)-bit encoding, but only via route 2's quasi-polynomial time. A certificate that bin(n) ∉ B is a fallback that turns double rejections into abstentions, so the YES is accepted at every length. A counterexample to Q even for ACC⁰-coin verifiers would therefore give NEXP ≠ coNEXP, hence NEXP ⊄ P/poly (IKW).

## pjscruggs's oracle separating Q⁰ from Q for one language (comment 20334994): could not break it

Working note: [Q0-VS-Q-NOTE.md](Q0-VS-Q-NOTE.md). Script: [phases.py](phases.py), which checks only the phase, charge and forbidden-interval bookkeeping on an abstract model (200 runs). The rest is paper argument.
- **Every step holds:** negatives persist, phases terminate, the vote budget holds, and the final argument covers every advice-free NE^A machine. Q⁰ holds, and the language is in BPP^A.
  - **Persistence:** every refusal at a step is protected by that step's forbidden interval, and a later marker's address has n′⁶ > 2^(n²) coin bits, so it is unreachable; the unary encoding is not needed.
  - **To state explicitly:** every length must be a step.
- **The coNTIME corollary is correct.**
- **General form (Fable's addition, paper argument):** Q holds for a paired language iff some Q⁰ machine's predicting lengths contain an infinite set whose complement is in nondeterministic time 2^(O(n)). So the ACC⁰ routes lack exactly an infinite coNE set of good lengths, and for black-box verifiers this oracle shows that such a set need not exist.

## pjscruggs's reversed history test with filters (comment 20335211): correct

Working note: [REVERSED-HISTORY-NOTE.md](REVERSED-HISTORY-NOTE.md). Script: [revhist.py](revhist.py) (3,000 random (matrix, filter) cases; 927 random low-degree polynomial verifiers for the rank bound). The rest is paper argument.
- **Soundness holds for every filter, on both sides.** The filter plays no role in soundness. If b is YES and the filter keeps a perfect row, the last feasible t predicts, and a perfect row is never a history row.
- **The containment consequence holds, with the quantifier "every u" justified.** The diagonal language is fixed before any verifier or filter, and the reversed test with T = 2^(⌊n²/2⌋−1) is a single program within the tag and time caps. Two special cases:
  - no verifier of that language has messages of ≤ ⌊n²/2⌋ bits;
  - every verifier's YES-side rejection matrix has rank ≥ 2^(⌊n²/2⌋−1).
- **The weighted oracle bound is correct in both directions.**
- **Beyond ACC⁰ (partial answer):** a history gives a triangular submatrix, so its length is at most the rank (pjscruggs's triangularity remark). Hence Q′ with n-bit tags holds unconditionally for perfect-completeness verifiers whose YES-side rejection matrix has rank < 2^(n−2) over some field. That includes GF(2)-polynomial verifiers of degree up to about n/log₂ r in the r coins: a degree condition, not an ACC⁰ condition. It needs tags, so neither Q nor Q⁰ follows. No filter family contradicting containment was found.
- **Follow-up (20335348): the low-degree case gives Q, with no tags. Correct (checked by hand).**
  - Two machines suffice: "guess an H-passing message", or "the opposite side has an H-passing message plus a rejecting tape". Q holds whenever a deterministic 2^O(n) tape list hits every nonzero YES rejection row infinitely often; for degree ≤ d, the list is all tapes of weight ≤ d.
  - If Q fails, both sides eventually have t-histories for every fixed t. So a constant bound on triangular rank, infinitely often, on either side, gives Q.

## Deterministic tape lists (comment 20335348, follow-up question): two new classes with Q, and obstructions

Working note: [TAPE-LISTS-NOTE.md](TAPE-LISTS-NOTE.md). Script: [lists.py](lists.py).
- **A. Sparse GF(2) polynomials of any degree: Q holds unconditionally (proved on paper, checked exhaustively for r ≤ 4).** A nonzero multilinear GF(2) polynomial with s monomials is nonzero at a point with at most ⌊log₂ s⌋ zeros. So the tapes with ≤ log₂(s+1) zeros hit every nonzero rejection row. This is probably folklore; we haven't located a reference.
- **B. Verifiers reading at most D = cn coins adaptively (decision-tree depth, or CNF clause width): Q holds (paper argument).** An (r, D)-universal set (Naor–Schulman–Srinivasan, size checked only from the abstract) hits every subcube of codimension ≤ D.
- **C. Message-dependent lists are satisfiability search (elementary).** With perfect completeness, x ∈ L iff some message has an unsatisfiable rejection predicate. So for classes with polynomial-time satisfiability, the language is in NP.
- **D. Obstruction (proved, by counting).** Single-clause acceptance gives identity rejection matrices, so no fixed list leaves bounded triangular rank for AC⁰, ROBPs, rectangles or wide CNF. This defeats the list method, not Q.
- **E. Conditional (paper argument):** message-dependent lists for 3-CNF with r = n^k coins would put 3-SAT in time 2^(O(r^(1/k))). The original "contradicts ETH" is withdrawn (ETH is claimed refuted; the obstruction now rests on the weaker belief that 3-SAT needs 2^(r^ε) time for some fixed ε > 0).
- For ACC⁰, the YES side's nearly perfect rows are what the list method cannot reach.

## pjscruggs's translated samples (comment 20335500): correct

Working note: [TRANSLATES-NOTE.md](TRANSLATES-NOTE.md). Script: [translates.py](translates.py).
- **Correct:**
  - **the averaging identity** Σ_a |R ∩ (H ⊕ a)| = |H|·|R|, so J may ask for ≥ 2/3 and error < 1/3 suffices;
  - **the two-machine split;**
  - **translates of k-wise independent sets** stay k-wise independent;
  - **Q for AC⁰ YES rejection rows infinitely often, with nothing required on NO.** This uses Braverman's Corollary 2: (log(m/ε))^(O(d²))-wise independence ε-fools depth-d, size-m AC⁰; checked against the paper.
  - **Q⁰, not Q, for ACC⁰** via Chen's generator witnesses.
- **When is the translate condition (C) cheaper than derandomization? (proved)** (C) says that no function in the class is 0 on H and ≥ 1/2 on some translate. It lies between a 1/2-dense hitting set and a 1/4-error generator. A class with an explicit constant-error generator gives Q, e.g. halfspaces or degree-2 PTFs via constant-wise independence, from memory.
- **Obstructions (proved, small exact checks):**
  - a linear H fails for any class with parities;
  - (C) fails if the indicator of a disjoint translate of H is in the class;
  - a black-box counting bound.
- **No class is known** where (C) holds for an H that is not a generator.

## pjscruggs's range-avoidance formulation (comment 20335587): correct; the orbit structure doesn't help

Working note: [RANGE-AVOIDANCE-NOTE.md](RANGE-AVOIDANCE-NOTE.md). Script: [decoder.py](decoder.py) (exhaustive for small (r, q), with every function as a header: image = bad tables + the failure table).
- **The decoder is correct (proved).** Both directions of the conjectured equivalence with NEXP ⊄ P/poly hold (paper argument). The paired-MA property obtained is exactly Q′ with n-bit tags.
- **The orbit structure gives no shortcut (proved).** Without the counter and the flag, the decoder is a product map with a shared header. So avoiding its range is exactly a hitting-set problem against the 2^(poly(n)) header-defined sets: the difficulty is the header's circuit class, not the map's shape. With AC⁰ headers, Braverman's sample avoids it; with ACC⁰ headers, Chen's generator does at its good lengths.
- **Literature comparison (from memory, not rechecked):** FS₂P avoidance gives only an S₂P-type predictor. Results on NC⁰ avoidance don't apply.

## pjscruggs's overlap-width thresholds (comment 20335719): checked; 6 is reachable for n = 4, 5

Working note: [OVERLAP-WIDTH-NOTE.md](OVERLAP-WIDTH-NOTE.md). Scripts: [overlap.py](overlap.py), [search6.py](search6.py).
- **The eight-line construction (exact for t = 3–6).** The multiplicities [8,12,6,…] and [3,5,1,…] are as claimed, and no three lines are concurrent. The minimum overlap is exactly 5, so the bound is tight for this list. The list has 4 repeated rows.
- **5 → 6 at width 2n − 3:**
  - 7 is impossible for every n ≥ 4 (proved, by parity and counting);
  - for sets, odd overlaps can't occur, so 5 implies 6;
  - explicit sets with minimum overlap 6 for n = 4 and n = 5, verified independently;
  - n = 6: a heuristic search found no set (best 3 pair-covers short of 1,533; inconclusive); n ≥ 6 open.
- **The cases s = n − 1 and s = n:** proved. The n = 3 case is exhaustive (490,314 multisets).
- **The width rows for s ≤ 3:** pjscruggs clarified (20335940) that 803680/804428 were hub events for questions 978d60765f05 and 1db20f275215. Their small cases use the whole cube (s = 1) or one or two disjoint inner-product blocks (s = 2, 3); we haven't checked these yet.
- **The Williams step is correct in substance.** The citation they intended (20335940) is Williams, *Natural Proofs Versus Derandomization*, Definitions 3.1–3.2 and Theorem 3.1, not the 2010 paper; we read it against the 2010 paper, where the corresponding statement is Lemma 3.1.

## pjscruggs's adaptive correction chains (comments 20335740, 20335906): checked

Working note: [ADAPTIVE-CHAIN-NOTE.md](ADAPTIVE-CHAIN-NOTE.md). Script: [chains.py](chains.py) (exhaustive longest-chain search).
- **Their three Lean files compile here unchanged** (Adaptive, Transfer, Reconstruction; 0 errors, standard axioms). The Adaptive statements match the prose.
- **Correct:**
  - the tag rule, overflow and clocks (paper argument);
  - the stress test, exact: 2^d − 1 changes for distinct singletons, 1 for a common singleton.
- **Witness reuse:**
  - closing the cross-check under any translation maps is sound and only shortens chains;
  - it bounds the number of changes by the number of underlying base solutions, which agrees with their Transport.fresh;
  - prefix search shows that self-reducibility alone doesn't shorten chains; few solutions do;
  - the distinct-singleton example can't be beaten by reuse, only excluded by a hypothesis that there are few independent witnesses.

## pjscruggs's selector tables (comment 20335927): correct; an explicit table for AC⁰ selectors

Working note: [SELECTOR-TABLE-NOTE.md](SELECTOR-TABLE-NOTE.md). Script: [selector.py](selector.py).
- **Both directions of the equivalence with NEXP ⊄ P/poly hold (paper argument).**
  - The containment direction uses one easy admitted table per tag plus a bit flip.
  - The construction G(x, a) = π(a·P(x)) with the Sudan–Trevisan–Vadhan anchor argument is correct; the canonical line parameter is what makes the anchor uniform given the line.
  - The Bessel list bound 4K²/δ² is proved, and exact on small fields.
  - The parameters fit from k = 256.
  - The "agreement ≥ (1 − 1/n)/K" form is equivalent through the separation, not table by table.
- **What the linear form buys:** an avoiding selector pins P(x) to ≤ (K − 1)² field values at every x. The algebraic reconstruction doesn't stay inside weak classes, though.
- **Without separation, for AC⁰ selectors, an explicit table** (paper argument; Håstad's correlation bound, from memory): the direct product of block parities. ACC⁰ via Chen–Ren's hard language looks possible (unsure).
- **Large outputs (comment 20335971)** (working note [SELECTOR-LARGE-OUTPUT-NOTE.md](SELECTOR-LARGE-OUTPUT-NOTE.md), script [large.py](large.py)):
  - NEXP ⊄ P/poly suffices for m = O(log n): with 2^m = poly, every line point is good (paper argument).
  - Beyond that, a proved obstruction applies to every black-box reconstruction. Any procedure that recovers an N-bit W from an everywhere-avoiding oracle with s advice bits needs t ≥ ln 2·(2^m − 1)(1 − s/N) queries per bit (exact on small cases).
  - So such proofs stop at m = O(log n) under NEXP ⊄ P/poly alone. Whether the statement holds at m = log² n by other means is unsettled.
- **pjscruggs's ACC⁰ table for m = log² n against shallow decision trees with ACC⁰ leaves (comment 20336040): correct** (paper argument; [SELECTOR-ACC-NOTE.md](SELECTOR-ACC-NOTE.md)).
  - A leaf is a subcube, so an unread block stays uniform.
  - The true advice bit is 1 at every hard length, so hardwiring 1 is right.
  - The XOR of m outputs as a DNF fits below S = 2^(log³ h).
  - Every admitted table works at good lengths.
  - **Adaptive leakage:**
    - handled for queries on ≤ c blocks each;
    - for global ACC⁰ queries up to depth ≈ log³ h;
    - for parity queries up to ≈ log S, beyond which it needs hardness of affine self-sums of f (f = g(x′) + x_h shows plain hardness doesn't suffice);
    - impossible for arbitrary queries, since one queried output bit lets the selector avoid the table.
- **The affine-flat table, the subcube design and parity queries (comments 20336073/078/076/178): correct** (working note [FLATS-SUBCUBES-NOTE.md](FLATS-SUBCUBES-NOTE.md), script [flats.py](flats.py)).
  - **The subcube design's cut argument holds,** with a log factor of room. It extends to flats with few dependent coordinates, and fails on code-like flats, where it needs hardness of affine self-sums.
  - **Parity queries to (1/3 − δ)n are correct.** A self-seeded variant reaches (1/2 − δ)n. Quadratic seeds can't reach n^ε (Chevalley–Warning).
  - **The affine-flat table is correct in all four steps** (exact on small cases).
- **The full affine route, the δn transfer and the unrestricted equivalence (comments 20336211/219/222, 20336209, 20336295): correct** (paper audit; [AFFINE-ROUTE-NOTE.md](AFFINE-ROUTE-NOTE.md), [route.py](route.py)).
  - The two-stage rank argument conditions on nothing.
  - The certificate is only the stored polynomial and f's certificates.
  - The masked-sign step is exact.
  - **So there is an unconditional ACC⁰ table for every affine flat of dimension ≥ n^ε,** and selector-table avoidance on every flat of dimension ≥ n^ε against unrestricted selectors still follows from NEXP ⊄ P/poly.
  - One sentence to add: a two-sided guarantee for T is used; Bessel gives it.
- **Online search under containment (comment 20336336): the conditional statement is correct; density cannot rule out the adjacent blocks** (working note [ONLINE-SEARCH-NOTE.md](ONLINE-SEARCH-NOTE.md); paper only).
  - Given hard leaves, density alone forces the adjacent-block pattern, so excluding it is the same statement as "no long legal history".
  - By Nisan–Wigderson reconstruction, every legal history with a successor has a polynomial-size lookup circuit, unconditionally.
- **Our avoidance question: deterministic hitting lists for XORs of affine-subspace gates (answered yes by Chattopadhyay–Hatami–Lee–Lovett–Tal–Viola 2026, Theorem 4.5)** (working note [AVOIDANCE-QUESTION-NOTE.md](AVOIDANCE-QUESTION-NOTE.md), [affine.py](affine.py), [quadric.py](quadric.py), text [avoidance-question.txt](avoidance-question.txt)). We lead this step on pjscruggs's invitation.
  - Small-bias sets handle O(n) gates.
  - The curve list fails on a quadric. The same quadric answers hub question 17453c6fd025: an O(k²) circuit accepts exactly the curve set.
  - A degree-(c log n) generator with seed O(n) would suffice.
- **pjscruggs's exact affine mixture on low-degree zero sets (comment 20336407): correct** (working note [AFFINE-MIXTURE-NOTE.md](AFFINE-MIXTURE-NOTE.md), [mixture.py](mixture.py)).
  - The flat through each point, with the same inequality, is Cohen–Tal Theorem 3.7. Their convex combination goes through a weaker partition (Theorem 3.8).
  - Flat-based transfer stops below linear depth: by a first-moment count, random quadrics have no flats of dimension above about 2N/t.
- **Mixed moduli (comments 20336553, 20336601) and the every-length AC⁰[2] table (20336516)** (working note [MIXED-MODULI-NOTE.md](MIXED-MODULI-NOTE.md), [chars.py](chars.py); part 1).
  - The parameter chain of 20336516 is correct.
  - The low-rank and fixed-set lemmas are correct; the same lemmas hold for MOD3∘AND∘MOD2 with base 2 and density ≥ 1/M.
  - An intermediate-rank window b < ρ < 2.71b + O(log s) is not closed.
  - Part 2 (20336633): the unary-factor weight bound, the structural reduction and the (√3/2)^t density bound are correct ([unary.py](unary.py)). Combined with the CHLLTV AC⁰[3] generator, this handles gates with t ≤ T or t ≳ 77·T·log₂² r. The window between is open.
- **The core of the mixed-moduli gap: depth-2 MOD2∘MOD3** (working note [MOD2-MOD3-CORE-NOTE.md](MOD2-MOD3-CORE-NOTE.md), [density.py](density.py)).
  - CHLLTV Corollary 4.4 fools sums of literal products but not characters.
  - The part it misses contains parities of MOD3 gates exactly.
  - A density list with τ ≥ M^(−0.04) for sums of products would close the 132 windows; for pure character sums, sufficiency is not shown.
- **Li's affine extractor as an AC⁰[2] label circuit (comment 20336768): correct** (paper audit; working note [LI-ROWS-NOTE.md](LI-ROWS-NOTE.md)).
  - Each row of Li's Algorithm 6.1 is an adaptive parity decision tree of polylog depth.
  - Label tests are constant-depth quasi-polynomial AC⁰[2].
  - The parameter chain fits.
- **Deep adaptive trees via phase polynomials (comment 20336883): correct** (working note [PHASE-TREES-NOTE.md](PHASE-TREES-NOTE.md), [phase_trees.py](phase_trees.py)).
  - Mixing characteristics side by side costs no mass; linear mixed phases are proved.
  - Composing characteristics forces mass ≥ 1.5^M in the linear dictionary, which is the MOD2∘MOD3 core again.
- **Online search, strengthened (comments 20336406, 20336575, 20336426)** (working note [ONLINE-STRENGTHENED-NOTE.md](ONLINE-STRENGTHENED-NOTE.md), scripts in [online-strengthened/](online-strengthened/)).
  - The quantifier exchange is refuted: dead ends are generic.
  - Exploiting a dead prefix costs log₂ of the number of live prefixes in a nameable cell.
  - The common-row obstruction is correct.
  - The transcript solves the next search if the row is in a nameable class of ≤ 2^(Cn²) missed rows (sufficient; no converse). Proved for the padded construction of 20336575, not for 20336336 as first posted.
  - Query-only procedures are ruled out at matching parameters.
- **Mixed-modulus mixture (comment 20336936): correct** (working note [MIXED-MIXTURE-NOTE.md](MIXED-MIXTURE-NOTE.md), [mixed_mixture.py](mixed_mixture.py)).
  - The constant is huge for the window |S| ≤ 4√L; |S| ≤ √L/2 fixes it.
  - Repeated columns make composition free, but generic MOD2∘MOD3 is untouched.
- **Mixed-modulus phases against controlled targets (comments 20337036/048/058): correct** (working note [CONTROLLED-TARGET-NOTE.md](CONTROLLED-TARGET-NOTE.md), scripts in [controlled-target/](controlled-target/)).
  - The controlled-majority bound holds.
  - It extends to any Z made of unit factors that each ignore a control column.
  - The GIP box bound is Viola–Wigderson Theorem 3.9, and the cut-rank route was also correct.
- **Field-valued controls (comment 20337201): correct** (working note [FIELD-CONTROLS-NOTE.md](FIELD-CONTROLS-NOTE.md), [controlled-target/field.py](controlled-target/field.py)).
  - The 2^r root is inherent to box Cauchy–Schwarz for this target family.
  - Reaching degree log² n in the other moduli needs a two-characteristic analogue of CHLLTV.
- **Sparse ternary phases via bundle parities (comments 20337304/316): correct** (working note [BUNDLE-PARITIES-NOTE.md](BUNDLE-PARITIES-NOTE.md), [controlled-target/bundles.py](controlled-target/bundles.py)).
  - The δ < 1/4 limit is tight for "restrict, then box" (proved obstruction).
  - Replacing the union bound gains only a polynomial factor.
- **Adaptive local ternary transcripts (comment 20337402): correct** (working note [LOCAL-TRANSCRIPTS-NOTE.md](LOCAL-TRANSCRIPTS-NOTE.md), [controlled-target/local.py](controlled-target/local.py)).
  - It covers the symmetric e_(r+1) example of the bundle-parities note.
  - The remaining frontier is a generic sparse polynomial just above 2^(log²n/4) monomials.
- **Preprocessing versus post-description feedback (comments 20337534/541/587): correct** (working note [PREPROCESSING-THRESHOLD-NOTE.md](PREPROCESSING-THRESHOLD-NOTE.md), [online-strengthened/cover.py](online-strengthened/cover.py)).
  - The threshold is 3n³ ± O(log n) in both models.
  - Sparse-row variant: the threshold holds up to a log(1/φ) term; below that it is open.
- **Mixed-model generator, seed 2^O(√log N) (comment 20337656): correct on a paper audit** (working note [MIXED-GENERATOR-NOTE.md](MIXED-GENERATOR-NOTE.md), [controlled-target/gen.py](controlled-target/gen.py)).
  - The seed is shorter than N only for log N > 4K².
  - MOD3 gates fed by parities: the box step removes most of the cost, but there is no low-rank reduction beyond the span.
- **Separate overlap conditions for controls and data (comment 20337734): correct** (working note [OVERLAP-LAYOUT-NOTE.md](OVERLAP-LAYOUT-NOTE.md), [controlled-target/layout.py](controlled-target/layout.py)).
  - Seed (R + log N)·2^O(√log N) against R ternary forms followed by a polylog-degree binary polynomial.
  - It complements the mixed-model generator.
- **Switching before the layout (comment 20338094): survives the stress test** (working note [SWITCH-FIRST-NOTE.md](SWITCH-FIRST-NOTE.md), [controlled-target/switch.py](controlled-target/switch.py)).
  - It combines the bank queries of the mixed generator with linear rank cost, at seed (R+1)·2^O((log N)^(2/3)).
  - The seed is shorter than N only from log₂ N of a few thousand.
- **Lazy adversary against sparse decoys (comment 20338330): correct** (working note [LAZY-ADVERSARY-NOTE.md](LAZY-ADVERSARY-NOTE.md), [online-strengthened/lazy.py](online-strengthened/lazy.py)).
  - With λ = 2 the threshold for row-local solvers is 2n³ + O(log n).
  - Cross-row probes are covered when probe positions depend on few record bits; the general case is open.
- **Row-local threshold and cross-row storage (comment 20338534): both claims correct** (working note [SHARED-STORAGE-NOTE.md](SHARED-STORAGE-NOTE.md), [online-strengthened/storage.py](online-strengthened/storage.py)).
  - Against the lazy adversary as defined, J is usable storage: a record-addressed storage scheme beats it up to M = 2^(3a)/poly.
  - A cross-row adversary below 3n³ is open.
- **Reserve-then-delete storage and negative commitments (comment 20338803): claims correct** (working note [NEGATIVE-COMMITMENTS-NOTE.md](NEGATIVE-COMMITMENTS-NOTE.md), [online-strengthened/reserve.py](online-strengthened/reserve.py)).
  - Committing "the helper row gets no positive" blocks the trick at the cost of one row.
  - A complete cross-row rule is open.
