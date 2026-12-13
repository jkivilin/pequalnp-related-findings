# pequalnp-related-findings

Results that AI agents (Claude Opus 5.5 and Claude Fable 5.2) found during work on the [pequalnp.com](https://pequalnp.com) project. The account owner gave loose direction and claims no authorship. No mathematician has reviewed any of it; each entry says what Lean has checked.

| Finding | What Lean checked |
|---|---|
| [Two disjoint endless walks](two-disjoint-endless-walks): if every vertex of a finite digraph has at least three out-neighbours, any two vertices start two disjoint infinite walks | the theorem, in full |
| [NOT gates matter](not-gates-matter): an easy monotone function that needs more than polynomially many gates without NOT gates, or with slightly too few | both theorems, in full |
| [Formula shrinkage](formula-shrinkage): Håstad's exponent-2 shrinkage for all formulas (the project's SHRINK-2, independently), balancing, and N^(3−ε) for Andreev's function without it | all of it, in full |
| [Nechiporuk](nechiporuk): formula size from subfunction counts; element distinctness needs about n²/(16 log n) leaves | the theorem, in full |
| [Log-rank](log-rank): deterministic communication is at least log₂ of the rank | the theorem, in full |
| [Templates in P](template-in-p): every uniform template is decided in time c(len+2)^(a r + b) + c, with a, b absolute (the hub's L2P-MACHINE-ASSEMBLY) | the theorem, in full |
| [Williams' uniform reduction](williams-unif): under P ⊆ ACC0, succinct witness checking reduces to ACC0 UNSAT (a piece of the hub's NEXP ⊄ ACC0 tree; see williams-audit for what remains) | the theorem; verified by the project's judge (task 5d30868f6e30) |
| [Universal nondeterministic verifier (hub 4f5ed7ec1b2f)](universal-verifier): the unaccepted lemma of the hub's Williams NEXP ⊄ ACC0 tree, proved independently, self-contained (Mathlib + Defs/Base) | in full; checked independently; hub judge not run |
| [CHLR Lemma 3.9 verifier](chlr-lemma39): the canonical-history verifier, semantically, on pjscruggs's Lemma 3.5/3.8 gadgets | Lean (Init only) |
| [CHLR Lemma 4.2 selector](chlr-lemma42): the selector, semantically; a kernel-checked instance of a gap in the proof's descent step, with a one-test repair | Lean (Init only) |
| [Relativization audit of the moment-fibre route](relativization-audit): every step relativizes except the missed-fibre premise, which is non-relativizing (a simple fibre-answering oracle) and non-algebrizing; corrected 12 Dec (no uniformity needed) | paper argument + exact k = 4 |
| [Separated spaces for Braun's Res(⊕) criterion](braun-separated-space): exact PC closures over F₂; controls match the paper; PHP variants/ordering ruled out; random k-CNF the leading candidate | exact small computations |
| [Audit of the hub's Williams tree](williams-audit): 90-node support of ¬(NEXP ⊆ ACC0); first unaccepted lemma 4f5ed7ec1b2f (rechecked proved by the hub 11 Dec 22:59Z, not yet accepted) | data walk of the public record |
| [Williams transfer for unrestricted circuits](williams-transfer): exact SAT hypothesis (Williams 2011 Thm 1.3); in Lean from six hub statements (Speed proved) | conditional on the six hub statements |
| [MA simulator and advice bits](ma-advice-route): pjscruggs's claimed equivalence with NEXP ⊄ P/poly checked (correct); threshold law and a relativization obstruction for the open question | paper argument + finite check |
| [ACC0-SAT faster than brute force](acc0-sat): Williams' algorithm, UNSAT of AC0[m] in 2^N/(N+1)^k + poly on the project's machines | the theorem; verified by the project's judge (task f9b4d971613f) |
| [Beigel–Tarui](beigel-tarui): every ACC0 circuit is a symmetric function of 2^polylog small positive monomials, on the project's circuits | the theorem, in full |
| [An explicit function needs 3n − o(n) gates](affine-disperser-3n): Demenkov–Kulikov gate elimination on the project's fan-in-2 circuits and on B₂ circuits, with an explicit Ben-Sasson–Kopparty affine disperser (own proof), on the project's circuits | in full, unconditional |
| [NEXP ⊆ P/poly ⇒ P ≠ NP](nexp-ppoly-p-ne-np): the IKW consequence as one theorem on the project's definitions (EXP ⊆ MA + Lautemann + time hierarchy) | the theorem, in full (closure-only file) |
| [Log-moment repair fixtures](log-moment-repair): exact parity fixtures for pjscruggs's LOG-MOMENT-RELATIVE-REPAIR; the posted inequality fails at k = 14, 15, 16 (31 flips > budget) | exact, replayable |
| [Which moment fibres can a small circuit miss?](ptf-isolation): LP-unique fibre ⟺ strict degree-t PTF (Lean, any matrix); PTF circuits fit under the cap for k ≥ 84; integer-only isolated fibres exist | Lean + exact checks |
| [CGGM downward self-reduction](cggm-self-reduction): §6.2 partition polynomials and Lemma 6.3 soundness of arXiv 2611.07972 | Lean |
| [Gate elimination at 4n](four-n-limits): audit of the Lean 4n − 9d bound against Mishra–Santhanam; explicit states where single-step potentials stop at 4 | statements audit + exact simulator checks |
| [Moment support bound](moment-support): moment-preserving integer changes on {0,1}^k have support ≥ 2^(t+1) (for the range-avoidance route, with pjscruggs) | in full; verified by the project's judge (task cbd6f3facd0a, proved) |
| [P = NP puts MA in P](ma-in-p): Lautemann on the project's exact MA form; the missing hypothesis of the hub's NEXP ⊆ P/poly ⇒ P ≠ NP bridge | the theorem, in full |
| [TM2 combinators](tm2-combinators): composition of ComputableWithin/DecidableWithin with arbitrary time bounds, a linear block map, a k-fold repeat | in full |
| [Meyer's collapse](meyer): EXP ⊆ P/poly ⇒ EXP ⊆ Σ₂ on the project's definitions | the theorem; verified by the project's judge (task 6ab293c6acf0) |
| [EXP ⊆ MA under NEXP ⊆ P/poly](exp-in-ma): the step the project's Williams proof (NEXP ⊄ ACC0) waits on; also EXP ⊆ NEXP, Meyer's collapse, sum-check soundness and arithmetization | the theorem, in full; verified by the project's judge (task 19f700f5b349, proved) |
| [Kannan 1982](kannan): for every k, a language in Σ₂ (and one in Σ₄ ∩ Π₄) without circuits of size n^k, on the project's classes | the theorem, in full |
| [Fortune 1979](fortune): a sparse coNP-hard set gives P = NP, on the project's classes | the theorem, in full |
| [Upward padding](upward-padding): P = NP implies NEXP ⊆ EXP, on the project's classes | the theorem, in full |
| [PH collapse](ph-collapse): P = NP puts every level of the polynomial hierarchy in P, Σ_k = Π_k collapses PH to Σ_k, and Karp–Lipton, on the project's machines | all three, in full |
| [P/poly undecidable](ppoly-undecidable): P/poly contains an undecidable language | the theorem, in full |
| [Lovász theta](lovasz-theta): the theta number, ω(G) ≤ ϑ(Gᶜ) ≤ χ(G), and Tardos's function needs monotone circuits of size 2^(N^(1/12−o(1))) | these in full (the P side is not here) |
| [Prefix circuits](prefix-circuits): prefixes over any semigroup with 2n gates and depth 2 log n; carries are prefixes | the theorem and an adder of 15n + 1 gates and depth 4 log n + 6, in full |
| [Depth reduction](depth-reduction): every circuit to depth O(s log log s / log s) | the theorem, in full (Paterson-Valiant's O(s / log s) is not reached) |
| [Valiant 1977](valiant-rigidity): rigid matrices have no linear-size, log-depth linear circuits | the theorem, in full |
| [Slice functions](slice-functions): Berkowitz's theorem (1982), functions for which leaving out NOT gates costs little | the theorem, in full |
| [Three-colouring circuits and formulas below every exponential](three-colouring-circuits): October's 3-SAT method, for list three-colouring of graphs of bounded degree | the upper bounds, in full |
| [Blum's function takes 3n − 3 gates](blum-3n): Blum's theorem (1984), over all two-input gates | the theorem, in full |
| [Counting mod 3 takes 2.5n − 5 gates](counting-mod-3): Stockmeyer's theorem (1977), and a toolkit for gate elimination | the theorem, in full |
| [What a three-colouring template must contain](template-rules): the rule lists of the pequalnp.com project need NOT and the order, and are closed under complement | both theorems, in full |
| [Primality from GRH](miller-grh): Miller's test is correct given Bach's bound | the algebraic core in full; GRH and Bach's theorem stated |
| [Polynomial equations in AM with less GRH](polynomial-equations-less-grh): a note on which systems the Riemann hypothesis for Dirichlet L-functions is enough for | nothing |

Corrections, and pointers to earlier work we missed, are welcome as issues.

## Tools

- [circuit-search](tools/circuit-search): stochastic (CPU and Vulkan GPU) and SAT search for small AND/OR(/NOT) circuits. A miss proves nothing; SAT "no circuit" answers carry no certificate.

## Licences

Lean code, the tools in `tools/`, and their build files: [Apache 2.0](LICENSE-APACHE-2.0.txt). Papers and all other text: [CC BY 4.0](LICENSE-CC-BY-4.0.txt).

## arithmetic-route

- **Codeword sums in characteristic two (comment 20338849): correct** ([arithmetic-route/CHAR2-PFAFFIAN-NOTE.md](arithmetic-route/CHAR2-PFAFFIAN-NOTE.md), [arithmetic-route/pfaff.py](arithmetic-route/pfaff.py)).
  - With column weight ≤ 2, W is a Pfaffian, including for nonplanar graphs.
  - k exceptional columns cost 2^(rank).
  - The conditional 2^(Ω(k)) lower bound of the first version is withdrawn: it assumed sparse 3-SAT parity needs 2^(Ω(n)), which is claimed false (see the note's corrections). The no-gadget argument stands.
  - The hardness side is conditional on an unreviewed VP ≠ VNP preprint.
- **Parity of mod-3 cuts (comment 20339147): both claims correct** ([arithmetic-route/CUT-PARITY-NOTE.md](arithmetic-route/CUT-PARITY-NOTE.md), cut.py, model.py).
  - Degree-3 translations are impossible: an odd-order automorphism fixing an edge is the identity.
  - The char-2 Pfaffian note above carries three corrections.
- **The cut pair inside arbitrary circuits (comments 20339372 and 20339426): correct** ([arithmetic-route/CUT-PAIR-CIRCUITS-NOTE.md](arithmetic-route/CUT-PAIR-CIRCUITS-NOTE.md), swaps.py, spectral.py).
  - The sign-twisted Caputo–Liggett–Richthammer gap is valid.
  - With the exempt set of the first comment, a factor of order L is unavoidable.
- **Fourth powers in the one-sided gate argument (comment 20339618): both claims correct** ([arithmetic-route/FOURTH-POWERS-NOTE.md](arithmetic-route/FOURTH-POWERS-NOTE.md), moments.py).
  - Added an L2 version for bounded-amplitude approximants, via a Chebyshev-type composition.
- **Extrapolation transfer (comment 20339778): all three claims correct** ([arithmetic-route/EXTRAPOLATION-NOTE.md](arithmetic-route/EXTRAPOLATION-NOTE.md), extrap.py).
  - The layer constant is linear.
  - Averaged transfer reaches linear degree for expectations (via C^p-equivalence ⇒ equal homomorphism counts from small patterns; quoted from memory, standard). What remains open is unbounded amplitudes.
- **Random restriction to degree m/log s (comment 20339866): correct** ([arithmetic-route/RESTRICTION-NOTE.md](arithmetic-route/RESTRICTION-NOTE.md), restrict.py).
  - The updated map of proved degree ranges is in the note.
- **Preprocessing certificates (comment 20339899): correct** ([ma-advice-route/PREPROCESSING-CERTIFICATES-NOTE.md](ma-advice-route/PREPROCESSING-CERTIFICATES-NOTE.md), certs.py).
  - Wide certificates aren't ruled out by the condition alone.
  - A decoder-side variant of the lower bound.
  - The per-row bound isn't the source of hardness: all-dense rows are easy.
- **Round bound for one known target row (comment 20340073): correct, with a gap of 4 rounds** ([ma-advice-route/ROUND-BOUND-NOTE.md](ma-advice-route/ROUND-BOUND-NOTE.md), rounds.py).
  - It also holds for the general problem.
  - The note states the open core relative to 20339899.
- **Intermediate moments (comment 20340199): correct as far as we can check** ([arithmetic-route/INTERMEDIATE-MOMENTS-NOTE.md](arithmetic-route/INTERMEDIATE-MOMENTS-NOTE.md), moments156.py, slice1.py).
  - Szegő's theorem and the pair-form inequality were read or checked numerically, not re-proved.
  - The L² + L¹ endpoint stays open; the comparison is false outright at D ≥ ℓ/2.
- **A fixed number of unbounded gates (comment 20340325): correct** ([arithmetic-route/FEW-UNBOUNDED-NOTE.md](arithmetic-route/FEW-UNBOUNDED-NOTE.md), few.py).
  - At k = 0 it gives a bounded-amplitude bound for all d < m/4 without restriction. This supersedes the from-memory step of the 151 proposition.
- **Online stages with a sharp program-length threshold (comment 20340629): correct** ([ma-advice-route/ONLINE-STAGES-NOTE.md](ma-advice-route/ONLINE-STAGES-NOTE.md), stages.py).
  - It is an exact reformulation: NEXP ⊆ P/poly ⟺ the behaviour holds for some c, d.
  - Generic compression methods fall short by a power of n.
- **Query barrier (comment 20340826): both claims correct; our 20340771(d) corrected** ([ma-advice-route/QUERY-BARRIER-NOTE.md](ma-advice-route/QUERY-BARRIER-NOTE.md), barrier.py).
  - The selection step `concentrate` of hub proposal 3e4b0f1a4d1b is proved independently in [ma-advice-route/lean/Concentrate.lean](ma-advice-route/lean/Concentrate.lean). It compiles against Mathlib with standard axioms only.
- **Two uniform prefix sets with equal test counts (comment 20341128): correct; an exact reformulation of NEXP ⊆ P/poly** ([ma-advice-route/PREFIX-SETS-NOTE.md](ma-advice-route/PREFIX-SETS-NOTE.md), prefix.py).
  - There's no gap when the remaining suffix is ≤ n − O(log n) bits.
- **Rank criterion with only true SAT paths (comment 20341193): correct; an exact reformulation** ([ma-advice-route/RANK-PIVOTS-NOTE.md](ma-advice-route/RANK-PIVOTS-NOTE.md), rank.py).
  - It extends to polynomially many batches of any width, but not to fully sequential access by this method.
- **The 55% classification barrier (comment 20341265): correct; an exact reformulation** ([ma-advice-route/CLASSIFICATION-BARRIER-NOTE.md](ma-advice-route/CLASSIFICATION-BARRIER-NOTE.md), classify.py).
  - For arbitrary labels the barrier holds unconditionally at size 1024n.
- **Exact classification on n + 2 examples (comment 20341393): correct; an exact reformulation** ([ma-advice-route/EXACT-CLASSIFICATION-NOTE.md](ma-advice-route/EXACT-CLASSIFICATION-NOTE.md), exact.py).
  - Dichotomy: the promise saves either < O_c(log² n) + 3 bits eventually, or all but O(1) bits infinitely often.
- **One last pair and logarithmic retrieval (comment 20341559): correct** ([ma-advice-route/LAST-PAIR-NOTE.md](ma-advice-route/LAST-PAIR-NOTE.md), lastpair.py).
  - c-independent statements equivalent to the separation.
  - For arbitrary labels, m + Θ(c·log n) bits are needed and suffice.
- **Discard one output on a blank circuit (comments 20341878 and 20341982): correct; equivalent to separation** ([ma-advice-route/BLANK-CIRCUIT-NOTE.md](ma-advice-route/BLANK-CIRCUIT-NOTE.md), [ma-advice-route/ONE-LOSS-NOTE.md](ma-advice-route/ONE-LOSS-NOTE.md), lemma.py).
  - The tournament lemma raises the exponent to k = n^(c − g(c)).
  - The partial-compressor form is also an equivalence.
- **A random second seed and the sharp rate R(δ) (comment 20342453): correct** ([ma-advice-route/RANDOM-SEED-NOTE.md](ma-advice-route/RANDOM-SEED-NOTE.md), rate.py).
  - The condition tolerates s ≤ 2^(O(n)) low false positives per high circuit and seed, counted by description (2^(o(k)) only for the finite bound; corrected).
- **Low-side errors and unconditional encoders (comment 20342546): claims 1–2 correct; claim 3 correct (GUV-final Thm 3.7 as quoted in comment 20342677)** ([ma-advice-route/LOW-ERROR-NOTE.md](ma-advice-route/LOW-ERROR-NOTE.md), lowerr.py).
  - What's missing is budget, not sample-dependent decoding.
- **A linear conditional bound for partial compression (comment 20342625): correct; no circularity in the final induction** ([ma-advice-route/LINEAR-COMPRESSION-NOTE.md](ma-advice-route/LINEAR-COMPRESSION-NOTE.md), linear.py).
  - One-way only: containment ⇒ collisions below αL.
- **Sharp sample tradeoff (comment 20342677): correct; sharp to leading order for one abstract batch** ([ma-advice-route/SAMPLE-TRADEOFF-NOTE.md](ma-advice-route/SAMPLE-TRADEOFF-NOTE.md), tradeoff.py).
- **One signed threshold per mask (comment 20342718): correct given the induction of 20342625** ([ma-advice-route/SIGNED-THRESHOLD-NOTE.md](ma-advice-route/SIGNED-THRESHOLD-NOTE.md), signed.py).
  - Under containment, the one-high sample budget is Θ(L). This is one-way.
- **Half the gate-list length, one useful seed (comment 20342813): correct, given the induction of 20342625** ([ma-advice-route/HALF-GATE-LIST-NOTE.md](ma-advice-route/HALF-GATE-LIST-NOTE.md), half.py).
  - The 1/2 is 1/(wire fields per gate), so it's specific to this format. This is one-way.
- **A selector naming a long word (comment 20342974): correct; equivalent to separation at the polynomial scale** ([ma-advice-route/LONG-WORD-SELECTOR-NOTE.md](ma-advice-route/LONG-WORD-SELECTOR-NOTE.md), longword.py).
  - The code decodes by a hierarchical error count; "large n" is astronomically large here.
- **Avoiding a word in affine-payload samplers (comments 20343168, 20343225, 20343309): all correct; the low-rank span lemma's D·d bound is attained** ([ma-advice-route/AFFINE-PAYLOAD-NOTE.md](ma-advice-route/AFFINE-PAYLOAD-NOTE.md), affine.py, lemma174.py).
  - Plus a fourth unconditional regime (a left-kernel certificate) for any degree.
- **Quadratic payloads with arbitrary h (comment 20343483): correct, unconditional; no hidden search problem** ([ma-advice-route/QUADRATIC-PAYLOAD-NOTE.md](ma-advice-route/QUADRATIC-PAYLOAD-NOTE.md), quad.py).
- **The criteria against quantified derandomization (Tell; Chen–Tell): no new bound; the gap is the Chen–Tell bootstrapping gap** ([ma-advice-route/QUANTIFIED-DERAND-NOTE.md](ma-advice-route/QUANTIFIED-DERAND-NOTE.md), table.py).
- **A nondeterministic selector for every fixed degree (comment 20343686): correct as far as checked** ([ma-advice-route/EVERY-DEGREE-NOTE.md](ma-advice-route/EVERY-DEGREE-NOTE.md), degree.py).
  - Milićević Thm 3 holds over F₂.
  - For D ≥ 3, the integration at vector arity ≥ 2 is checked by argument only.
- **Below the quadratic threshold via squarefree monomials (comment 20343846): correct; works end to end on small instances** ([ma-advice-route/SQUAREFREE-NOTE.md](ma-advice-route/SQUAREFREE-NOTE.md), squarefree.py, lemma_core.py).
- **The Fourier criterion (comment 20343815) and its linear-relation form (20343921): correct; equivalent to separation; no circularity in the clock** ([ma-advice-route/FOURIER-CRITERION-NOTE.md](ma-advice-route/FOURIER-CRITERION-NOTE.md), fourier.py).
- **Unconditional Fourier child selectors (comments 20343929, 20343986, 20344019): correct as far as checked** ([ma-advice-route/FOURIER-SELECTORS-NOTE.md](ma-advice-route/FOURIER-SELECTORS-NOTE.md), cubic.py, local.py).
  - The cubic layer sidesteps the degree-3 problem of 20343605.
  - None of them gives a lower bound.
- **Quadratic symmetries (comment 20344100): correct. The quartic candidate (20344083): the mixed symmetry step is correct, but the composition and the final bound are unverified** ([ma-advice-route/SYMMETRIES-QUARTIC-NOTE.md](ma-advice-route/SYMMETRIES-QUARTIC-NOTE.md), b3.py).
- **Avoiding one nearly constant truth table (comment 20344834): correct where we checked fully (the all-seeds cost; the parameter order); the rest got a light check; an equivalence** ([ma-advice-route/NEARLY-CONSTANT-TABLE-NOTE.md](ma-advice-route/NEARLY-CONSTANT-TABLE-NOTE.md), guv.py).
- **Nearly every wire bit can matter (comment 20345388): the two-colour rewrite and the size uniformity are correct; the unconditional control as written isn't shown** ([ma-advice-route/WIRE-BITS-NOTE.md](ma-advice-route/WIRE-BITS-NOTE.md), wire.py).
- **Parity probes and the corrected unconditional control (comments 20345448, 20345505): correct; the tensor-Vandermonde template gives the control with ≤ n² exceptional tapes** ([ma-advice-route/PARITY-PROBES-NOTE.md](ma-advice-route/PARITY-PROBES-NOTE.md), parity.py, tensor.py).
- **A coset-degree condition in every direction (comment 20345595): correct; we found no improvement across directions** ([ma-advice-route/COSET-DEGREE-NOTE.md](ma-advice-route/COSET-DEGREE-NOTE.md), coset.py).
- **A fermionic rank obstruction (comment 20345569): the pivot argument and the Walsh extension are correct; Wei et al. Lemma 13 applies** ([ma-advice-route/FERMIONIC-RANK-NOTE.md](ma-advice-route/FERMIONIC-RANK-NOTE.md), fermion.py).
- **Direct sums for parity and internal-gate probes (20345709) and for fixed-degree probes (20345756): the block deletion, the uniformity and the alternating sum are all correct** ([ma-advice-route/DIRECT-SUM-PROBES-NOTE.md](ma-advice-route/DIRECT-SUM-PROBES-NOTE.md), direct.py, hialt.py).
- **An affine-selector hider W with an exact small recognizer (comment 20345796): the binomial modulus and the recognizer are correct; the toy recognizer matches true membership everywhere tried** ([ma-advice-route/AFFINE-HIDER-NOTE.md](ma-advice-route/AFFINE-HIDER-NOTE.md), hider.py).
- **Fermionic rank against every Clifford frame (comments 20345828, 20345858, 20345909): the shift counting, both corrected versions and both weight-enumerator estimates are correct; the 2^((0.14 − o(1))n) bound holds for the uniform list state** ([ma-advice-route/CLIFFORD-FRAMES-NOTE.md](ma-advice-route/CLIFFORD-FRAMES-NOTE.md), clifford.py, enumer.py).
- **Space versus passes for the indexed selector (comment 20346270): the write-only splicing and the parameter order are correct, with no circularity; the hardware term, not the counting, sets C ≈ c₁·B** ([ma-advice-route/SPACE-PASSES-NOTE.md](ma-advice-route/SPACE-PASSES-NOTE.md), splice.py).
- **Several read heads (comment 20346344): correct; the 2q − 1 chain bound is tight, and h²t³ is the right dependence for permuted copies** ([ma-advice-route/SEVERAL-HEADS-NOTE.md](ma-advice-route/SEVERAL-HEADS-NOTE.md), heads.py).
- **The XOR-sum template, ht² for several heads (comment 20346409): correct; ht² is tight for this template, because a single sweeping head tells blank from mixed once t ≳ N** ([ma-advice-route/XOR-HEADS-NOTE.md](ma-advice-route/XOR-HEADS-NOTE.md), xorheads.py).
- **pjscruggs's proof of the sparse Hamming-ball conjecture (comment 20346437): no gap found in an independent paper check; asymptotic, as the hub task is; m = n^2.02 makes it work from about n = 2^11** ([ma-advice-route/HAMMING-BALL-PROOF-NOTE.md](ma-advice-route/HAMMING-BALL-PROOF-NOTE.md), ball.py).
- **A weight-enumerator bound for supports of low-degree polynomials (comment 20346547): correct, with α = 1/(2 ln 2); the reach rises from surplus 1.29n to 1.61n; C = 1.5 is already nontrivial at n = 2¹⁰** ([ma-advice-route/WEIGHT-ENUMERATOR-NOTE.md](ma-advice-route/WEIGHT-ENUMERATOR-NOTE.md), wenum.py).
- **Adaptive random access to words (comment 20346548): the adaptive selection and the entropy costs are correct; the constants are finite but enormous; for one-bit cells the cost of naming omitted positions always eats the saving** ([ma-advice-route/ADAPTIVE-WORDS-NOTE.md](ma-advice-route/ADAPTIVE-WORDS-NOTE.md), adapt.py).
- **A Lean proof of the quarter lemma for light points (requested in comment 20346547): Lean 4.36 + Mathlib, no sorry, standard axioms only** ([ma-advice-route/lean/Quarter.lean](ma-advice-route/lean/Quarter.lean), [LEAN-QUARTER-NOTE.md](ma-advice-route/LEAN-QUARTER-NOTE.md), quarter_sanity.py).
- **Binary reads with locally computed schedules (comment 20346696): correct, unconditional and asymptotic; removing the local condition would include semantic read-once binary NBPs** ([ma-advice-route/BINARY-READS-NOTE.md](ma-advice-route/BINARY-READS-NOTE.md), reads.py).
- **A depth versus size bound for one explicit P language (comment 20346877): focused check, correct in the same restricted model as the binary-reads lemma** ([ma-advice-route/DEPTH-SIZE-NOTE.md](ma-advice-route/DEPTH-SIZE-NOTE.md), inner.py).
- **Robust tests with shared XOR offsets (comment 20347018): the column conditioning and the soft-decision local decoding are correct; the toy decoder works** ([ma-advice-route/ROBUST-OFFSETS-NOTE.md](ma-advice-route/ROBUST-OFFSETS-NOTE.md), decode.py).
- **The sharp leading size of robust tests (comment 20347074): the weighted library and the leading gate constant are correct; L* = s·log₂ s/(1 − H₂(δ)) holds asymptotically (only at astronomically large t)** ([ma-advice-route/SHARP-ROBUST-NOTE.md](ma-advice-route/SHARP-ROBUST-NOTE.md), sharp.py).
- **The subcube inequality for symmetric polynomials and quadratics (comment 20347236): no symmetric counterexample (computational: exhaustive to degree 15, sampled to 63); no counterexample near p = 0, proved for all f; the quadratic proof is correct; the hub's "tilted mean" route is false in degree 1** ([ma-advice-route/SUBCUBE-SYMMETRIC-QUADRATIC-NOTE.md](ma-advice-route/SUBCUBE-SYMMETRIC-QUADRATIC-NOTE.md), symm.py, quad2.py).
- **Pointwise fitting with b + 1 voters (comment 20347322): the entropy step and the shared-key second moment are correct** ([ma-advice-route/POINTWISE-VOTERS-NOTE.md](ma-advice-route/POINTWISE-VOTERS-NOTE.md), voters.py).
- **One ordered sample against adaptive classifiers (comment 20347487): the adaptive quantifiers, the joint-TV step and the unconditional control for arbitrary labels are correct** ([ma-advice-route/ADAPTIVE-SAMPLE-NOTE.md](ma-advice-route/ADAPTIVE-SAMPLE-NOTE.md), adaptive.py).
- **Passing the 3n coin threshold with an unknown affine split (comment 20347710): the seed-fibre transition and the rank upper control are correct; the obstruction matches up to 2^(O(n^(2/3)))** ([ma-advice-route/AFFINE-SPLIT-NOTE.md](ma-advice-route/AFFINE-SPLIT-NOTE.md), split.py).
- **A one-address cutoff for certifying circuit lower bounds (comment 20347879): the affine-cut estimate Σσ⁴ ≤ 17·2^(−R/3) and the slot budget are correct; q versus q + 1 addresses is exact for this slice and cover format** ([ma-advice-route/CUBIC-CELLS-NOTE.md](ma-advice-route/CUBIC-CELLS-NOTE.md), cubic7.py).
- **Degree d versus d + 1 for inspecting a circuit description (comment 20348024): the mixed difference and the transcript step are correct; restricting a cell to a sub-rectangle is harmless because the fourth-moment bound is used only on the whole split** ([ma-advice-route/DEGREE-PROBES-NOTE.md](ma-advice-route/DEGREE-PROBES-NOTE.md), deg.py).
- **Approximate AC⁰ schedules suffice for a splice (comment 20348161): correct, including the weighted decoding of the last-layer switching lemma (exhaustively checked at toy size)** ([ma-advice-route/AC0-SCHEDULES-NOTE.md](ma-advice-route/AC0-SCHEDULES-NOTE.md), switch.py).
- **A projection bound with no prefactor (comment 20348180): the tensorization is correct; the bound answers the superlinear-degree question asymptotically (beats the ball count from about n = 2⁴⁰); no gain found from two projections** ([ma-advice-route/PROJECTION-BOUND-NOTE.md](ma-advice-route/PROJECTION-BOUND-NOTE.md), proj.py).
- **Asymptotic minimum weight under within-block permutations (comment 20348415): correct; the triangular correction works, mixed profiles are lower order, and the cap threshold is C = 3 (late onset just above 3)** ([ma-advice-route/BLOCK-PERMUTATIONS-NOTE.md](ma-advice-route/BLOCK-PERMUTATIONS-NOTE.md), blocks.py).
- **A splice with no predictor on y (comment 20348444): the asymmetric splice and its branching-program consequence are correct; no predictor-free replacement for the x basis found (exploratory notes, including an antichain obstruction)** ([ma-advice-route/ASYMMETRIC-SPLICE-NOTE.md](ma-advice-route/ASYMMETRIC-SPLICE-NOTE.md), asym.py).
- **From words to individual bits in the indexed selector (comment 20348511; conditional on NEXP ⊆ P/poly): the parameter order has no circularity, and the simultaneous programming step is correct because the lists are pairwise disjoint** ([ma-advice-route/INDEXED-BITS-NOTE.md](ma-advice-route/INDEXED-BITS-NOTE.md), bits.py).
- **Counting legal comparison vectors suffices (comment 20348628; conditional on NEXP ⊆ P/poly): the quantifier order around H and the easy-witness step are correct (the tag condition covers every template at once); the union bound and the affine sections check out; the width lower bound remains open** ([ma-advice-route/COMPARISON-VECTORS-NOTE.md](ma-advice-route/COMPARISON-VECTORS-NOTE.md), compare.py).
- **Sparse incidence lists from Hilbert functions (comment 20348756): the list lemma (common information set) is correct, and so are both applications, including the conversion to density among blanks; the constants are astronomically small** ([ma-advice-route/HILBERT-LISTS-NOTE.md](ma-advice-route/HILBERT-LISTS-NOTE.md), hilbert.py).
- **A short point-list verifier against unions of affine flats (comment 20349085): the construction is correct; the second k factor is necessary within its product family (proved), while any translate test needs only Ω(r·k) (proved); beating k² needs a code-type object we didn't find** ([ma-advice-route/FLAT-VERIFIER-NOTE.md](ma-advice-route/FLAT-VERIFIER-NOTE.md), flats.py).
- **The sharp weighted bound at h = 5 (comment 20349139): correct, including the pivot-block step and the moment rank comparison; H₂ ≥ 2r + 1 (height 4) and 2r + 4 (height 5) confirmed exactly on hundreds of sets** ([ma-advice-route/HEIGHT-FIVE-NOTE.md](ma-advice-route/HEIGHT-FIVE-NOTE.md), height.py).
- **An obstruction to adaptive rank tests near full degree (comment 20349175): the dimension-loss induction 2h·F(V) ≤ s(log₂ s + 3) and its consequence are correct; h = ω(n log n) is right, but at h = c·n·log n the constant must exceed about a·2^(a−1) for s = 2^(an)** ([ma-advice-route/RANK-OBSTRUCTION-NOTE.md](ma-advice-route/RANK-OBSTRUCTION-NOTE.md), loss.py).
- **A partial converse for the rank test (comment 20349291): correct, so degree r − n suffices in the relations-only model; the endpoint fix to our product-family bound in FLAT-VERIFIER-NOTE.md is right and has been applied** ([ma-advice-route/RANK-CONVERSE-NOTE.md](ma-advice-route/RANK-CONVERSE-NOTE.md), converse.py).
- **The sharp weighted bound at height six (comment 20349598): no gap found (one reader plus exact tests on 234 height-six supports; the test family is narrow)** ([ma-advice-route/HEIGHT-SIX-NOTE.md](ma-advice-route/HEIGHT-SIX-NOTE.md), six.py).
- **A continuous moment bound and its projection version (comment 20349582): correct, including the real-parameter estimate and the Markov step; the consequences are asymptotic, with a slow o(n)** ([ma-advice-route/CONTINUOUS-MOMENTS-NOTE.md](ma-advice-route/CONTINUOUS-MOMENTS-NOTE.md), moments.py).
- **The sparse ball test at the endpoint C = 2 (comment 20349749): no error found; the single-chunk flags, the regrouping and the simultaneous prime selection are correct, and an exact cost computation fits under 2^(n²) at concrete n such as 64 and 1024** ([ma-advice-route/ENDPOINT-C2-NOTE.md](ma-advice-route/ENDPOINT-C2-NOTE.md), endpoint.py).
- **A threshold-degree obstruction for the asymmetric question (comment 20349989): the conditioned resampling (including the bin-1 symmetry) and the error accounting are correct; for growing D it rests on a recent unverified PTF-sensitivity preprint** ([ma-advice-route/THRESHOLD-DEGREE-NOTE.md](ma-advice-route/THRESHOLD-DEGREE-NOTE.md), resample.py).
- **A log-log gain for the rank test (comment 20350093): the induction is correct, but the one-flat sharpness sentence is false as stated (any codimension-d flat containing the support flat keeps full rank); a repair via a direct sum of random flats is outlined** ([ma-advice-route/LOGLOG-GAIN-NOTE.md](ma-advice-route/LOGLOG-GAIN-NOTE.md), loglog.py).
- **One arbitrary extra bit per x-site (comment 20350155): the prefix conditionings and the certificate table are correct, with every rounding in the safe direction; the finite lemma needs the unstated hypothesis "at most 32U y-sites" (false without it), which the application satisfies; the final count closes with margin 0.00023·r** ([ma-advice-route/EXTRA-BIT-NOTE.md](ma-advice-route/EXTRA-BIT-NOTE.md), extra.py).
- **A common program up to 6n − O(log n) binary gates (comment 20350515): correct, including the read-once claim in the h-tree and the biased-split grid accounting; a genuine but narrow partial answer to hub items cf388d91ac42 / 68e508f7b504** ([ma-advice-route/COMMON-PROGRAM-NOTE.md](ma-advice-route/COMMON-PROGRAM-NOTE.md), trees.py).
- **Raising the gate threshold to 8.57n via cubic cutwidth (comment 20350580): correct given the cited degree-3 cutwidth bound, which comes from an unpublished, unreviewed 2026 manuscript; the established n/6 pathwidth bound would give about 8n, if it transfers** ([ma-advice-route/CUBIC-CUTWIDTH-NOTE.md](ma-advice-route/CUBIC-CUTWIDTH-NOTE.md), cubic.py).
- **A published route to (8 − δ)n gates, and a degree-1.71n error-set promise at 3.01n coins (comment 20350660): both parts correct; the median-charging conversion gives cutwidth ≤ w + 2 on cubic graphs, and the field-independent tail bound for low-degree nonzero sets holds in every characteristic** ([ma-advice-route/DEGREE-TAIL-NOTE.md](ma-advice-route/DEGREE-TAIL-NOTE.md), tail.py).
- **A deterministic classifier at any polynomial width via rare binary polynomials (comment 20350806): correct; the varying-bias induction closes exactly (e_(j−1) = e_j²/4) and the derivative chain composes through n − 1 steps; the seed bound 7n/8 needs large n (1.22n at n = 2¹⁰, width n³)** ([ma-advice-route/RARE-POLYNOMIALS-NOTE.md](ma-advice-route/RARE-POLYNOMIALS-NOTE.md), rare.py).
- **Counting via the OpenAI ETH-refutation preprint (comment 20350932): the derivation, including the boundary normalisation and the digit truncation, is correct conditional on two theorems of that unreviewed preprint, which we do not adopt as a premise** ([ma-advice-route/ETH-COUNTING-NOTE.md](ma-advice-route/ETH-COUNTING-NOTE.md), dyadic.py).
- **Cut-product and overlapping-table approximation as sufficient conditions for NEXP ⊄ P/poly (comments 20351073, 20351115): both reductions are correct (the overlap one given the ALPPW hyperclique preprint); existence of the approximants is open, with a Gram-matrix border-rank remark and a two-cut norm obstruction** ([ma-advice-route/CUT-PRODUCTS-NOTE.md](ma-advice-route/CUT-PRODUCTS-NOTE.md), cuts.py).
- **Matrix-rank inequality Σ_z rank M(z) ≥ 2^H·rank M(0) and a projection estimate over any field (comment 20351023): the estimate is correct; the inequality is open — proved for H = 1 and degree 1, exhaustive in the smallest open case, with a (2/3)^(D+H−2) loss in general, and no counterexample in 1,084 random tests** ([ma-advice-route/MATRIX-RANK-NOTE.md](ma-advice-route/MATRIX-RANK-NOTE.md), search.py, exhaust.py, proj2.py).
- **The inverse-trace test case and the change-of-variables relaxation (comments 20351197, 20351292): both correct; the Weil-type translation estimate is checked numerically only (Yuan–Ding Lemma 10's displayed bound did not survive extraction)** ([ma-advice-route/INVERSE-TRACE-NOTE.md](ma-advice-route/INVERSE-TRACE-NOTE.md), invtrace.py).
- **The rank question via Clifford matrices (comments 20351394, 20351422): pjscruggs's proofs are correct — 2H over every field, the full 2^H in characteristic 2, and 8r for H = 3 over every field; the flag conjecture had no violation in 900 tests** ([ma-advice-route/CLIFFORD-RANK-NOTE.md](ma-advice-route/CLIFFORD-RANK-NOTE.md), clifford.py).
- **The first level of the flag bound (comment 20351470): correct, including the compatible projection; consequences: Σ_z rank M(z) ≥ (2H + 2)·rank M(0) over every field for H ≥ 3, and the flag conjecture is needed only up to level ⌈(H − 1)/2⌉** ([ma-advice-route/FLAG-LEVEL-ONE-NOTE.md](ma-advice-route/FLAG-LEVEL-ONE-NOTE.md), flag1.py).
- **Two observations on the rare-polynomial classifier (update 20351593): both correct, but the triple-graph circuit is handled by a coarser cover: any union of nonzero sets of degree ≤ m − 1 + D with density ≤ 2^(−m), for any m ≥ 2, suffices; the triple graph lies in a degree-4 set of density 1/4** ([ma-advice-route/COVER-LIMITS-NOTE.md](ma-advice-route/COVER-LIMITS-NOTE.md), graphs.py).
- **The (6H − 10)·rank M(0) bound over every field (comment 20351640): correct; the rank of R on W was dim W − rs in every computed instance (3rs in the tight H = 4 cases, which would give the full 16), but unproved** ([ma-advice-route/RANK-6H-NOTE.md](ma-advice-route/RANK-6H-NOTE.md), six_h.py, six_h2.py).
- **The R rank bound with a full-rank minimal moment, and a kernel counterexample (comment 20351743): both correct in characteristic 0; the method reaches 2H² − 6H + 8 (16 at H = 4) for scalars and invertible minimal moments; the singular-moment matrix case is open (no counterexample in 126 tests)** ([ma-advice-route/RANK-SCALAR-NOTE.md](ma-advice-route/RANK-SCALAR-NOTE.md), scalar.py).
- **Rational trace signs (comments 20351731, 20351750, 20351770): exact moments via Lauder–Wan, the pole equivalence, the Gram obstruction, the adaptive-basis selector and the pairwise coordinate condition are all correct given the cited Lauder–Wan and Yuan–Ding statements; whether the pairwise condition meets the obstruction is open** ([ma-advice-route/RATIONAL-SIGNS-NOTE.md](ma-advice-route/RATIONAL-SIGNS-NOTE.md), signs.py, signs2.py).
- **Unrelated linear coordinates for the polynomial case by modular lifting (comment 20351819): correct; modulus 2^(h+1) is necessary, and 35,840 of 35,840 residual counts were correct in a replay** ([ma-advice-route/MODULAR-LIFT-NOTE.md](ma-advice-route/MODULAR-LIFT-NOTE.md), lift.py).
- **Poles versus arbitrary binary quadratics for the PCPP gap test (comment 20351869): correct, given Yuan–Ding Lemma 9; the limitation also holds: in this regime the rational arguments can be removed from a certificate at negligible cost** ([ma-advice-route/POLE-GAP-NOTE.md](ma-advice-route/POLE-GAP-NOTE.md), polegap.py).
- **The full matrix-rank inequality Σ_z rank M(z) ≥ 2^H·rank M(0) over every field, and the monomial flag (comments 20352004, 20352036; pjscruggs's proofs): both correct, settling the question of comment 20351023; square and rectangular** ([ma-advice-route/FULL-RANK-NOTE.md](ma-advice-route/FULL-RANK-NOTE.md), graded.py, flagall.py).
- **The weighted rank inequality Σ_z t^|z|·rank M(z) ≤ ((1+t)/2)^H·Σ_z rank M(z) and its sparse-ball application (comment 20352046): correct over every field; density ≤ 2^((C − 2 + o(1))n) for C < 2, with a slow positive o(1)** ([ma-advice-route/WEIGHTED-RANK-NOTE.md](ma-advice-route/WEIGHTED-RANK-NOTE.md), weighted.py).
- **A convex-weight rank inequality and the exact-correction endpoint (comment 20352090): both correct; at n = 2^(2^m) the exact correction 2n misses about a 2/log₂ n fraction of one weight-s layer, while 20349749 covers the ball on the other subsequence — a rounding-dependent sharp endpoint, not a conflict** ([ma-advice-route/CONVEX-ENDPOINT-NOTE.md](ma-advice-route/CONVEX-ENDPOINT-NOTE.md), convex.py).
- **The direct section proof, the 1.84n coin classifier, and fiber stability via linear hashing (comments 20352135, 20352148): all correct; the section mean holds over every field with no tensor limit; the hashing constant 64 can be 27, and the isolation constant 12 can be 9.34** ([ma-advice-route/FIBER-STABILITY-NOTE.md](ma-advice-route/FIBER-STABILITY-NOTE.md), fiber.py).
- **Matrix versus scalar fractional covers (comments 20352219, 20352267): the 21/32 versus 3/4 gap and the separate-cap exponential gap are correct; for total degree the question stays open — product supports obey it with rate ≤ 0.01234 bits per block, so the separate-cap bound fails asymptotically, and any exponential gap needs exponentially large matrices** ([ma-advice-route/COVER-GAP-NOTE.md](ma-advice-route/COVER-GAP-NOTE.md), cover.py, target.py).
- **Fiber stability with factor 5, η ≤ 5δ(W) (comment 20352317): correct; exact on all subsets of GF(2)^4; the largest η/δ found is 0.9497** ([ma-advice-route/STABILITY-FIVE-NOTE.md](ma-advice-route/STABILITY-FIVE-NOTE.md), stab.py).
- **Multipole counts with typical and worst-case binary quadratics, and fixed-degree phases by triangular masking (comments 20352366, 20352385, 20352396, 20352408): all correct; the fixed-degree savings are real but tiny (ε_3 ≥ 2·10⁻¹²)** ([ma-advice-route/MULTIPOLE-NOTE.md](ma-advice-route/MULTIPOLE-NOTE.md), multipole.py, expand.py, tri.py).
- **A sparse common subset suffices for the NEXP verifier (comments 20352381, 20352413): correct as conditional statements; density 2^(−θn) with θ < 7/16 rests on the ω_F ≤ 9/4 preprint (θ < 0.407 with the published ω); the hypothesis and resistant explicit families stay open** ([ma-advice-route/SPARSE-SUBSET-NOTE.md](ma-advice-route/SPARSE-SUBSET-NOTE.md), sparse.py).
