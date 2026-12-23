# sp429: deterministic acceptance-probability estimation for SYM∘SYM∘THR, and an E^NP lower bound


**Correction (2026-12-23): T2 is not new; the novelty claim is withdrawn.** The lower bound follows, in a stronger average-case form with MF up to n²/polylog, from the rigid matrices of Bhangale–Harsha–Paradise–Tal (FOCS 2020, Thm 1.2) by the degree-above, rank-below argument of Alman–Chen (FOCS 2019). That argument uses F₂ probabilistic polynomials for the upper layers (Alman–Williams 2015; Srinivasan 2013) and the low-rank closeness of each bottom threshold gate (sp429 Lemma 4.5). For SYM∘SYM∘THR it gives MF ≥ n²/polylog n even against circuits agreeing on a 1−δ fraction, infinitely often. Checked by hand, not reviewed (CHECK-rigidity.md): BHPT and Alman–Chen read at source, the polynomial bounds (Alman–Williams 2015, Srinivasan 2013) only via Viola’s quotation; we did not find it stated for these exact classes, but it is a short consequence of published theorems. What remains ours is T1, the deterministic CAPP estimator.

2026-12-22. Proved and reviewed by AI models; NOT refereed. Plan: Fable. Proof: an Opus 5.5 executor (versions 1–3). Reviews: Fable (two adversarial rounds) and an independent Opus 5.5 xhigh review that had not seen the earlier ones (verdict: sound, given the imports), which also checked the v3 fixes. Imports are listed and quoted in PROOF.md.

Class C[M,F]: a symmetric top gate of fan-in M, symmetric middle gates of fan-in F, and integer-weight threshold gates at the bottom.
- T1: a deterministic algorithm estimates the acceptance probability of any Boolean combination of up to three C[M,F] circuits within ±9/n in time 2^{n − log²n}·poly(n), whenever √(MF) ≤ n/log⁵n (for sufficiently large n; the threshold is astronomically large and not explicit).
- T2: via Bathie–Williams (ITCS 2024, §3.2–3.3), whenever √(M(m)F(m)) ≤ m/log⁶m for all large m, one of two fixed E^NP languages has no C[M,F] circuits for infinitely many m (worst case). M and F need not be computable.

Context, stated plainly:
- Kane–Williams (Thm 1.3) give a stronger bound, for a function in P, for MAJ-type gates when the bottom-gate count MF is below about n^1.5/log³n. The new range is MF between about n^1.5 and n²/polylog, with symmetric gates above.
- The class overlaps Alman–Chan–Williams' randomized SAT algorithm (FOCS 2016, Thm 1.9), e.g. MAJ∘MAJ∘LTF with M, F ≤ n/log⁵n. T1 does NOT derandomize Theorem 1.9.
- No prior statement for the remaining range was found in the literature searched. The proof composes known tools: F₂ probabilistic polynomials with k-wise independent sampling (AW15/ACW16; Lemma 4.2 here is a self-contained construction), modulus amplification, and batch evaluation by rectangular matrix multiplication (Williams 2014). Experts may regard it as folklore.
- Not NP, not almost everywhere, not average case, not a threshold top gate.
Where the statement can add something (literature check 2026-12-22, partly second-hand; ECCC was down):
- Depth two (M = 1 or F = 1) is SYM∘THR with at most n²/polylog gates. Tamaki (ECCC TR16-100, per its abstract) already proves E^NP bounds there for any symmetric gate. When the remaining gate is majority-like, inner product mod 2 needs 2^Ω(n) (Hajnal et al.; Nisan, as quoted by Kane–Williams).
- At three layers it adds something only outside known results:
  - for AC0[m] tops, ACW16 Cor. 1.1 covers up to n^{2−δ} bottom gates;
  - for majority tops, Kane–Williams Thm 1.3 covers circuits with fewer than about n^1.5/log³n gates or fewer than about n^2.5/log^3.5 n wires (gate and wire counts; with shared bottom gates that can include MF above n^1.5);
  - Håstad–Goldmann (Thm 5) give 2^Ω(n/F) for inner product with small middle fan-in F, for majority-like tops, any middle gates and unweighted counting bottoms; an extension to arbitrary-weight threshold bottoms looks plausible but is unchecked. It does not touch parity or general symmetric tops.
- Superpolynomial bounds for explicit functions remain open even for MAJ∘MAJ∘MAJ (and THR∘THR); Chen–Tal–Wang (ECCC TR26-039, unrefereed; read for PROOF.md) reach n^{2.5−ε} gates for THR∘THR, which also covers SYM∘THR.
Follow-up note (2026-12-22, not independently reviewed): T1 extends to up to four circuits with error n^(−D) for any constant D, with the same exponent (√(MF) ≤ n/log⁵n) and a larger starting n; only constants change. This is a diff against Section 4 (planner-reviewed only), kept in the working notes and not published separately. It is not progress toward a lower bound. The diff also checks explicitly the hypothesis B ≤ 2N of the batch step, which Section 4 uses without stating it.
Assumed or unchecked: Bertrand's postulate; the unary nondeterministic time hierarchy (exact form); Coppersmith's threshold; the proofs (not the statements) of BW24 and CW19 imports; the original weight-bound papers.

Added 2026-12-23: also compare Viola (ECCC TR20-015, Definition 6 and Corollary 7, read at source): an E^NP function needs t ≥ n²/log^{O(h)} s for depth-h, size-s circuits of And/Or/Parity/Sym/Ltf gates in which the product of Sym/Ltf fan-ins along every root-leaf path is at most t. Here the three layers have bottom threshold gates of fan-in up to n, so the path product is about M·F·n; Viola's Corollary 7 therefore overlaps T2 only when MF ≤ n/polylog.
