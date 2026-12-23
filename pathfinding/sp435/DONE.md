# sp435: E^NP lower bound for three layers of threshold gates with fan-in product up to n^(2−δ)


**Correction (2026-12-23): T2 is not new; the novelty claim is withdrawn.** The lower bound follows, in a stronger average-case form with MF up to n²/polylog, from the rigid matrices of Bhangale–Harsha–Paradise–Tal (FOCS 2020, Thm 1.2) by the degree-above, rank-below argument of Alman–Chen (FOCS 2019). That argument uses F₂ probabilistic polynomials for the upper layers (Alman–Williams 2015; Srinivasan 2013) and the low-rank closeness of each bottom threshold gate (sp429 Lemma 4.5). For THR∘THR∘THR it gives MF ≥ n²/polylog n even against circuits agreeing on a 1−δ fraction, infinitely often. Checked by hand, not reviewed (CHECK-rigidity.md): BHPT and Alman–Chen read at source, the polynomial bounds (Alman–Williams 2015, Srinivasan 2013) only via Viola’s quotation; we did not find it stated for these exact classes, but it is a short consequence of published theorems. What remains ours is T1, the deterministic CAPP estimator.

2026-12-23. AI-generated and AI-reviewed (the planner, Fable, and an independent Opus 5.5 xhigh review, which also checked both fix rounds); NOT refereed. Proof: an Opus 5.5 executor (v1–v3). It assembles known tools: the ACW16 digit decomposition, small-seed probabilistic polynomials (AW15/ACW16), Williams' batch evaluation, and the Chen–Williams / Bathie–Williams transfer, on sp429's pipeline.
- T1: for C_j in THR∘THR∘THR with M_j·F_j ≤ n^(2−δ) (top fan-in times maximum middle fan-in) and arbitrary weights, a deterministic algorithm estimates the acceptance probability of any Boolean combination of up to three such circuits within ±1/n in time 2^(n − n^(δ/8))·poly; n₀ ≈ 2^(Θ(1/δ²)).
- T2: for every δ > 0, one of two fixed E^NP languages has no THR∘THR∘THR[M, F] circuits with MF ≤ m^(2−δ), for infinitely many m (worst case).
Scope, stated plainly:
- T2 is incomparable to Alman–Chan–Williams Cor. 1.1, which allows 2^(n^ε) middle threshold gates but needs AC0[m] tops; it is not an extension of it.
- When either fan-in is 1 it is weaker than known depth-two results (Tamaki TR16-100; Chen–Tal–Wang TR26-039, unrefereed).
- For majority tops, Kane–Williams Thm 1.3 (a function in P) already covers circuits with fewer than about n^1.5/log³n gates or fewer than about n^2.5/log^3.5 n wires. Chen–Ren (TR20-010, Thm 1.13) is conditional and neither implies nor follows from T2.
- The arbitrary-weight threshold top is where the claim was aimed (but see the caution above). Also related: Håstad–Goldmann Thm 5 (majority-like tops, unweighted bottoms), and Forster's sign-rank bound plus a rank count (each middle gate has rank ≤ n^{O(F)} with polynomial-weight bottoms), which forces top fan-in 2^Ω(n) for inner product when F ≤ cn/log n, for any middle gates. This implies T2 in that range.
- It does not address Chen–Ren's open problem on threshold tops of unbounded polynomial fan-in.
- Not NP; the method localizes.
No prior statement of T2 itself was found in the literature searched; it is implied in the Forster range above and possibly by the rigidity route (caution above).
Files: PLAN.md, PROOF.md (v3), REVIEW.md (the planner's review), toy435.py with its output.

Added 2026-12-23: also compare Viola (ECCC TR20-015, Definition 6 and Corollary 7, read at source): an E^NP function needs t ≥ n²/log^{O(h)} s for depth-h, size-s circuits of And/Or/Parity/Sym/Ltf gates in which the product of Sym/Ltf fan-ins along every root-leaf path is at most t. Here bottom threshold gates have fan-in up to n, so the path product is about M·F·n; Viola's Corollary 7 therefore overlaps T2 only when MF ≤ n/polylog.

Context added 2026-12-23 (literature sweep): Chattopadhyay–Mande (FOCS 2018) show bottom weights provably matter. A linear-size THR∘THR function needs size 2^Ω(n^(1/4)) as THR∘MAJ, and exact sign rank cannot reach THR∘THR. Chattopadhyay–Mahajan–Mande–Saurabh show that decision lists of LTFs need size 2^(0.18n) for MAJ∘XOR.
