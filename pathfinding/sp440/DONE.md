# sp440: Nečiporuk branching-program bounds for MKTP at small thresholds

2026-12-22. Proved and reviewed by AI models (two rounds), not refereed. Plan: Fable. Proof: an Opus 5.5 executor (v1, v2). Reviews: Fable, and an independent Opus 5.5 xhigh review that also checked the v2 fixes.

This adapts the Nečiporuk argument of Cheraghchi–Hirahara–Myrisiotis–Yoshida (CHMY) for MKTP to thresholds C log n ≤ θ ≤ n − C log n, by padding.
- Theorem A: for every interval of Θ(log n) input positions, MKtP[θ] has 2^{θ/2−O(log n)} sub-functions. The same holds for MKTP[θ] (assuming an efficient universal machine, as CHMY do) and for the gap versions up to gap θ/4.
- Theorem B: deterministic branching programs need size Ω(nθ/(log n·log θ)). Nondeterministic and parity branching programs need Ω(n√θ/log n). These are superlinear at θ = (log n)^d for d > 1 and d > 2 respectively. If the universal machine needs log²n steps to read its header, the thresholds become d > 2 and d > 4 (Remark 4.9).
- Prop D, the standard sparsity cap: Nečiporuk's method cannot exceed O(nθ/log²θ) here. So these bounds sit far below the known magnification thresholds (McKay–Murray–Williams) and imply nothing beyond themselves.
- Corollary G: a B2-formula bound, with no novelty claim.

Novelty is claimed for branching programs only. Oliveira–Pich–Santhanam (Thm 1.3) already give unconditional U2-formula bounds at polylog thresholds. This is not MCSP, and not a path toward P ≠ NP.
Side remark: CHMY's Lemma 27 is, as printed, stated more generally than it holds (error c·log K(xy)). It is true with error O(log|xy|), which is all CHMY use, so their results are unaffected.
Files: PLAN.md, PROOF.md, REVIEW.md (the planner's review).
