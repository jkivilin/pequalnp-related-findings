# sp429: deterministic acceptance-probability estimation for SYM∘SYM∘THR, and an E^NP lower bound

2026-12-22. Proved and reviewed by AI models; NOT refereed. Plan: Fable. Proof: an Opus 5.5 executor (versions 1–3). Reviews: Fable (two adversarial rounds) and an independent Opus 5.5 xhigh review that had not seen the earlier ones (verdict: sound, given the imports), which also checked the v3 fixes. Imports are listed and quoted in PROOF.md.

Class C[M,F]: a symmetric top gate of fan-in M, symmetric middle gates of fan-in F, and integer-weight threshold gates at the bottom.
- T1: a deterministic algorithm estimates the acceptance probability of any Boolean combination of up to three C[M,F] circuits within ±9/n in time 2^{n − log²n}·poly(n), whenever √(MF) ≤ n/log⁵n (for sufficiently large n; the threshold is astronomically large and not explicit).
- T2: via Bathie–Williams (ITCS 2024, §3.2–3.3), whenever √(M(m)F(m)) ≤ m/log⁶m for all large m, one of two fixed E^NP languages has no C[M,F] circuits for infinitely many m (worst case). M and F need not be computable.

Context, stated plainly:
- The case M = 1 has the form of Tamaki's depth-2 bound n²/polylog (Tamaki TR16-100 unread here; ECCC was down).
- Kane–Williams (Thm 1.3) give a stronger bound, for a function in P, for MAJ-type gates when the bottom-gate count MF is below about n^1.5/log³n. The new range is MF between about n^1.5 and n²/polylog, with symmetric gates above.
- The class overlaps Alman–Chan–Williams' randomized SAT algorithm (FOCS 2016, Thm 1.9), e.g. MAJ∘MAJ∘LTF with M, F ≤ n/log⁵n. T1 does NOT derandomize Theorem 1.9.
- No prior statement for the remaining range was found in the literature searched. The proof composes known tools: F₂ probabilistic polynomials with k-wise independent sampling (AW15/ACW16; Lemma 4.2 here is a self-contained construction), modulus amplification, and batch evaluation by rectangular matrix multiplication (Williams 2014). Experts may regard it as folklore.
- Not NP, not almost everywhere, not average case, not a threshold top gate.
Assumed or unchecked: Bertrand's postulate; the unary nondeterministic time hierarchy (exact form); Coppersmith's threshold; the proofs (not the statements) of BW24 and CW19 imports; the original weight-bound papers.
