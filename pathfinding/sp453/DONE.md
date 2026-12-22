# sp453: E^NP lower bound for one threshold gate over AC0[⊕], with top fan-in up to n^(2−δ)

2026-12-23. AI-generated (Fable planner, Claude Opus 5.5 executor) and AI-reviewed (the planner, plus an independent Opus 5.5 xhigh review that also checked both fix rounds); NOT refereed.
The proof assembles known tools on the sp429/sp435 pipeline:
- Razborov–Smolensky with small-bias seeds;
- the ACW16 digit decomposition;
- Williams' batch evaluation;
- the Chen–Williams / Bathie–Williams transfer, with the PCPP verifier time imported from BGHSV.

**Correction (2026-12-23): the novelty claim is withdrawn.** Viola (ECCC TR20-015, Definition 6 and Corollary 7, read at source): an E^NP function needs t ≥ n²/log^{O(h)} s for depth-h, size-s circuits of And/Or/Parity/Sym/Ltf gates in which the product of Sym/Ltf fan-ins along every root-leaf path is at most t. One threshold or symmetric gate of fan-in M over AC0[⊕] has t = M, and two threshold layers have t = MF. So T2 and T2′ follow from Viola's Corollary 7, at least for bottom-size exponents ε below some c·δ/d. Whether c reaches our ε = δ/(64d) depends on an unstated constant (his Lemma 17), which we did not check. The scope lines below that say known results reach only polylog or n^ε fan-in are wrong. What remains ours is T1/T1′, the deterministic acceptance-probability algorithms, which Viola's degree argument does not give. Found by a literature gate run for a follow-up; we had missed Viola's paper.

Results (as first published):
- T1, T2 and T2′ hold for every top fan-in from 1 to m^(2−δ); the n^(2/3) below concerns novelty only.
- T2: for every δ ∈ (0,1) and d ≥ 1, E^NP contains a language that, for infinitely many m, has no circuit made of one arbitrary-weight threshold gate with at most m^(2−δ) wires over depth-d AC0[⊕] circuits of size 2^(m^(δ/(64d))).
- T2′: the same for two threshold layers with MF ≤ m^(2−δ).
- T1, the deterministic estimator behind it: error 1/n, time 2^(n − n^(δ/16)).
Scope:
- Known results cover arbitrary-weight tops only up to fan-in polylog(n) (Chen–Lu–Lyu–Oliveira 2021, for quasi-polynomial ACC0∘THR bottoms) or n^ε (Alman–Chan–Williams 2016).
- Correlation bounds (Chen–Lyu 2021) already exclude fan-in up to about n^(2/3), by a hand argument here. The range we state is therefore n^(2/3) < M ≤ n^(2−δ), which the reviewer judged conservative.
- We found no prior result in that range; the search was not exhaustive.
- This is a special case of Chen–Ren's open problem on THR∘ACC0, which remains open.
- Not claimed: other moduli, fan-in n² or more, SAT, average-case or almost-everywhere bounds, NP. A sanity section checks that T2 does not imply open depth-3 AC0 bounds.
Files: PLAN.md, GATE.md (the literature gate), PROOF.md (v3), REVIEW.md (the planner's review), toy453.py with its output.
