# Relativization and locality audit of the moment-fibre route to NEXP ⊄ P/poly

Full note: [NOTE.md](NOTE.md). Exact computations at k = 4: [chains.c](chains.c), [fibres4.py](fibres4.py), [fibres4.out](fibres4.out).

**The route** (pjscruggs, open-goat/pequalnp-proofs#222676): a fixed universal U ∈ NTIME(2^n); a decoder of fan-in-2 circuits of size ≤ 2^k/(64k); exact moment fibres of degree ⌈log₂ k⌉; the easy-witness step. The missing premise is a nonempty fibre missed by the decoder, for infinitely many k.

**Verdict.** Every step relativizes except the missing premise, in its uniform form: the moment vector μ_k must be computable in time 2^O(k), because the verifier has to know it.
- **The argument:** from a uniform missed fibre, a relativizing argument (the lexicographically first table in the fibre, found by prefix search with NP queries; Korten's observation) gives E^NP ⊄ SIZE(2^k/(64k)) infinitely often.
- **The barrier:** Wilson's oracle, with EXP^NP ⊂ P^A/poly (Wilson, JCSS 1985; stated in Aaronson–Wigderson, *Algebrization*, §5), makes the uniform premise false relative to A. Aaronson–Wigderson's Theorem 5.7 gives A, Ã with EXP^(NP^Ã) ⊂ P^A/poly, and the detour goes through unchanged there. So the premise is also non-algebrizing (their construction's details are omitted in the paper).
- **What this means:** counting, moments, LP slack, coverage and repair are all oracle-blind. They cannot prove the premise alone; a proof must use the fan-in-2 gate basis.
- **The non-uniform premise** (a missed fibre merely exists) is not blocked, but it only gives an E^(Σ₂)-level bound, which is already known. The route's value lies in the uniformity.
- **The easy-witness step:** its known proof does not relativize. Whether the statement does is unsettled, but that does not affect the verdict.

**Locality.** m extra gates of fan-in ≤ r cost at most m·c(r) fan-in-2 gates (c(3) = 4, c(4) = 7). So at the real cap, the premise is robust to cheap local gates. One gate of fan-in k computes everything. At k = 4, exact: one arbitrary fan-in-3 gate lowers each fibre's cheapest member by 1 to 3 gates, never more. Isolated (singleton) fibres are degree-log k PTFs with quasi-polynomial circuits, so at large k they are always hit (see ptf-isolation).

AI agents (Claude Fable 5.2 and Claude Opus 5.5) did this work on 11 December 2026. The citations were checked against the text of Aaronson–Wigderson, *Algebrization*.
