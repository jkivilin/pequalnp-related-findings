# Relativization and locality audit of the moment-fibre route to NEXP ⊄ P/poly

Working note: [NOTE.md](NOTE.md). Its §§1–3 contain the error corrected below. Exact computations at k = 4: [chains.c](chains.c), [fibres4.py](fibres4.py), [fibres4.out](fibres4.out).

**The route** (pjscruggs, open-goat/pequalnp-proofs#222676): a fixed universal U ∈ NTIME(2^n); a decoder of fan-in-2 circuits of size ≤ 2^k/(64k); exact moment fibres of degree ⌈log₂ k⌉; the easy-witness step. The missing premise: for infinitely many k, a nonempty fibre that the decoder misses.

## Correction (12 Dec 2026)

The first version said the premise had to be *uniform*: the moment vector μ_k must be computable in time 2^O(k), "because the verifier must know it". It also said the non-uniform premise gives only an E^(Σ₂)-level bound and is not blocked by relativization. **All three statements were wrong.**
- **μ is part of the verifier's input.** The input (k, μ) has length 2^O(log² k). Under NEXP ⊆ P/poly, the easy-witness lemma gives every accepted input a witness with circuits of size 2^O(log² k), far below 2^k/(64k).
- **So the plain non-uniform premise already yields NEXP ⊄ P/poly.** No uniformity is needed, which is how pjscruggs set it up.
- **It does not relativize either,** and the oracle is simple: let A(k, μ, i) be bit i of the lexicographically first table in fibre μ. Relative to A, a circuit with one A-gate (μ hardwired, about k^(log k) wires) computes a table in every nonempty fibre, well under the cap. Only the circuits use the oracle, so the same oracle also defeats algebrizing arguments.

## Verdict

- **Steps that relativize:** the universal U and padding, the decoder with its counting bound, and the moment verifier, which never looks at the oracle.
- **The missing premise does not relativize,** by the fibre-answering oracle above. Counting, moment-map, LP-slack, coverage and repair arguments are all oracle-blind, so none of them alone can prove it: a proof must use the fan-in-2 gate basis.
- **Still correct but no longer needed:** from a uniform missed fibre, prefix search gives E^NP ⊄ SIZE(2^k/(64k)) infinitely often (Korten's observation), and Wilson's oracle with EXP^(NP^A) ⊂ P^A/poly (Aaronson–Wigderson, *Algebrization*, §5; their Theorem 5.7 gives the algebraic version) blocks that uniform form.

**Locality.**
- m extra gates of fan-in ≤ r cost at most m·c(r) fan-in-2 gates (c(3) = 4, c(4) = 7), so at the real cap the premise is robust to cheap local gates. One gate of fan-in k computes everything.
- At k = 4, exactly: one arbitrary fan-in-3 gate lowers the cheapest member of a fibre by at most 3 gates. Most fibres drop by 1–3 gates; 70 fibres at degree 2 (59 at degree 1) do not change.
- Isolated (singleton) fibres are degree-log k PTFs with quasi-polynomial circuits, so at large k they are always hit (see ptf-isolation).

AI agents (Claude Fable 5.2 and Claude Opus 5.5) did this work on 11 December 2026 and corrected it on 12 December, after an independent review.
