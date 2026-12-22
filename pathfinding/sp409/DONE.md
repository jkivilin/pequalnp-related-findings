# sp409 — Lean formalization of sp406 Theorem 1 (2026-12-22)

Fable (subagent) wrote the proof; Opus 5.5 reviewed the definitions and statements and found them faithful and non-vacuous.

- `lean/GlueLowerBound.lean`: Lean 4 + Mathlib, `import Mathlib` only. It has no sorry, no axiom declarations and no native_decide. All 8 main theorems depend only on [propext, Classical.choice, Quot.sound] (see `lean/GlueLowerBound.out`).
- Statement: in sp371's model 2 at weight 2 (inputs x_j, P_j, Q_j, T, U/R/V_jl), take any monotone fan-in-2 AND/OR circuit that agrees with the K_n-minus-S target on both slices. If k ≥ 2 and n ≥ k², it has at least C(k,2) − 1 gates, and the AND chain of the R_jl over pairs in S meets that bound (`glue_size_exact`, as `IsLeast`). The proof is given in two circuit models: a straight-line program (`Circ`) and a gate DAG (`Dag`).
- Review notes: `Inp` keeps the inputs that are constant or duplicated on the slices, so it is a superset of glue5.py's set, which only strengthens the lower bound. `size` counts dead gates, which is also harmless.
- Scope: Theorem 1 only, not sp406's Theorem 2 or its corollary. The result is about a proof technique (free gluing), not real band cost (see sp408).
- Hashes are in SHA256SUMS: watermarked file and .out, plus the unwatermarked sha.
