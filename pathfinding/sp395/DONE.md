# sp395: the sp392 theorem in Lean (2026-12-21/22)

Fable (subagent) formalized the full theorem of sp392 in Lean 4 + Mathlib, `import Mathlib`
only: `lean/GapMCSPFull.lean` (namespace SP395; watermarked; hashes in SHA256SUMS).
Compiles with exit 0, no sorry, no native_decide, no axiom declarations; all 19
`#print axioms` lines are [propext, Classical.choice, Quot.sound] (`lean/GapMCSPFull.out`).

Main statement (`gapMCSP_program_lower_bound`): for every finite monoid S and c > 2 there
is n0 such that for n >= n0 every program over S on the 2^n points of the cube with length
<= 1/(4 log2(3|S|)) * 2^n * log2 n takes the same value on some truth table of circuit
complexity <= n^c and some of complexity >= 2 n^c. Also proved: Theorem' for every c > 1
(`gapMCSP_program_lower_bound_of_one_lt`), any gap A n^c' (`gapMCSP_program_general`),
exact MCSP (`no_program_decides_MCSP`), and Corollary 1 for oblivious and non-oblivious
bounded-width branching programs. Not formalized: Corollary 2 (MOD formulas, via the
Barrington-Therien translation), the numeric n0, the novelty claims.

Circuit measure: fan-in-2 AND/OR and NOT gates, each counted, output the last gate, no
constants (within a constant factor of the usual measures; the general A n^c' form makes
the result measure-independent up to polynomial relation).

Review (Opus 5.5): statements and definitions faithful to sp392/PROOF.md, nothing vacuous;
checked with small Lean experiments (wire indexing, projections, n = 0). Proofs are
kernel-checked. See NOTES.md for the map from Lean theorems to PROOF.md steps.
