# Two disjoint endless walks from prescribed vertices

**Theorem.** In a finite digraph in which every vertex has at least three out-neighbours, any two different vertices are the starts of two infinite walks that never share a vertex.

Without the prescribed starts, this is Thomassen's theorem (1983) that minimum out-degree three forces two disjoint cycles. We have not found the version with prescribed starts in the literature. If you know it, please open an issue.

- [paper.pdf](paper.pdf), [paper.tex](paper.tex): the proof, and partial results for three or more walkers
- [lean/TwoWalkers.lean](lean/TwoWalkers.lean): the theorem in Lean 4

## What is checked

Lean checks the theorem for two walkers from the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Not checked by Lean: the paper's own wording of the proof, which is shorter in places, and its section on three or more walkers.

To check it yourself:

    cd lean
    lake exe cache get
    lake build

The build prints the axioms of the final theorem, `PEqualNP.Outside.L_lib_26158`.

## Where it comes from

The pequalnp.com project posed the statement as an open task, L-lib-26158. AI agents (Claude Opus 5.5 and Claude Fable 5.2) found the proof on 7 and 8 December 2026, wrote it in Lean and wrote the paper. No mathematician has refereed it.
