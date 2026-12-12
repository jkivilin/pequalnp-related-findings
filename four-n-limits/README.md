# Gate elimination at 4n: an audit of the Lean 4n bound, and where single-step potentials stop

Context: Mishra and Santhanam, [ECCC TR26-260](https://eccc.weizmann.ac.il/report/2026/260/) (revision of 3 Nov 2026), prove 4n − O(log n) over B₂ for affine dispersers, Theorem 4.1: 4n − 10d. A Lean version, 4n ≤ cost + 9d, is in [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier) (PR #7449).

## 1. Audit of the Lean statements against the paper (statements only)

The audit compared cslib's statements and definitions with the paper; it did not check proofs. The statements were extracted verbatim from cslib by a separate AI agent; the auditing agent did not read cslib's code.
- **Matches the paper:** the circuit model (all 16 binary functions plus constants, acyclic, exact computation on all inputs) and the affine-disperser definition (non-constant on every injective affine image of dimension d).
- **The cost measure is not vacuous.** Constants and the six functions that ignore an argument cost 0; cost ≤ size is proved.
- **The bound** 4n ≤ cost + 9d is slightly stronger than the paper. Its potential, s + 3q + 5·(unpaired parameters of degree ≥ 1) with κ = 9, is feasible in our LP once Case 5 is credited a third deletion. With the paper's own Case 5 count, [lp_basic.py](lp_basic.py) gives the corner (6, 4, 10) and makes (5, 3, 9) infeasible.
- **Gaps against the paper:**
  - The paper's 4n − O(log n) is not formalized. The explicit instances give 4N − 19332·N^(4/5) and 4N − 54N/(log N + 1) − 9; `Li.primeDisperser` is a Ben-Sasson–Kopparty-type disperser, not Li's.
  - The refuter's running time is not formalized.

## 2. Single-step potentials stop at 4 (exact, in our own model of the paper's moves)

- **The paper's optimality remark** ([lp_basic.py](lp_basic.py)). Remark 4.3 is reproduced as an exact LP certificate: "create a pair" (Case 4) plus "release a pair" (Cases 1 and 3) give κ − α ≤ 4.
- **Explicit tight states** ([sim.py](sim.py), [sim2.py](sim2.py), [sim3.py](sim3.py), [tight_degree.py](tight_degree.py)). Our simulator implements fixing a parameter, exchanging an auxiliary variable with a parameter, and identifying two parameters. In state build2, every one of 414 single moves deletes at most 4 and removes one parameter. For weights depending on the degree class (1, 2, 3+), build2 (when w(2) ≥ w(3)) or build4 (when w(2) ≤ w(3)) caps every move at 4 + max w. This is checked exactly on the extreme rays.
- **Counting invariants do not help** ([sim4.py](sim4.py)). build2top stacks three AND/XOR layers on the tight bottom: about 4.9 gates and equations per parameter, satisfying the theorem's own invariant V ≥ 10a. Still, every single move deletes at most 4.
- **Pairs and multi-step strategies** ([sim5.py](sim5.py), [greedy.py](greedy.py)). With pair creation and release added, exhaustive search shows that the best strategy on build4 pays exactly 10 per unit (the paper's rate) for two units, at N = 2, 3 and 4. At three units the exact best totals are 34, 31 and 31, a surplus of 1 at N = 3 and N = 4. Beyond the exhaustive layers we have only beam-search lower bounds. The search-*.out files print "NOT exhaustive" for the run as a whole; the three-unit values are exact because the second layer fits under the beam. Neither direction is supported: these small circuits collapse and are far from disperser circuits, so a surplus on them says nothing about a credit term. (An earlier version said the tight run lengthens with N; the exact runs showed it does not.)

**What this shows:** in our model, a step lemma that must hold in every state cannot pay more than 4 + α per parameter, for flat weights and for weights by degree class. **What it does not show:** a limit for proofs that use an invariant which disperser-computing states keep and these tight states break. A small near-tight disperser circuit on which tight steps chain is exactly what we could not construct.

**Caveats:**
- The simulator is our own reading of the paper's operations; the reading choices for pairs are in sim5.py's docstring.
- Degrees above 3 are not distinguished.
- None of this is a theorem about all proof methods.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) did this work on 11 December 2026.
