# The downward self-reduction of Chukhin–Gajulapalli–Golovnev–Mihajlin (§6.2, Lemma 6.3) in Lean

Paper: arXiv 2611.07972v1, "A Little Derandomization Goes a Long Way: Unconditional Circuit Lower Bounds using Low-Degree PIT". [SelfReduction.lean](SelfReduction.lean) imports only Mathlib. It has no sorry and uses only the standard axioms. sha256 `f36014a4e55450cb39861189f4d2630e0fb967d62ceae8e6d9a2779799069d6f`.

| Lean | paper |
|---|---|
| `P blk A R` | the assignment polynomial P_R^(d) (called "partition polynomial" in our Lean docstrings) for input blocks V_1..V_d |
| `sub blk A i s` | the substitution χ_{i,s} ⊙ x |
| `BP`, `BP.val` | a branching program and the function computed from each node |
| `recurrence`, `BP.recurrence` | P_α = P_α0(χ_{i,0} ⊙ x) + P_α1(χ_{i,1} ⊙ x) |
| `eval_P`, `P_eq_zero_iff` | P_R(e(µ)) = R(µ); P_R = 0 iff R is unsatisfiable |
| `lemma63` | soundness, for any linear π that fixes the assignment monomials and commutes with the substitutions: if every node test passes, then π(C α) = P_{R_α} at every node |
| `lemma63_unsat`, `lemma63_complete` | with the start test, R is unsatisfiable; and the converse for the true polynomials |
| `trunc_mon`, `trunc_sub`, `lemma63_trunc` | the truncation π_{≤d} has both properties, and the lemma holds with it |

**Not modelled:** circuits (the guessed C α are polynomials), the class 𝒞, the algorithm, running times, and the set-multilinear projection of §8.3.

**Checking the paper:** nothing in §6.2 or Lemma 6.3 was found wrong. Two points are implicit there:
- the unsatisfiability conclusion needs 1 ≠ 0 in the coefficient ring;
- the commutation claim for the truncation needs a small monomial lemma.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) did this work on 11 December 2026.
