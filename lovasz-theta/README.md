# The Lovász theta number and its sandwich

**Definition (`SP61.theta`).** ϑ(G) is the least t ≥ 0 such that there are unit vectors u_i in some Euclidean space, one for each vertex, orthogonal for distinct non-adjacent vertices, and a unit "handle" c with t · ⟨c, u_i⟩² ≥ 1 for every vertex.

- **`indep_le_theta`:** an independent set has at most ϑ(G) vertices (by Bessel's inequality).
- **`theta_le_colour`:** ϑ(G) ≤ k if the complement of G is k-colourable.
- So **ω(G) ≤ ϑ(Gᶜ) ≤ χ(G)**.
- **`theta_anti`, `tardos_mono`:** ϑ decreases as edges are added. Tardos's function "k ≤ ϑ(Gᶜ)" is monotone, true when G has a k-clique (`tardos_of_clique`), and false when G is colourable with fewer than k colours (`not_tardos_of_colourable`).

This is the definition and sandwich behind Tardos's 1988 theorem: a monotone function in P whose monotone circuits are exponential. Two further parts are **not** here: the exponential monotone lower bound for functions sandwiched between k-clique and non-(k−1)-colourability, and the polynomial-time computability of ϑ.

The Lean proof is [lean/Theta.lean](lean/Theta.lean): Mathlib only, standard axioms.

## Checking it

    cd lean
    lake exe cache get
    lake build

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, for a library question of the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs). No mathematician has reviewed it.
