# The Lovász theta number and its sandwich

**Definition (`SP61.theta`).** ϑ(G) is the least t ≥ 0 such that there are unit vectors u_i in some Euclidean space, one for each vertex, orthogonal for distinct non-adjacent vertices, and a unit "handle" c with t · ⟨c, u_i⟩² ≥ 1 for every vertex.

- **`indep_le_theta`:** an independent set has at most ϑ(G) vertices (by Bessel's inequality).
- **`theta_le_colour`:** ϑ(G) ≤ k if the complement of G is k-colourable.
- So **ω(G) ≤ ϑ(Gᶜ) ≤ χ(G)**.
- **`theta_anti`, `tardos_mono`:** ϑ decreases as edges are added. Tardos's function "k ≤ ϑ(Gᶜ)" is monotone, true when G has a k-clique (`tardos_of_clique`), and false when G is colourable with fewer than k colours (`not_tardos_of_colourable`).

This is the definition and sandwich behind Tardos's 1988 theorem: a monotone function in P whose monotone circuits are exponential. **The monotone lower bound ([TardosBound.lean](TardosBound.lean)).** `SP65.tardos_exp`: with k = l² and 8 l⁶ (⌊log₂ q⌋ + 1)² ≤ q, every circuit of AND and OR gates of fan-in at most 2 computing tardos k on the edge bits of q-vertex graphs has at least 2^l gates. That is 2^(N^(1/12 − o(1))) for N = q(q−1)/2 inputs. It applies the merged monotone floor of the pequalnp.com project (Outside/L_clb_470), which needs only "true on k-cliques" and "false on the graphs of most colourings with few colours". This file imports that project module: run it in a clone of pequalnp-proofs.

**Not here:** the polynomial-time computability of ϑ (the ellipsoid method), so the gap between monotone and general circuits is a theorem only on the monotone side.

The Lean proof is [lean/Theta.lean](lean/Theta.lean): Mathlib only, standard axioms.

## Checking it

    cd lean
    lake exe cache get
    lake build

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, for a library question of the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs). No mathematician has reviewed it.
