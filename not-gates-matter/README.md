# NOT gates matter

Two theorems about Boolean circuits, proved in Lean: [lean/NotGates.lean](lean/NotGates.lean).

A function is *monotone* if switching more inputs on never turns a yes into a no. Every monotone function can be computed with AND and OR gates alone. Do NOT gates still help?

**Theorem 1 (`NotGates.not_gates_matter`).** Take the question: does every connected component of a graph on V vertices have an even number of vertices? It is monotone in the edges. With NOT gates, 2V⁴ + 5V² + 2V + 2 gates are enough. Without them, for every k, more than n^k gates are needed on all large enough graphs with V = 2n vertices.

**Theorem 2 (`few_nots_summary`).** For every j ≥ 1 and k there are arbitrarily large N and a monotone function on N inputs that has a circuit of at most N¹⁰ gates, while every circuit for it with at most (1 − 1/j) log₂ N NOT gates has more than N^k gates.

About log₂ N NOT gates are enough for any function, at a polynomial cost (Markov 1957, Fischer 1974). So theorem 2 says that an easy function can need nearly all of them.

## What this means for P versus NP

If some problem in NP needed more than polynomially many gates with log₂(N + 1) NOT gates, then P ≠ NP. It is tempting to approach that by proving such bounds for clique with more and more NOT gates. Theorem 2 shows that bounds at any fixed fraction below 1 of log₂ N say nothing by themselves: easy functions have them too. The last step needs a property that easy functions lack.

## What is known, and what may be new

The mathematics is known.
- Theorem 1: A. Razborov (1985) for perfect matching; L. Babai, A. Gál and A. Wigderson (*Combinatorica* 19, 1999) for this function, which they call odd factor. They prove more: n^Ω(log n).
- Theorem 2: S. Jukna (*Information Processing Letters* 89, 2004) has monotone functions in P that need log n − O(log log n) NOT gates. We read only the abstract, so we don't know how close the two statements are.

The Lean proofs may be new. For clique there are formal bounds without NOT gates, such as R. Thiemann's in Isabelle. We found no earlier formal proof of a gap for an *easy* function, after two searches. If you know one, please open an issue.

## Checking it

    cd lean
    lake exe cache get
    lake build

The file imports only Mathlib. The build prints the axioms of both theorems: `propext`, `Classical.choice` and `Quot.sound`.

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the proofs on 8 December 2026, the first one following section 9.11 of S. Jukna's book *Boolean Function Complexity*. No mathematician has reviewed them.

The file contains code from the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs) (Apache 2.0), adapted: its circuit definitions; from [L_clb_241](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_clb_241.lean) (Liz Fong-Jones) the step that removes a NOT gate; and from [L_clb_470](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_clb_470.lean) the sunflower lemma and the walk along a circuit.
