# The log-rank lower bound for communication

A deterministic two-party protocol is a tree whose inner nodes are Alice's or Bob's one-bit messages and whose leaves are outputs; its depth is the number of bits exchanged.

- **`SP55.log_rank`.** Over any field, a protocol of depth D computing f : X → Y → Bool has rank(M_f) ≤ 2^D, where M_f is f's 0/1 matrix. So D ≥ ⌈log₂ rank M_f⌉ (`log_rank_bits`).
- **The steps:** a depth-D tree has at most 2^D leaves (`leaves_le`); the inputs reaching a leaf form a rectangle on which the output is constant (`rects_mono`); these rectangles partition X × Y (`rects_partition`); M_f is the sum of the 1-leaves' rank-one matrices (`rect_sum`).
- **Checks:** equality on n bits needs n + 1 bits (`eq_bits`), and x ≤ y on Fin N needs N + 1 ≤ 2^D (`le_lower`, a triangular matrix).

The bound is Mehlhorn and Schmidt's (1982); see Kushilevitz and Nisan (1997), Lemma 1.28. The Lean proof is [lean/LogRank.lean](lean/LogRank.lean): Mathlib only, standard axioms. It also proves rank(A + B) ≤ rank A + rank B, which this Mathlib version lacks.

## Checking it

    cd lean
    lake exe cache get
    lake build

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, for a library question of the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs). No mathematician has reviewed it.
