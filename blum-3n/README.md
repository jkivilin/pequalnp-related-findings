# Blum's function takes 3n − 3 gates

**Theorem (`Blum3n.blum_floor`).** Take n = 2^k data bits x, three addresses a, b, c of k bits each, and three more bits p, q, r. Any circuit of two-input gates, all 16 kinds allowed, for

    q (x_a x_b  or  p x_b (x_c + r))  or  (not q) (x_a + x_b)        (+ is XOR)

has at least 3n − 3 gates. The function has n + 3 log n + 3 inputs.

The theorem is N. Blum's (*Theoretical Computer Science* 28, 1984). The proof follows the sketch in section 5.5 of I. Wegener's *The Complexity of Boolean Functions*; the last case, which the book only outlines, is worked out in [proof.md](proof.md). The Lean proof is [lean/Blum.lean](lean/Blum.lean): Mathlib only, standard axioms.

It uses the toolkit of [counting-mod-3](../counting-mod-3). The steps that remove three gates (`fin3`, `three_reader`, `xor_case`) no longer depend on the function. When all readers of a data bit are XOR gates, the proof substitutes a wire for that bit; whether some constant always removes three gates there is not settled.

## Checking it

    cd lean
    lake exe cache get
    lake build

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 8 December 2026, for an open question of the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs), whose circuit definitions it uses (Apache 2.0). No mathematician has reviewed it.
