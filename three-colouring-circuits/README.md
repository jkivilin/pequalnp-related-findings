# Three-colouring circuits and formulas below every exponential

Fix a degree bound D and a number k. There is a constant C such that for every graph G on n vertices with all degrees at most D:

**`T0a`.** The sum over the proper three-colourings f of G of the product of the variables x(v, f v) has an arithmetic formula of at most C · 2^(n/k) nodes, correct in every commutative ring in which 2 is invertible.

**`T1`.** Give each vertex a list of allowed colours (3n input bits). A circuit of at most C · 2^(n/k) AND, OR and NOT gates, with one or two inputs each, decides whether G has a proper three-colouring from the lists.

**`T4`.** The same holds for formulas, where no result is used twice: at most C · 2^(n/k) leaves, for n ≥ 1.

So the exponent goes below every ε n. The circuit or formula depends on the graph, and C is astronomically large: this is theory only.

## Whose idea it is

The method is not ours. OpenAI and Anthropic announced in October 2026 that 3-SAT can be solved in time 2^(o(n)). We followed the simplified proof in Siyuan Zhuang's *Dominant Strings for 3-SAT* (9 November 2026, [github.com/suquark/NotETHSimplified](https://github.com/suquark/NotETHSimplified)). Other Lean proofs of the announced result exist; we did not read them.

What is here is an independent Lean proof of the circuit form for three-colouring: [lean/ThreeColouring.lean](lean/ThreeColouring.lean), Mathlib only, standard axioms. Some differences from the paper:

- wires are equality tests throughout, and the exponents are kept in natural numbers;
- the statement is about formulas and circuits, so no machine or running time appears;
- `T1` evaluates the formula of `T0a` modulo 2^(2n+2) − 1. That number is odd, so 2 is invertible, and it exceeds 3^n, so a nonzero count stays nonzero;
- `T4` evaluates it in a field of constant size with well-chosen weights, after balancing the formula.

## What NOT gates buy here

For a fixed graph, the function in `T1` and `T4` is monotone in the lists, yet the formulas use NOT. Without it, formulas need 2^(cn) leaves on some graphs of bounded degree: a reduction from a theorem of Pitassi and Robere, on paper, in [without-not.md](without-not.md). Larger gaps of this kind are known for other functions. For circuits the question is open, but one route is closed. **`slice_colouring`:** on the lists with exactly w allowed pairs (false below, true above), the function has circuits *without* NOT of at most 2C · 2^(n/k) + 14(3n)³ gates. This follows from `T1` and Berkowitz's theorem on slice functions ([slice-functions](../slice-functions)). So a lower bound of 2^(cn) for monotone circuits cannot come from a single slice.

## Checking it

    cd lean
    lake exe cache get
    lake build

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 8 and 9 December 2026, during work on the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs), whose circuit definitions it uses (Apache 2.0). No mathematician has reviewed it.
