# Slice functions: where leaving out NOT gates costs little

A *k-slice function* is false on inputs with fewer than k ones and true on inputs with more.

**Theorem (`SliceFn.slice_circuit`).** If a k-slice function on n inputs has a circuit of s AND, OR and NOT gates, it has one of at most 2s + 14n³ AND and OR gates. All gates have at most two inputs.

So a lower bound above that for circuits without NOT gates gives one for circuits with them (`slice_lower`). For other monotone functions nothing like this holds: see [NOT gates matter](../not-gates-matter).

The theorem is S. Berkowitz's (1982). The proof: every wire gets a positive and a negative copy. On inputs with exactly k ones, "x_i is false" says the same as "at least k of the other inputs are true", which needs no NOT. Two more thresholds fix the output on the other inputs.

The Lean proof is [lean/Slice.lean](lean/Slice.lean): Mathlib only, standard axioms.

## Checking it

    cd lean
    lake exe cache get
    lake build

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 9 December 2026, for an open question of the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs), whose circuit definitions it uses (Apache 2.0). Another contributor there, lizthegrey, described the same route. No mathematician has reviewed it.
