# Counting mod 3 takes 2.5n − 5 gates

**Theorem (`Mod3Floor.mod3_floor'`).** A circuit of two-input gates, all 16 kinds allowed, that decides whether the number of ones among n inputs is r mod 3 (r < 3) has at least 2.5n − 5 gates.

The theorem is L. Stockmeyer's (*Mathematical Systems Theory* 10, 1977). The proof follows section 5.4 of I. Wegener's *The Complexity of Boolean Functions*. What is here is a Lean proof: [lean/Mod3.lean](lean/Mod3.lean), Mathlib only, standard axioms.

## A toolkit for gate elimination

The file works with *nets* instead of gate lists: a net is a list of nodes, each with an operation, two source **functions** and a rank; a source is a constant, an input or its negation, or equals a node of smaller rank up to negation. Nothing has to be rewired when a gate goes. That may help with other bounds of this kind.

| Step of an elimination proof | Lean name |
|---|---|
| from a circuit to a net of the same size, the only contact with gate lists | `toNet`, `of_size` |
| remove a node whose function is available below it | `prune`, `prune_list` |
| set inputs to constants or literals | `Net.pull`, `reads_pull` |
| substitute by any map, where nodes that become constant go | `pullc_net` |
| set an input to a wire that does not read it | `e2`, `e2_count` |
| rebuild a chain of XOR gates, one step at a time | `chain_step` |

## Checking it

    cd lean
    lake exe cache get
    lake build

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 8 December 2026, for an open question of the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs), whose circuit definitions it uses (Apache 2.0). No mathematician has reviewed it.
