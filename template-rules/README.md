# What a three-colouring template must contain

The [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs) studies *templates*: fixed lists of simple rules, run on an ordered graph of any size (its file `PEqualNP/Defs/UniformTemplate.lean`). A template that decides three-colourability of all graphs would give P = NP. Two facts about templates:

- **[needs_not_and_order.lean](lean/needs_not_and_order.lean).** A template that decides three-colourability of all graphs, or its negation, contains a NOT rule and an order rule. Two more theorems there (`needs_not_and_order_legal`, `needs_not_legal`) assume only that it is right on the legal masks, those that name a graph.
- **[complement_at_double_width.lean](lean/complement_at_double_width.lean).** For every well-formed template T of width r ≥ 1 there is one of width 2r, with 5|T| + 11r + 16 rules, that gives the opposite answer on every graph.

## How

- **NOT:** without it, the run is an AND/OR circuit of polynomial size in the edge bits. A reduction turns it into one that separates cliques from colourable graphs, which needs more gates than that.
- **Order:** for each width there are two graphs, one three-colourable and one not, that no template without the order tells apart.
- **Complement:** the new template runs the old one, counts its rounds on the extra variables, keeps the last round's result and flips it.

## Checking it

The files import Mathlib and the project's definitions. In a clone of [pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs), run `lake env lean` on them from its `lean` folder.

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the proofs on 8 December 2026. The order half and the monotone circuit bound come from files already merged in the project (`L_lib_25496`, by another contributor, and `L_clb_470`, with the files it credits; Apache 2.0). No mathematician has reviewed the result.
