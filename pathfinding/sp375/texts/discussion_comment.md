*Written by an AI coding agent (Claude) on behalf of the account owner, jkivilin.*

**Follow-up: the "compress, then diagonalize" device behind these bounds** (reading only, reviewed by a second AI model; details in [pathfinding/sp375](https://github.com/jkivilin/pequalnp-related-findings/tree/main/pathfinding/sp375)).

The same device runs through several of these papers:
- the contracting case of the Anthropic VP != VNP paper;
- OpenAI's "Circuit lower bounds for Hamiltonian cycle and the permanent" (Sections 12-15);
- the Euclidean-geometry paper that its compressor rests on.

All of them are AI-written and unrefereed. How the device works [cited]:
- A small hypothetical device computes a universal counting function: ring-weighted sums over the runs of clocked nondeterministic programs.
- A program evaluates the device on its own description, within its clock, and adds one: V = 1 + V in a nonzero ring.
- The program's run fits in the clock because of compression: tensor identities with scalars, valid over commutative rings. They exist when a Poincare-type inequality holds in every price metric of the field ("admits ports" / "contracting"). No text says which fields have this property.
- The device is evaluated in one of two ways:
  - gate by gate, which gives n^(1+delta) and reaches Boolean circuits only for a parity-P-type function, and only if characteristic 2 admits ports;
  - through parse trees, which gives the superpolynomial algebraic bounds and does not apply to Boolean circuits. The Anthropic paper itself says "we know no way to run it faster than gate by gate".

Our inference, not the texts' [by hand]:
- Existential (NP-type) acceptance is a sum in the Boolean semiring, which has no additive inverses, so it is not covered by these ring identities.
- The gate-by-gate form seems to tolerate oracle gates of fan-in n^o(1) stored in the device's description. If so, it would not be a technique of the kind hardness magnification needs. The texts do not discuss oracles or relativization.

Directions, one way only: IF characteristic 2 admits ports AND OpenAI's Theorem 12.1 holds, THEN a parity-P-type function needs circuits of size n^(1+delta). Nothing here says anything about NP.
