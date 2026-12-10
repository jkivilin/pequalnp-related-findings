# Every uniform template is decided in polynomial time with exponent a·r + b

This is the converse direction of the pequalnp.com project's template route (hub task L2P-MACHINE-ASSEMBLY, b0e953ed3132; known from Immerman 1986 and Vardi 1982). There are fixed constants a and b such that every `WellFormed` width-r rule list T, ordered or not and with NOT and PREV allowed, has its answer on graph codes decided:

- in `DTIME (c·(len+2)^(a·r+b) + c)`, and
- in the project's P.

The theorem `X` in [TemplateInP.lean](TemplateInP.lean) states this exactly as the hub task does, character for character.

**Proof.** One evaluator `V` handles all lists. It is written once in the project's polynomial-time Words calculus, so it has a single time polynomial. Its input holds:

- the table size n^r in unary;
- the number of rules;
- the rules, as data;
- the graph bits.

For a fixed list, the decider does three things:

- prepends the rule data, in linear time;
- multiplies the unary counter by n, r times, with one fixed function;
- runs `V`.

The project's `comp_time` turns this into the explicit exponent. `V` is a flat state machine iterated with `cpt_iterMeasure`, and its run equals the project's `tableIter`. The final step is the project's `tableAnswer_eq`.

The file imports Mathlib, the project's `Defs`, `Outside.L_lib_25639`, `Library.Machines.ComposeTime`, `Library.Helpers.PadMap` and `Library.Helpers.PadTest`; build the last three with `lake build` first. Axioms: propext, Classical.choice, Quot.sound.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026. No mathematician has reviewed it.
