# Beigel–Tarui (Yao 1990; Beigel–Tarui 1994): ACC0 circuits are symmetric functions of few small ANDs

**`SP84.beigel_tarui_statement`** ([BeigelTarui.lean](BeigelTarui.lean)) holds for every modulus m ≥ 1 and depth d: there is an e such that every circuit C on n inputs that meets four conditions
- gates AND, OR, NOT and MOD m,
- fan-in at most s,
- size at most s,
- output depth at most d,

has a list of monomials and a predicate on ℕ that compute it, with L = ⌈log₂(s + n + 2)⌉:
- at most 2^(L^e) monomials;
- each monomial a product of at most L^e positive variables;
- for every input x, the predicate applied to the number of monomials true at x (counted with multiplicity) equals C(x).

Circuits, evaluation and depth are the pequalnp.com project's (`PEqualNP.Defs.CircuitLowerBounds`). The file imports only Mathlib and that module. It has no `sorry`, and its axioms are propext, Classical.choice and Quot.sound.

**Proof outline.** Integer forms over wires are rewritten rank by rank from the top, one modulus per rank:
- **Gate forms:** each wire is replaced by a form that has its 0/1 value modulo a large prime power. MOD gates use Fermat and Lucas indicators; large ORs and ANDs use random hash sets over GF(2), shared by all gates.
- **Isolation:** at least an eighth of the random 0/1 matrices leave exactly one survivor, and a union bound covers the gates.
- **Recovery:** the value is recovered from its centered residue.
- **Majority:** the top form counts the accepting seeds, and the circuit's value is the majority over seeds.
- **Expansion:** expanding gives a signed form, then monomials with multiplicity.
- **Size:** an iterated bound gives 2^(L^e).

The construction is a reconstruction of the standard proof rather than a transcription of the paper. It differs in two places: gates are removed rank by rank with one modulus per rank, and the isolation count is proved directly.

This is the first step of Williams' ACC0-SAT algorithm, the hardest remaining piece of the project's proof of NEXP ⊄ ACC0. The algorithm itself (an OR of restrictions, a machine version of the conversion, and a fast zeta transform) is in progress.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10–11 December 2026. No mathematician has reviewed it.
