# Upward padding: P = NP implies NEXP ⊆ EXP

**`SP75.nexp_sub_exp`.** If P = NP then NEXP ⊆ EXP, on the pequalnp.com project's classes (P, NP from Defs/Base; EXP, NEXP from Defs/Classes, NEXP by exponential-length verifiers).

The proof is Book's (1974) padding. For L in NEXP with relation R and exponent k, the padded language L′, of words gpad k x = 2^m ones, a separator, then the pair of x and n^k ones, is in NP (`padded`). Under P = NP it is in P. Padding and then deciding runs within 2^(n^K) + K steps (`total_bound`, from the project's merged `expPad_time` and `comp_time`). Reusable pieces: `nCapPow`, min(2^e, cap) in the project's polynomial-time Words calculus; `poly_bound`; `final_bound`.

Not here: EXP ⊆ NEXP in the project's verifier form, which needs a clocked simulation of an exponential-time machine as a polynomial-time relation. So the full EXP = NEXP is not stated.

The file imports Mathlib and the project's `Defs.Classes`, `Outside.L_lib_25639`, `Library.Machines.ExpPad` and `Library.Machines.ComposeTime`. In a clone of [pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs), build those modules (`lake build PEqualNP.Library.Machines.ComposeTime PEqualNP.Library.Machines.ExpPad`), then run `lake env lean` on [Pad.lean](Pad.lean) from its `lean` folder.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, for a library question of the pequalnp.com project. No mathematician has reviewed it.
