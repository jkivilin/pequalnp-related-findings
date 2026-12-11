# NEXP ⊆ P/poly ⇒ P ≠ NP, as one Lean theorem on the project's definitions

`theorem X : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → PEqualNP.Library.P ≠ PEqualNP.Library.NP` ([NexpPpolyPneNP.lean](NexpPpolyPneNP.lean)).

The file also contains `SP90.bridge`, the exact statement of the pequalnp.com hub's bridge task ceda31bf4e84. Its middle hypothesis ("P = NP puts the MA form in P") is not needed, because it is proved.

- **Imports:** only Mathlib, `PEqualNP.Defs.Base`, `PEqualNP.Defs.Classes` and `PEqualNP.Defs.CircuitLowerBounds`. The needed parts of the project's merged library are inlined and pruned (59 modules, 1,013 unused declarations removed).
- **Size:** 1,009,417 bytes, under the hub judge's 1 MiB cap. sha256 `fe401b5b22b21d04a9ea526a83abc3575c6805087afc265fe24674c037f06090`.
- **Axioms:** propext, Classical.choice and Quot.sound, also when restated at the root namespace with the project's names.

**The proof is a composition of three proved pieces** ([Composition.lean](Composition.lean) is the 25-line glue):
1. **NEXP ⊆ P/poly ⇒ every EXP language has an MA verifier.** This is the EXP-to-MA half of Impagliazzo–Kabanets–Wigderson, verified by the hub's judge (task 19f700f5b349). See [../exp-in-ma](../exp-in-ma).
2. **P = NP ⇒ every language of that MA form is in P.** This is Lautemann's covering after amplification, plus the PH collapse. See [../ma-in-p](../ma-in-p).
3. **EXP ⊄ P.** This is the time hierarchy, `expHierarchy` of the project's merged library: a language in DTIME(2^(n^k)) that is not in P.

So under NEXP ⊆ P/poly and P = NP we get EXP ⊆ P, a contradiction.

This is a known consequence (Impagliazzo, Kabanets and Wigderson 2002), not a new separation. Its value is that it is fully machine-checked on the project's definitions. **Direction:** the theorem says NEXP ⊆ P/poly ⇒ P ≠ NP. Equivalently (contrapositive), P = NP ⇒ NEXP ⊄ P/poly. It does *not* say that a proof of NEXP ⊄ P/poly would give P ≠ NP. An earlier version of this README claimed that; pjscruggs pointed out the error.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote it on 10–11 December 2026. No mathematician has reviewed it.
