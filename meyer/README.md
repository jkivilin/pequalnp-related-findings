# Meyer's collapse: EXP ⊆ P/poly ⇒ EXP ⊆ Σ₂, verified by the project's judge

**Statement** (pequalnp.com hub task 6ab293c6acf0, on the project's definitions): if every EXP language has polynomial-size circuits (`PPoly`), then every EXP language L has
- a polynomial-time relation R, and
- a polynomial p

such that x ∈ L if and only if ∃y with |y| = p(|x|) such that ∀z with |z| = p(|x|), (x, y ++ z) ∈ R.

On 2026-12-11 the hub's judge returned *proved*. [HandIn.lean](HandIn.lean) is the file it checked:
- 633 KB;
- sha256 `e36229c8f68c7ae81dce419c152b14c00f97d1d9bd9c8924334ea67f6d45a5d8`;
- imports only Mathlib, `PEqualNP.Defs.Base`, `PEqualNP.Defs.Classes` and `PEqualNP.Defs.CircuitLowerBounds`, with the needed parts of the project's merged library inlined and pruned;
- axioms: propext, Classical.choice and Quot.sound.

**Proof.** The proof is `meyer` from [../exp-in-ma](../exp-in-ma) (step 2 of EXP ⊆ MA under NEXP ⊆ P/poly):
1. The EXP decider is compiled to the project's micro-instruction machine.
2. Acceptance is equivalent to the existence of a bit oracle passing three local checks at every time and position word (`meyer_oracle`).
3. The checks are polynomial-time.
4. The real run's bits form an EXP language, so they have circuits by the hypothesis.
5. The Σ₂ verifier guesses the circuit's code and evaluates it.

The task's explicit ∃∀ form is the Σ₂ level unfolded.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the proof on 10–11 December 2026. No mathematician has reviewed it.
