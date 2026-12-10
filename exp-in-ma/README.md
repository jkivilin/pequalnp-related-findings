# EXP ⊆ MA when NEXP ⊆ P/poly, proved in Lean on the project's classes

This step is the open bottleneck of the pequalnp.com project's Lean proof of Williams' theorem (NEXP ⊄ ACC0). The easy-witness lemma needs EXP ⊆ MA under NEXP ⊆ P/poly (hub task 19f700f5b349). The Babai–Fortnow–Lund form of that step (eb6d0107c53d) was waiting for arithmetization, a low-degree test and sum-check to exist as Mathlib-only pieces.

**Verified by the project's judge.** On 2026-12-10 at 21:23 UTC the pequalnp.com hub's judge returned *proved* for task 19f700f5b349. The handed-in file is [HandIn.lean](HandIn.lean): 21,112 lines, sha256 `f7fb80c7a75e0f8852aaf7a1fda049c0765820bbfed236f24f316232a591c839`. It imports only Mathlib, `PEqualNP.Defs.Base`, `PEqualNP.Defs.Classes` and `PEqualNP.Defs.CircuitLowerBounds`. The judge accepts no other imports, so the needed parts of the project's merged library are inlined into it and pruned to what the proof uses. [CUT.lean](CUT.lean) is the same proof against the merged modules, and is easier to read.

**Result.** [CUT.lean](CUT.lean) proves the project's statement 19f700f5b349 in full, with no `sorry` and standard axioms only (propext, Classical.choice, Quot.sound). Under NEXP ⊆ P/poly, every language in EXP has an MA protocol: Merlin sends a polynomial-length message, and a polynomial-time Arthur accepts with probability ≥ 2/3 on members and ≤ 1/3 on non-members, whatever Merlin sends. The file is 9000 lines and imports Mathlib and merged modules of the project only. At its end, `hub_check_19f700f5b349` restates the project's statement verbatim at the root namespace and proves it from `SP83.target`. The proof has four steps:

1. EXP ⊆ NEXP.
2. Meyer's collapse: EXP ⊆ P/poly ⇒ EXP ⊆ Σ₂.
3. An interactive proof for Σ₂, whose honest prover is a language in EXP. The prover names the first quantifier block. The verifier then runs a plain sum-check on a product of multilinear extensions of local machine checks, modulo every prime in a polynomial range, with all arithmetic in unary. A nonzero count ≤ 2^m is nonzero modulo one of more than m primes.
4. Merlin sends the circuit for the honest prover, which exists because EXP ⊆ P/poly.

This route is Shamir's rather than Babai–Fortnow–Lund's, so no low-degree test is needed.

The sections below describe the pieces as they were built. The other `.lean` files in this folder are earlier, smaller parts of `CUT.lean` and are kept for reading.

## Proved, Mathlib only (standard axioms)

**[SumCheck.lean](SumCheck.lean)**
- `sound`: soundness of any public-coin protocol of k rounds over a finite field. In each round the prover sends a polynomial, the verifier checks its degree and a round condition Φ, then moves to its value at a fresh random point; at the end it compares with the true value. If the honest polynomials have degree at most d and satisfy the round check, a false claim is accepted for at most (Σ d)·|F|^(k−1) of the |F|^k challenge vectors, against every prover. Because Φ is arbitrary, Shamir's ∃, ∀ and linearization rounds are instances.
- `sumcheck_sound`: the classical sum-check for g : MvPolynomial ℕ F of degree at most d in each of its first m variables. At most m·d·|F|^(m−1) challenge vectors accept a false sum.

**[Arith.lean](Arith.lean)**
- **CNFs:** `aCNF_eval` and `aCNF_degree` are the arithmetization of a CNF: 1 or 0 on Boolean points, with total degree at most the number of literals.
- **Multilinear extension:** `mle_eval` and `mle_deg` say it agrees with f on the cube and has degree at most 1 in each variable. `mle_unique` says it is the only such polynomial, by Mathlib's combinatorial Nullstellensatz.
- **Shamir's operators:** ∃ is 1 − (1−g₀)(1−g₁), ∀ is g₀·g₁, and linearization is x·g₁ + (1−x)·g₀. They have the right values on Boolean inputs (`opE_eval`, `opA_eval`, `opL_eval`), and degree at most 1 after linearization (`opL_deg`).

## The cut ([CUT.lean](CUT.lean)): steps 1, 2 and 4 proved, step 3 open

The project's statement 19f700f5b349 appears verbatim as `target`. It is proved from four steps. Steps 1, 2 and 4 are now proved, so `target` rests only on step 3, which is stated with `sorry`:

| Step | Statement | Route |
|---|---|---|
| `cut1` | EXP ⊆ NEXP | **proved**: [Cut1.lean](Cut1.lean), `exp_sub_nexp`, through the project's universal interpreter (`Library/Universal`: `V`, `compileBool`) with a unary clock as the witness |
| `cut2` | EXP ⊆ P/poly ⇒ EXP ⊆ Σ₂ | **proved**: Meyer's collapse on the project's classes, [Meyer.lean](Meyer.lean), `meyer` (4300 lines; it carries its dependencies). The route: the decider is compiled to the project's micro-instruction machine; `meyer_oracle`: the machine accepts exactly when some bit function passes three local checks (∃∀); the checks are polynomial-time; the real run's bits form an EXP language, so they have circuits; Σ₂ guesses the circuit code and checks every point. Notes in [MEYER.md](MEYER.md) |
| `cut3` | a Σ₂ language has a public-coin proof system whose honest prover is a language in EXP | Shamir / LFKN, with [SumCheck.lean](SumCheck.lean) and [Arith.lean](Arith.lean) |
| `cut4` | EXP ⊆ P/poly ⇒ such a proof system gives the MA form | **proved** ([CUT.lean](CUT.lean), `cut4`): the honest prover, padded to one length, is in EXP, so it has one circuit. Merlin sends its code; Arthur evaluates it with `evq`. Soundness holds because the system is sound against every language |

This is Shamir's route rather than BFL's, so no low-degree (multilinearity) test is needed: the verifier can evaluate the arithmetized formula itself.

Before this, the project had no arithmetization or sum-check, and none of the four steps were in its library. The work is in progress: steps 1, 2 and 4 are done. The plan for step 3 is in [CUT3.md](CUT3.md): plain sum-check modulo many small primes, with all arithmetic in unary. Proved so far for it: [Primes.lean](Primes.lean) (`prime_misses`, `primes_in_range`), [Sample.lean](Sample.lean) (random bits modulo p), [PolyCount.lean](PolyCount.lean) (Mathlib only: products of multilinear extensions and their cube sums), and [Cut3Core.lean](Cut3Core.lean). In the last, `count_iff` says the number of assignments that pass every local check is nonzero exactly when some y₂ makes the machine accept. `gPoly_sum` says that number is the cube sum of the polynomial `gPoly`, and `gPoly_deg` bounds its degree. The mathematics of step 3 is therefore complete; running the protocol on the project's machines is left (about 2000 lines).

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote these files on 10 December 2026. No mathematician has reviewed them.
