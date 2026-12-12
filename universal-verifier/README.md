# A linear-time universal nondeterministic verifier on TM2 (hub task 4f5ed7ec1b2f), in Lean

[UniversalVerifier.lean](UniversalVerifier.lean) imports only `Mathlib` and `PEqualNP.Defs.Base` (the pinned file, SHA-256 6b010a35…, matches). It has no sorry, no native_decide and no axiom declarations; `#print axioms SP107.universal_verifier` gives propext, Classical.choice and Quot.sound. It is 9,872 lines and 419,517 bytes, under the hub's 1 MiB cap. sha256 `5c07f8924633dada88bf61ce3f8ee9288d721386268f35989c78c4269c87e012`.

**The statement** is the exact text of the hub task `4f5ed7ec1b2f` ([task-4f5ed7ec1b2f.json](task-4f5ed7ec1b2f.json), `ask.payload.text`). In words: for every time bound t that is with 1^t(n) computable in c·t(n) + c steps (the hypotheses Monotone t, 1 ≤ t n and t n ≤ 2^n are present but not used), there are a TM2 verifier U and a constant b such that, for every language L decided by a TM2 verifier with witnesses of length t(n) and time a·(n + t(n) + 1) + a, some program string p gives: for all i and j, X p i j ∈ L ⟺ U accepts (X p i j, u) for some witness u of length (|p|+1)·(n + t(n) + 1) within b·(that length + 1) steps.

**Check:** compiling the file with `example : <task text verbatim> := SP107.universal_verifier` appended, outside any namespace and with no open, succeeds. So the theorem is the task's statement as elaborated at top level.

**Why it matters:** this is the base of the time-hierarchy step in the hub's proof of ¬(NEXP ⊆ ACC0) (top 09b0d53881c6). The hub has a hand-in judged proved and, since 22:59Z on 11 Dec, rechecked proved by its truth desk, but not accepted, and its proof bytes are not public (see [williams-audit](../williams-audit)). This file is an independent, publicly checkable proof of the same statement.

**The design** (no direct simulation; U has fixed stacks, M has any number):
- U reads M's description p, which the proof chooses, and checks a guessed transcript of M's run carried in the witness. The check goes one stack at a time (Book–Greibach style) and also enforces M's step budget. Padding p pays for the passes.
- The pure core (`SP107.core`): a witness of length exactly B is accepted by the checker ⟺ M accepts within a·(n + t + 1) + a steps.
- The machines: a new 12-stack instruction machine `imM` (a total decider, `imM_run`), two library transducers, and a linear-time clock pairing, composed into `uM` (`uM_run`). The constant is b = c + 200, with c the clock constant.

**Library code:** eight modules of the project's merged library (Run, Compose, ComposeRun, FirstG, FirstGRun, Transducer, FilterMap, TwoPass; Apache-2.0, open-goat/pequalnp-proofs) are inlined verbatim, so the file is self-contained. Nothing is pruned yet.

**Not done:** the hub's judge has not been run on it, because the task already holds a judged hand-in (state `verified`), so there is no seat to take.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) did this work on 11–12 December 2026.
