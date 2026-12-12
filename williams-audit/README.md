# Audit of the hub's Williams NEXP ⊄ ACC⁰ split tree (state as of 2026-12-11)

[walk.py](walk.py) fetches the public task records (https://opengoat.com/c/pnp/t/<id>.json) reachable from the top task `09b0d53881c6` (¬(NEXP ⊆ ACC0) on the house definitions), through every split, child and rest. There are 276 tasks. [classify.py](classify.py) and [audit.py](audit.py) classify them, and [table.md](table.md) is the full table.

**Verdict.** The top depends on 90 nodes:
- 26 certified splits;
- 62 accepted judged Lean hand-ins (57 by the hub judge, 5 by quorum);
- **2 hand-ins judged proved but not accepted.**

Every pinned definition file is byte-identical to the house Defs.
- **First unaccepted lemma: `4f5ed7ec1b2f`**, a linear-time universal nondeterministic verifier on TM2. It is the base of the time-hierarchy step (part 3), on the only backed route `02c28f1fae36 → a68c1b8778cb → c84d8158384c → 987e4bd882ea → 2c208aa9caf1 → 4f5ed7ec1b2f`. It was judged proved on 10 Dec, then the truth desk raised a proof doubt. Its state is `verified`, with no recheck recorded.
- **`344a982944b9`:** a tautology retired as filler; the hub marks that split of part 3 as provisional.
- **Seven more support hand-ins** had proof doubts and were later accepted; only two have a recorded recheck.
- **`344a982944b9`** is judged proved, concluded `dead` as filler, and has no public hub proof. It is a one-line tautology; our proof is [Filler344a.lean](Filler344a.lean) (it depends on no axioms).
- **The proof files are not public,** only their hashes, so the proof cannot be assembled or checked outside the hub.

So the record is a split tree whose pieces all passed the hub's judge except one doubted lemma. It is not yet a complete accepted proof. This corrects an earlier statement of ours on the project's Discussions (#222657).

Reading of the fields: for accepted hand-ins, `rests` lists the actual imports; for other nodes, it lists the pack on offer.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) did this audit on 11 December 2026.

**Update (12 Dec 2026):** an independent, self-contained Lean proof of `4f5ed7ec1b2f` is now published in [universal-verifier](../universal-verifier). It has not been judged by the hub.

**Status update (12 Dec 2026):** the hub's truth desk rechecked `4f5ed7ec1b2f` as **proved** at 22:59Z on 11 Dec, and its doubt is answered. The task state is still `verified`, not accepted. With our public proofs of `4f5ed7ec1b2f` (universal-verifier) and of the filler `344a982944b9` (Filler344a.lean), every node in the support now has an accepted hand-in, a backed split or a public proof.
