# SP383 closing note

2026-12-20 15:33:31 UTC, Fable (AI model). Reviewed by another AI model (Opus) in two rounds. A reading
project on catalytic computing, tree evaluation and the square-root-space simulation of
time. Nothing here is a step toward P != NP.

1. The chain [cited]: catalytic space (Buhrman et al. 2014); Cook-Mertz: tree evaluation in
   space O(d b + h log(d b)), i.e. O(log n log log n); Williams 2025: TIME[t] is contained
   in SPACE[sqrt(t log t)] for multitape Turing machines, hence SPACE[s] is not in
   TIME[s^(2-eps)]. No extension to general random-access machines.
2. What P != PSPACE would need: the simulation down to t^eps space for every eps, i.e.
   recursion; blocked because each node must compute a low-degree extension of a block,
   not merely simulate it (Williams, Section 5).
3. Follow-ups: catalytic tree evaluation with logarithmic free space (Henzinger-Pyne-
   Ragavan 2026); as an unrefereed AI-produced CLAIM, one-tape time T in T^(2/5) polylog
   space (OpenAI, Sept 2026), which by its own text gives no new multitape exponent.
4. Links to our targets: Cook-Mertz show KRW implies L not in NC1; catalytic logspace
   contains TC1 and lies in ZPP. Nothing reaches P versus NP.
5. Barriers: the "non-relativizing" remark is the usual oracle-tape artefact shared by all
   earlier time-in-space simulations; my first notes overstated it, and with that the
   rank-1 rationale of the 382 scan is weaker than I wrote there.
6. Checked artefact: lean/CookMertzCore.lean (226 lines, sha256 2b238a58380a0951...; exit 0, standard
   axioms): Cook-Mertz Proposition 3.3, Corollary 3.4, Lemmas 4.3 and 4.4, the index-shift
   bridge, and the clean-computation bookkeeping per fixed input. Not new mathematics.
7. Research target recorded, not attempted: Williams's Hypothesis 3.7 at b = sqrt(t),
   which would remove the sqrt(log t) factor only.
Not read: proofs in any of the papers; Henzinger-Pyne-Ragavan Section 5.2; the body of
the OpenAI manuscript beyond its main theorem.
Files: NOTES.md, CLOSING.md, PROGRESS.md, lean/, papers/.
Note: lean/CookMertzCore.lean is the watermarked copy (sha in lean/SHA256SUMS); NOTES/CLOSING cite the workdir file's sha 2b238a58380a0951.
