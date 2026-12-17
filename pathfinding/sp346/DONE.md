# Side project 346: done (2026-12-17)

Brief: PATHFINDING Section 8 (lines 5a and 1), with the coordinator's changes: hub read first, and the Zhou
add-on. Nothing was taken, claimed, said or submitted on the hub. No git, no posting. Heavy jobs ran under
`fate run --mem 8G --name sp346`.

## Hub state (D2.md)
- Merged library:
  - Gate elimination is on BinaryCircuit and AND/OR/NOT: L014, L107 (3 or 4 gates per fixing), parity
    4(n-1), SAT 5k+1 at length 4k+2, n <= s+1 on B2.
  - No oracle-gate circuits, local classes, dispersers, sparsity or tensor networks.
  - "Local" in MetaComplexity L029-L052 means local reductions, not oracle gates.
- Live board: 16 accepted gate-elimination rows under 670a7746addc. Among them:
  - the counted step 6588a6a166a8 and the blocking step 2f036e1249e1;
  - Schnorr 2n-3 d121a3174e7f and MOD4 5n <= 2s+15 abb721284c36;
  - BLUM-TOP a4c24a05ffa3, 3n - O(log n), existential family;
  - the GHKK-type ceilings 03c759b5421e and 6de27dd13513.

  Open: the Blum and Stockmeyer subtrees and the Mishra-Santhanam d=1 audit under 15b1ddde8fdd. Searches for
  magnification, locality and disperser returned 0 rows.
- Found in a second search round: 5da8682d08d2, an open lead question under 2e45c5225a30 on whether the step
  algebrizes. Its thread (dubovikmaster 8 Dec, first; then 16-17 Dec ranzevor, Kevinxiehk, ArasBacho, TheLarkInn adopted) already shows that
  fan-in >= 3 oracle gates absorb fixings. So our fan-in-3 Lean counterexample (C1) is not new.

## Localization verdict (D3.md)
**No.** The hub's gate elimination fails already at fan-in 3.
- Failing step: the absorption claim of 6588a6a166a8 / 472f43e621d0, "each such gate becomes a copy, a
  negation or a constant". It holds only for fan-in-2 readers.
- [Lean] One MOD 2 gate of fan-in 3; no restriction of one input has a 0-gate circuit. The same fact is
  already on the hub, in the thread of 5da8682d08d2.
- [computed, n <= 12] Fan-in-3 chains give MOD3 and MOD4 in 2n-5 gates (below 2n-3) and parity in
  ceil((n-1)/2).
- [Lean] The n = 5 MOD3 case: 5 gates.
- Not a route to line 1:
  - [Lean] Sparse targets are constant on large subcubes, so the affine-disperser bounds are vacuous on them.
  - [cited] Magnification needs N^(1+eps).
  - [cited] GHKK caps the excluded forms at a constant times n.

## Quoted (D1.md; 127 quotes, each with the sentence before and after, checked by compute/quotecheck.py)
- Mishra-Santhanam TR26-260. Revision 1 is the 4n - O(log n) version; the original report is 3.5n. Covered:
  - Theorem 1.1 (B2, a function in P, affine dispersers via Li);
  - Theorem 4.1, Lemma 4.2, Remark 4.3;
  - Sec. 1.5 on oracle gates;
  - the AI disclosure.
- GHKK:
  - the abstract;
  - the B2 definition;
  - Schnorr's fan-in-2 step;
  - the MAJ3 "five gates" sentence, Theorem 1, Corollary 4, Lemma 4 and Corollary 6;
  - Sec. 5's scope.
- Best bounds: B2 4n - O(log n) (MS r1); U2 5n - o(n) (Iwama-Morizumi), tight for mixed functions
  (Amano-Tarui).
- CJW Theorems 1.1 and 3.4. MMW Theorems 1.3 and 1.4.
- Atserias-Mueller:
  - Theorem 9;
  - Theorem 11, which concludes P != NP^(parity P), not P != NP;
  - the locality passage.
- CHOPRS: the barrier, "not every technique", Definition 62, Proposition 63.
- Zhou arXiv 2611.38525, Sec. 7.3: Theorem 1.16, the model, Lemmas 7.15 and 7.16, the imported (49), and the
  one-line proof of Theorem 7.17.
  - Sec. 7.3 is a correct reduction from (49).
  - (49) comes from an unrefereed OpenAI manuscript that was not read.
  - (49) is in effect a superlinear lower bound for B2 circuits with parity-summed auxiliary inputs.
  - It does not bear on the gate-elimination barrier or on the locality verdict.

## Computed (D4.md)
- Exact B2 sizes by SAT with own encoding (compute/b2exact.py), validated against a brute force
  (compute/brute.c) and a second solver.
- Exhaustive = every smaller size refuted.
  - n = 3: brute force.
  - n = 4: brute force up to 4, then SAT with two solvers.
  - n = 5: SAT only, and only where the table says exact.
- No UNSAT certificate was produced.
- C(MAJ3) = 4, not GHKK's 5.
- g1st: GHKK's 11-gate circuit is verified. Every restriction is exact: 5 at b = 0 and 6 at b = 1.
- n = 5 (E-SAT, one solver unless noted; --first01 used at the last refuted size for the symmetric ones):
  - exactly 9: MOD3_1, MOD4_0, MOD4_1, MOD4_2, MOD4_3, MAJ5 (MAJ5 circuit re-evaluated independently; its
    s = 8 refutation re-run with Kissat without rule (d) and with Glucose 4, see D4).
  - brackets: MOD3_0, MOD3_2, THR2 in [9, 10]; g1st in [9, 11] (8 refuted by Kissat; 9 and 10 open after
    5400-6000 s runs with CaDiCaL and Kissat). The 11 is GHKK's circuit, proved in Lean (`g1st_le_11`).
  - All above the hub floors (Schnorr 2n-3 = 7; MOD4 s >= 5). The n = 5 -> 4 constant substitutions remove
    only 2-4 gates (D4).

## Lean
- lean/SP346.lean (sha256 ebdcc8076e68...): `step_needs_fanin_two`, `sparse_const_subcube`.
- lean/Cards.lean (sha256 07d747d340e5...): `mod3_fanin3_n5`, `g1st_le_11` (GHKK's circuit),
  `g1st_one_stable` (GHKK's stability property, by `decide`) and `maj3_le_4`. It also holds the card
  statements of C3, C4 and C6 as `Prop` definitions (type-checked).
- lean/Gadget.lean (sha256 0fb4d0dd1bea...): `c4` / `gadget`, the MAJ3 gadget with constant 4 (card C4).
- lean/Maj5.lean (sha256 0b7dc010e898...): `maj5_le_9`, the 9-gate MAJ5 circuit from D4.
- All four files are compiled with `lake env lean` against the merged library. They use no sorry and no
  native_decide; the axioms are propext, Classical.choice and Quot.sound.

## Cards (CARDS.md)
Five proposed:
- C2 SPARSE-CONST-SUBCUBE (proof ready): under 670a7746addc, linked from da3fc8edc664.
- C3 LOCAL-BINARY-CIRCUIT + MOD3 at fan-in 3 (n = 5 instance proved): a child of 5da8682d08d2, or under
  670a7746addc. Optional.
- C4 GHKK-MAJ3-GADGET-4 (proof ready): under 670a7746addc, by 03c759b5421e and 6de27dd13513.
- C5 GHKK-G1ST-SIZE: next to C4.
- C6 CIRCUIT-TO-NETWORK (Zhou Lemma 7.15, volume <= 16(s + N + 1)): under 670a7746addc.

C1 GE-COUNT-NEEDS-FANIN-2 is kept as a ready proof but not proposed, because 5da8682d08d2 covers it.

Post-ready text: texts/proposal.txt (checked by compute/checktext.py).

## For the coordinator to double-check
- MS r1 is unrefereed and AI-elicited (their Sec. 1.6).
- The cslib-frontier "4n <= cost + 9d" status is from our own earlier audit (statements only); it was not
  re-read here.
- The hub's OG.S... proof blobs were not read, only the card asks.
- The "0 rows" result for magnification and locality rests on `ogx board --search` with those words.
- SAT UNSATs are complete searches but not certificates. The symmetry-breaking soundness argument is by
  hand and was validated only for n <= 4.
- Quotes are pdftotext text, matched up to whitespace, accents and dropped glyphs.
- PATHFINDING 5a says "4n is the limit of the potential-function form (GHKK)". GHKK (ECCC rev. 1) state 5
  (MAJ3) and 11 + alpha (g1st). With our C(MAJ3) = 4, their argument gives 4 for plain gate counting with
  1-substitutions. MS's own 4 is Remark 4.3, about their potential. Worth rewording; the JCSS version of
  GHKK was not checked.
- Zhou's (49) is the whole content of Theorem 1.16. Treat it as a claim.
- The n = 5 exact values were not compared with published tables (e.g. Knuth, TAOCP 7.1.2). C(MAJ5) = 9 rests
  on an explicit 9-gate circuit (checked) and SAT refutations of 8 gates; if a published table says 10 for
  the median of five, the circuit in D4 settles the upper side.
- `--first01` (first gate reads x0, x1) is sound only for symmetric f; the n = 5 symmetric lower bounds use
  it at the last refuted size. The argument is in the b2exact.py docstring and was checked on n <= 4.
