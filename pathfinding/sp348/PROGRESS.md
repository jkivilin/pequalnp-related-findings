# Side project 348: negation-limited circuits (Fable plans and executes)
- 2026-12-17 22:14 started; reading LITREVIEW N2 and fetching Kardes arXiv 2612.00464.
- 2026-12-17 22:29 milestone 1: NOTES.md (Theorem A chain characterization, Proposition B subcube barrier, thin interpolation
  problem, refuted clique-window candidate); lean/Markov.lean compiles (SP348.decreases_lt, standard axioms);
  scripts/chain_check.py and scripts/colorcode.py ALL PASS. No improvement of Kardes's bounds.
- 2026-12-17 22:33 milestone 2: lean/MarkovConverse.lean compiles (SP348c.negComp_of_noDrops), so Markov's theorem holds both
  ways in first-NOT-gate form; NOTES.md 6a (Proposition B as a barrier statement) and 6b (placement against
  Dunne's ceilings lemma, read in Jukna's note; link to an "all deletions at once" problem). D = 2 not decided.
- 2026-12-17 22:36 milestone 3: lean/NegCircuit.lean compiles first run (SP348n.circuit_drops_lt: Markov's lower bound on the
  hub Circuit type, AND/OR/NOT gates, r NOT gates); lean/SortedInverter.lean compiles (SP348i.inv_spec).
  NOTES.md 6c, 6d (all-deletions question recorded; two searches found nothing either way).
- 2026-12-17 22:37 lean/LexChain.lean compiles (SP348l.lex_antitone: step (1) of Theorem A in sequential form).
- 2026-12-17 22:39 read the hub's NOT-gate line (NotBracket, NotProfile*, L3397-L3406, Helpers circuit_rank and decode): Markov's bound and the sorted inverter are already there as helpers; NOTES.md 6e. Added SP348n.fanInTwo_drops_lt (notCount, FanInTwo); compiles.
- 2026-12-18 00:14 probe done (n = 5 complete, n = 6 partial, stopped at the time limit); DONE.md written; texts/ ready (1,981 and 2,000 bytes).
