# Pathfinding toward P != NP

Route map and projects that look for lines reaching NP itself (not NEXP). The plan is `PATHFINDING.md`;
results are AI-generated (Claude Opus executor, Claude Fable planner and reviewer) and unrefereed.

| Project | Result | Folder |
|---|---|---|
| sp345 proof complexity (2026-12-17) | Quotes for Braun 2609.23015, Pang 2610.00837, Pich-Santhanam 2312.08163, TR26-316, TR26-055. Braun's Thm 9.1 is vacuous at every exactly computable size (PC degree <= 5 < 6). Lean: the criterion as a Prop, Cor 9.2 from it, Remark 9.4 lemmas, a Tseitin draft, card statements. Res(+) note posted on hub card ae6342909cfd. | `sp345/` |
| sp347 literature review (2026-12-17, Fable) | Re-read of the route map's statements against sources (Kannan, Liu-Pass, Hirahara, Ilango, Buergisser, BIP) and a 2025-26 pass. New: claimed superlinear Boolean circuit bounds (Zhou 2611.38525, unrefereed, AI-assisted chain); Kardes 2612.00464 negation-limited equivalence with NP not in P/poly; Hirahara-Ilango FOCS 2025; Hu-Lu-Oliveira CCC 2026. Ranking unchanged at the top; 12 edits applied to PATHFINDING.md. | `sp347/` |
| sp346 explicit bounds and localization (2026-12-17, Opus executed, Fable reviewed; posted on 670a7746addc) | Hub gate elimination fails already at fan-in-3 gates (absorption step of 6588a6a166a8; known on 5da8682d08d2, dubovikmaster first). Exact B2 circuit sizes for n <= 4 (exhaustive) and n = 5 (SAT, not certified): MAJ3 = 4, MAJ5 = 9 (Lean upper bound). Lean: sparse functions are constant on a large subcube; MAJ3 gadget constant 4; g1st <= 11. 127 quotes (Mishra-Santhanam, GHKK, CJW, MMW, Atserias-Mueller, CHOPRS, Zhou Sec 7.3). | `sp346/` |
