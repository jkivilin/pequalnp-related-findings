# Side project 345: done (2026-12-17, 16:27-17:07 EET)

Brief: PATHFINDING.md Section 7 (untouched). Files are in this directory.

- D1 `D1.md`: verbatim quotes with the sentences around them from Pich-Santhanam 2312.08163, Braun
  2609.23015 v2 (Thm 1.1, 9.1, Cor 9.2, Rem 9.3/9.4, Sec 9.1, Thm 5.7), Pang 2610.00837 v2 (Thm
  1.1, Cor 1.3, Thm 7.2, Prop 8.2, open problems), ECCC TR26-316, TR26-055. 2026 search: Xiao
  2612.22450 (AC0[p]-Frege for width-3 Tseitin-type CNFs, claimed), Conneryd 2610.40397,
  Uezato-Sonoda 2612.06123, Krajicek 2609.35927, Khaniki-Pich-Sokolov 2611.37552, others.
  Section 4 verdicts: two items wrong (Davis-Robere is a positive result, not a barrier; unary PHP
  in Res(+) is not open), one reversed (Thm 9.1 direction), one superseded (AC0[p]-Frege CNF
  bounds, if Xiao holds), interpolation item supported only by cited titles.
  Stop condition: met for Pich-Santhanam (S^1_2-provability hypotheses, EF lower bounds for
  truth-table formulas of size poly(2^n): nothing computable). Only the Res(+)/AC0[p] part is kept.
- D2 `D2.md`: hub Defs inventory; the merged library already has Braun Thm 1.1 (L-pcx-036), a CNF
  form of Thm 9.1 (L-pcx-041), Pang Cor 1.3 for CNFs (L-pcx-042), unary PHP superpolynomial.
  Missing Defs: Tseitin, AC0[p]-Frege, Frege, EF, Res(PC_r/F_p).
- D3 `D3.md`: exact separated dimension sep(k, B) for bit-PHP (n = 4, 8), Tseitin mod 2 (4 graphs),
  unary PHP (3 bases, n <= 9), Tseitin mod 3 (3 graphs). Positive control: Braun's L_k separated at
  n = 8, B = 4 (also k = 3, 4). Negative control: Tseitin sep = 0 at B = 3. All runs are full
  exact closures; the formula list is not exhaustive. Thm 9.1 is vacuous on every computable
  instance (PC degree <= 5 < 6 <= B); its bit-PHP bound first becomes positive at l = 21 and beats
  the trivial bound at l = 22 (floating point). Conjectured closed form for functional unary PHP.
- D4 `D4.md`, `lean/SP345.lean`: Thm 9.1 general form stated as a Prop; proved: clause-polynomial
  lemmas, Remark 9.4 (complementary pair; refutable => no separated space), the counting lemma and
  Cor 9.2 from Thm 9.1. `lean/SP345Tseitin.lean`: draft Tseitin def. `lean/SP345Cards.lean`: card
  statements as Props. All compile; no sorry, no native_decide; axioms propext, Classical.choice,
  Quot.sound.
- D5 `CARDS.md` (9 ranked cards with exact statements) and `texts/proposal.txt` (1986 chars,
  ASCII, labelled claims, banned-word check passed).

For the coordinator to double-check:
1. Xiao 2612.22450 (14 Dec, Codex-assisted per its own statement) and Uezato-Sonoda 2612.06123
   are unrefereed and days old.
2. Cards against the open hub board (only merged L001-L075 were checked), esp. C3 and C4.
3. Pang Prop 8.2's B = max{0, n/2 - (D - w(F_n))} was read from the page image, not text.
4. The l = 21/22 threshold for Thm 9.1 uses floating-point log-binomials (exact only l <= 9).
5. Quotes are normalized from pdftotext (ASCII math, hyphenation); spot-check against PDFs.
6. The interpolation [mem] item rests on cited titles only.
7. texts/proposal.txt has no AI-disclosure line (its first line must be "Scope: ...").
