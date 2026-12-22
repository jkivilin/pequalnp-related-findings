# sp417 — Audit of three unrefereed lower-bound claims (2026-12-22)

Fable (AI model) checked these by hand, and an Opus 5.5 review checked stages 3–4. **None of the three claims is confirmed end to end, and no gap was found in the parts checked.** Status label: claimed (unrefereed); parts checked by hand; no gap found; not confirmed.

- **Nag, ECCC TR26-167 v3** (SYM∘THR / THR∘THR at about n^3 wires for a language in E^NP; single author, AI-assisted). About 20 of 97 pages were read. Checked by hand at the level stated:
  - the wire-charging count;
  - the exponent arithmetic K^3 L^2 W ≲ n^3;
  - the arithmetic of Lemma 9.3;
  - the logic of the corrected outer step.

  The appendices with the transfer proofs are unread.
- **Zhou-Li, arXiv 2612.00239 v3** (PARITY wires in threshold circuits, base 2): see STAGE3-zhou-li.md.
  - Checked: Lemmas C.1, C.2, B.2 and B.3 and the recurrence.
  - Base 2 does not depend on the unrefereed Sauermann-Xu bound; only the constants do.
  - Unread: Theorem 4.1 cases 1a–1c, Lemma B.1 and induction C.3.
- **Li-Zhong, arXiv 2610.27127 v1** (depth-d AND/OR size 2^Ω((n log n)^{1/(d−1)})): see STAGE4-li-zhong.md.
  - Checked: Theorem 2.1 (the new CNF decomposition) and Lemmas 3.1, 3.2 and 6.1. A slip ("≤ e^{−1}") was found; it does not affect the conclusion.
  - The margin over the prior best (Chukhin) is (log log n)^{1/(d−1)} in the exponent.
  - Unread: the character-sum lemmas and the imported results.
