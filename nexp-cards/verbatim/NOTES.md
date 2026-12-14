# The author's own Lean statements on five cards, proved verbatim (project 268, round 10)

Written 2026-12-14 03:03. Files: `verb/out/*.lean` (import Mathlib; no sorry, no native_decide, no axiom).
Each was compiled separately with `#print axioms` on the named theorem: propext, Classical.choice, Quot.sound in all
five. A script confirmed that every definition and statement paragraph of the author's origin proposal occurs in the
file (whitespace-normalised). Helper lemmas of mine are in namespace SP268V. Nothing posted by me.

| card | theorem (his name) | file | compile |
|---|---|---|---|
| 4c343f9fd7f0 | `trigger_packing` | trigger_packing_4c343f9fd7f0.lean | third attempt (a Mathlib lemma name; a shadowed hypothesis) |
| 2ea9fdff6492 | `sharp_exit` (with his `step`, `reach`) | sharp_exit_2ea9fdff6492.lean | first |
| 7620bf258ea6 | `FewExceptions.fewExceptions` (with his `pool`) | fewExceptions_7620bf258ea6.lean | first |
| 21348faccb25 | unnamed ∀-statement, as `theorem X` | charge_21348faccb25.lean | first |
| 9f68797bed6f | `truePath` (with his `hits`, `count`, `answer`, `ext`, `lastBit`) | truePath_9f68797bed6f.lean | first |

## Notes per statement

- **trigger_packing.** The map (S, e) ↦ Σ_S a + e is injective on F × E, so |F|·|E| ≤ |U|. If two pairs collide and
  S ≠ S', cancel S ∩ S' and take the largest index i of the symmetric difference; then a_i equals
  (Σ over the other side) + e' − ((Σ over the rest of its own side) + e), which `blocked` forbids: fewer than h terms
  subtracted, at most h added, all earlier, both shifts in E. If S = S' then e = e'.
  **This corrects my finding on the card.** I had answered from the plain-language question and read the forbidden
  shifts as single elements of E; his statement has two shifts e, f ∈ E, i.e. differences in E − E. My
  "counterexample" (the integers, E = {0, 1}, h = 1, x = (5, 4)) violates his `blocked` (5 + 0 − (0 + 1) = 4), so it is
  not a counterexample, and the "missing condition" I named is already in his hypothesis. His statement is true as
  written.
- **sharp_exit.** |reach (i+1)| + |pins i| ≥ |reach i| + 1 (without pins the successors are A and A + 1, at least
  |A| + 1 sites; a pin removes at most one), and reach stays non-empty by `ok`. If no site of reach (t+1) had parity b,
  every site of reach t would carry a pin at time t. Summing gives at least t + 1 pins, against `budget`. This is the
  argument of my earlier hand answer, now on his definitions.
- **fewExceptions.** S = the steps where the pool loses at least a 1/B fraction. The count is my earlier lemma
  (`c7620bf258ea6.lean`, here `SP268V.count_lemma`: log of the pool size drops by at least 1/B at such a step), applied
  to s_i = |pool i|; pool 0 is everything and every pool contains the realizable predictor. The hypothesis
  `[DecidableEq W]` is not used. Note: the fresh namespace is my choice of name (`FewExceptions`); he asks for one
  without naming it.
- **21348faccb25.** Same proof as my earlier file, restated with his order of variables and 2^b·2^r.
- **truePath.** Two sets holding more than half of R meet. For p i = false: if the test set had more than half, then
  so has the passing set, `decode` gives a majority pair (a, d), a common z has prefix a with ext a p i, so p i = true.
  The last bit is the same with a = p forcing d = b. The true cases use the honest message. `[Nonempty R]` is not used.
  His definitions sit at the root namespace (`ext`, `count`, ...); that compiled without a clash here.

## What went wrong in the triage (mine)

I read the plain-language question of each card and its thread, but not the exact Lean statement in the origin
proposal (`notes[0]` of the card file) on these five. A scan of all 59 card files for Lean statements in the origin
notes finds six cards with a named theorem: these four plus 442ce7acca94 (`interpolation_misses`), which I had
proved verbatim in round 2, and 21348faccb25 with an unnamed statement. So the miss is these five and no more.
Consequences: one wrong finding (4c343f9fd7f0, above); two Lean files that proved my reformulation instead of his
statement (7620bf258ea6, 21348faccb25; both reformulations are correct and are reused here as lemmas); one hand
answer without Lean (2ea9fdff6492, correct); 9f68797bed6f was not attempted.

## reward_5cfe17ebbb6e (2026-12-14)

pjscruggs's statement `reward` (drift bound, proposal d21f3207be7b) is proved verbatim with a step-function certificate on 34 cells of width 1/32. The certificate gives 0.37177 against the required 0.363; a numerical dynamic programme (dp.py) puts the adversary's optimum near 0.4306, not proved. This covers the drift lemma only, not the card's question about arbitrary schedules. sha256 `7c526f4fbf2c86abd0cf03faf174de2d639efa761409b3589fb434b42119dd8e`.

## cover_c5426dc2713a (2026-12-14)

pjscruggs's thread statement `cover` (card c5426dc2713a) is proved verbatim by double counting over (3j+2)-subsets. The proof gives 3|S| ≤ |U| + 6j + 4, stronger than the stated |U| + 8(j+1)^2. The card's main question is not addressed.
