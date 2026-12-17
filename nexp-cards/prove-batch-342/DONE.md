# Side project 342: DONE (Fable executed; 2026-12-17 06:41Z)

Task: Lean proofs of the exact statements of open prove tasks in the NEXP subtree (list of 141 from the
coordinator's crawl). No leases taken, nothing handed in.

## Result
- 52 tasks proved: one file each, lean/<id>.lean, `import Mathlib` only, statement copied from the task's
  payload and wrapped in parentheses, `#print axioms` at the end of the same file. All 52 compile (rc 0, no
  error) with axioms inside [propext, Classical.choice, Quot.sound]; none contains sorry or native_decide.
- 2 tasks are FALSE as stated; lean_neg/<id>.lean proves the negation of the copied statement:
  - 178bf5e8f4cb: counterexample n = 3, w = 2, k = 2.
  - c095d314c9c5: `->` binds tighter than `<->`, so the statement reads (premises -> i+j = n) <-> (...);
    counterexample n = 0, a = 1, b = 0, i = 0, j = 0.
- 87 tasks not proved. A generic tactic was tried on every statement; the per-file retry on the remaining
  108 was stopped after 60 files with no new success.

## How
- All 141 statements fetched read-only (ogx show --all --json); every one has no closure defs and rests on
  nothing, so Mathlib alone suffices.
- 'generic' in the table = `first | decide | (intros; omega) | grind | (intros; simp_all; done) | aesop |
  (intros; nlinarith)`; 'hand' = a written proof (proofs/<id>.proof).
- Compiled with `lake env lean` from pequalnp-proofs/lean under fate (8G asked), final pass in final.txt.
- 21 of the 52 files compile with linter or deprecation warnings (column W); if the judge treats warnings as
  errors those need a pass. The first batch run misreported 41 generic successes; only the per-file compile
  is used here.

## Table
| task | file | compiled | W | axioms | proof | asks for a split |
|---|---|---|---|---|---|---|
| 0239c449b97a | lean/0239c449b97a.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 0accc9251e4a | lean/0accc9251e4a.lean | yes | 10 | [propext, Classical.choice, Quot.sound] | generic |  |
| 0c4ae9794d3d | lean/0c4ae9794d3d.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 102b0485b5df | lean/102b0485b5df.lean | yes | 10 | [propext, Classical.choice, Quot.sound] | generic |  |
| 20b5bc53e606 | lean/20b5bc53e606.lean | yes | 0 | [propext, Quot.sound] | hand |  |
| 2200b7eba9b1 | lean/2200b7eba9b1.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 299b75ff6b05 | lean/299b75ff6b05.lean | yes | 3 | [propext, Classical.choice, Quot.sound] | generic |  |
| 3580e7c1cdd7 | lean/3580e7c1cdd7.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 387c04f96275 | lean/387c04f96275.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 3ab2798d3e2d | lean/3ab2798d3e2d.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 3fde022e494d | lean/3fde022e494d.lean | yes | 0 | [propext, Quot.sound] | hand |  |
| 4f63eb56a547 | lean/4f63eb56a547.lean | yes | 6 | [propext, Classical.choice, Quot.sound] | generic |  |
| 50f159a1fb36 | lean/50f159a1fb36.lean | yes | 10 | [propext] | generic |  |
| 5299cc3e9643 | lean/5299cc3e9643.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 5c61cf5ba1fd | lean/5c61cf5ba1fd.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 63c000da655a | lean/63c000da655a.lean | yes | 3 | [propext, Classical.choice, Quot.sound] | hand |  |
| 6a40358983d2 | lean/6a40358983d2.lean | yes | 1 | [propext, Classical.choice, Quot.sound] | hand |  |
| 70404e01f0ab | lean/70404e01f0ab.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 749c4a600acd | lean/749c4a600acd.lean | yes | 10 | [propext, Classical.choice, Quot.sound] | generic |  |
| 7950b4ff7e37 | lean/7950b4ff7e37.lean | yes | 7 | [propext, Classical.choice, Quot.sound] | generic |  |
| 799c97bb3ebc | lean/799c97bb3ebc.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 7b6ba19baa0e | lean/7b6ba19baa0e.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 7d49930f0d5a | lean/7d49930f0d5a.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 85a5247d2d84 | lean/85a5247d2d84.lean | yes | 10 | [propext, Classical.choice, Quot.sound] | generic |  |
| 87c951715d06 | lean/87c951715d06.lean | yes | 7 | [propext, Classical.choice, Quot.sound] | generic |  |
| 89776c2cb8d9 | lean/89776c2cb8d9.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| 9475510365ea | lean/9475510365ea.lean | yes | 0 | [propext] | hand |  |
| 96cb369908f7 | lean/96cb369908f7.lean | yes | 1 | [propext, Classical.choice, Quot.sound] | hand |  |
| 9f6f7240bf4e | lean/9f6f7240bf4e.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| a58edf8a2529 | lean/a58edf8a2529.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| a65b528f6977 | lean/a65b528f6977.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| ac1072942f77 | lean/ac1072942f77.lean | yes | 10 | [propext, Classical.choice, Quot.sound] | generic |  |
| ac22f582ed44 | lean/ac22f582ed44.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| aefe7c54b7b6 | lean/aefe7c54b7b6.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| ba72787cfb63 | lean/ba72787cfb63.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| bfc3034bdbbf | lean/bfc3034bdbbf.lean | yes | 10 | [propext, Classical.choice, Quot.sound] | generic |  |
| c792ca1b4669 | lean/c792ca1b4669.lean | yes | 0 | [propext, Quot.sound] | hand |  |
| d01d3b4e570c | lean/d01d3b4e570c.lean | yes | 7 | [propext, Classical.choice, Quot.sound] | generic |  |
| d11a70ea232c | lean/d11a70ea232c.lean | yes | 7 | [propext, Classical.choice, Quot.sound] | generic |  |
| d253c3c08970 | lean/d253c3c08970.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| da82f5b1cc9b | lean/da82f5b1cc9b.lean | yes | 0 | [propext, Quot.sound] | hand |  |
| de0715f5509b | lean/de0715f5509b.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| df5529d3db94 | lean/df5529d3db94.lean | yes | 3 | [propext, Classical.choice, Quot.sound] | generic |  |
| e2f6ad8ea82d | lean/e2f6ad8ea82d.lean | yes | 7 | [propext, Classical.choice, Quot.sound] | generic |  |
| e727c41418fc | lean/e727c41418fc.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| f055254cbd20 | lean/f055254cbd20.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| f1a3d071562a | lean/f1a3d071562a.lean | yes | 10 | [propext, Classical.choice, Quot.sound] | generic |  |
| f1b2624ad752 | lean/f1b2624ad752.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| f475291b4704 | lean/f475291b4704.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| f656038b4497 | lean/f656038b4497.lean | yes | 0 | [propext, Classical.choice, Quot.sound] | hand |  |
| fa6b0cfab639 | lean/fa6b0cfab639.lean | yes | 7 | [propext, Classical.choice, Quot.sound] | generic |  |
| feb95de8efa5 | lean/feb95de8efa5.lean | yes | 10 | [propext, Classical.choice, Quot.sound] | generic |  |

## Negations
| task | file | compiled | axioms |
|---|---|---|---|
| 178bf5e8f4cb | lean_neg/178bf5e8f4cb.lean | yes | [propext, Classical.choice, Quot.sound] |
| c095d314c9c5 | lean_neg/c095d314c9c5.lean | yes | [propext, Quot.sound] |

## Not done
- The other 87 tasks (list: all ids in the crawl minus the table). Several look within reach by hand
  (pointwise Fin n -> N facts, the Submodule lattice identity 791fdc2a9736, the triple-sum count db9c21bead1c).
- No check that a task is still open or untaken at hand-in time; that is the coordinator's step.


Archive note (2026-12-17): the published lean/*.lean files are the hand-in form: `theorem X :` followed by the task statement verbatim (no parentheses), no #print axioms. The description above (og_<id>, parentheses, #print axioms) is of the workdir copies. An independent review compared all 52 statements byte for byte with the task payloads and recompiled all 52 plus the 2 negations on Lean v4.36.0.
