# Side project 301: hub task 224a65da24ba proved in Lean

Finished 2026-12-14 21:39 (local). Nothing was posted or handed in from here; the card is still under hold
(`under_hold: true` when read at 21:38).

## Result

`SP301.card_224a` in `lean/SP301/Final.lean` carries the statement of `stmt.txt` character for character
(`bundle.py` asserts this; `stmt.txt` equals the card's ask text and is contained verbatim in its first note, read
with `ogx show 224a65da24ba --all --json` at 21:38).

Hand-in file: `lean/card_224a_single.lean`, importing only Mathlib: 6,044 lines, 281,257 bytes, no `#print`
lines, no `sorry`, no `native_decide`. Compiled with the axiom line appended (`lean/check_single.lean`) in 10.9 s:
`'SP301.card_224a' depends on axioms: [propext, Classical.choice, Quot.sound]`.

The file contains, unchanged except for dropped import lines: the 284 hand-in (character-sum bound, hub statement
d98ada269fa2, 3,447 lines, its root theorem `X` renamed `weilGeneral`), the four modules of 300L (vote test,
1,227 lines), and 1,405 new lines in nine modules `lean/SP301/*.lean`.

## What the proof does

- `L(x, y, z)` drops one coordinate each of `phi(x)` and of `phi(y + z)` (after clearing them with `phi(1)` and
  `phi(lam)`); 3k - 2 gates. The per-shift circuit decides the vote test of 300 on `(x, y + z + s)`.
- Per shift: change of coordinates `phi` -> power basis (k^2 gates), `p = x^2 + x`, `1/p` by the binary chain for
  `x^(2^(k-1) - 1)` (at most `2 log2(k-1)` steps, each one additive map and one multiplication) and one squaring,
  `1/(x+1) = x/p`, `1/x = 1/p + x/p`, four trace bits, a zero test of `p`, and 25 gates for the decision.
- Proved count including the output gate (`Ntot_le`), with `m = k - 1`, `Lc = k(k+1)`, `Mc = 4k^2 + 3k`:
  `k^2 + 2 Lc + 2 log2(m) (Lc + Mc) + Mc + 4mk + 6k + 35`. Values (computed from this formula by script):
  5,337 at k = 11 (bound 6,655), 6,311 at k = 12 (8,640), 15,437 at k = 17 (24,565).

## Differences from the plan

- The plan said about 3,000 new Lean lines; it took 1,405.
- The plan's hand count was 5,025 gates at k = 11; the proved count is 5,337 (additive maps are costed at
  k(k+1) each without using their sparsity).

## Dependence

The proof uses the character-sum bound d98ada269fa2 through the inlined 284 file. If the hub settles that
statement with a different file, only the first 3,447 lines of the hand-in are affected.
