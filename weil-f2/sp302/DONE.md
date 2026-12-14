# Side project 302: light re-proof of hub task 972ad8f4b09a

Finished 2026-12-14 21:49 (local). Nothing was posted or handed in from here.

## Result

`handin/972ad8f4b09a.lean`: one file, `import Mathlib` once, ends with
`theorem X : <statement> := top972 weilGeneral (six972 weilGeneral)`; 5,245 lines, 241,485 bytes, no `#print`
lines, no `sorry`, no `native_decide`. `bundle.py` checks that the text after `theorem X : ` is `stmt.txt`
verbatim; `stmt.txt` equals the ask payload text of the card as read at 21:43 (`card.json`).
`handin/check_axioms.lean` is the same text with `#print axioms X` appended: propext, Classical.choice, Quot.sound.

## Measurements (one run each, `/usr/bin/time -v` on lean under `fate run --mem 14G`)

| file | wall time | peak RSS |
|---|---|---|
| `handin/972ad8f4b09a.lean` (new) | 5.42 s | 7,282,396 kB |
| `handin/check_axioms.lean` | 5.51 s | 7,276,168 kB |
| a file with only `import Mathlib` | 1.08 s | 6,680,600 kB |
| the earlier hand-in (282 pass 2, 8,183 lines) | 76.64 s | 17,470,268 kB |

So the new file needs about 0.6 GB above a bare Mathlib import; the earlier one needed about 10.8 GB above it.

## What changed against the earlier file

- Kept unchanged: the 284 file (general character-sum bound, `weilGeneral`) and `Top972.lean` of 282
  (`top972 (hWeil) (hCount)`).
- Dropped: the 285 file (six-bit count through the 276 machinery).
- New: `lean/SP302/Six.lean` (554 lines), theorem `six972`: the six-bit count statement, for every D, from the
  general bound, with k0 = 2D + 24. For a nonzero mask, `a0/x + a1/(x+1) + C(s)/P` is A/B with B separable of
  degree at most 10 and A coprime to B: P' = 1 in characteristic 2, and C is coprime to P by 15 Bezout identities
  over the prime field (`gen_bezout.py` generates them into `bezout.in`). Each masked sum is at most 18 w + 11 for
  q <= w^2, and `fourier_count` of Top972 gives |64 N - q| <= 63 (18 w + 11) + 10.
- The k0 of the final statement is max(2*4 + 24, 24) = 32 (Top972 uses the count with D = 4).

## Not examined

Why the judge rejected the earlier file: only the local measurement above (17.5 GB peak, 77 s) is known here.

## Files

`stmt.txt`, `card.json`, `gen_bezout.py`, `bezout.in`, `bundle.py`, `lean/build.sh`,
`lean/SP302/{Weil284,Top,Six}.lean`, `handin/972ad8f4b09a.lean`, `handin/check_axioms.lean`.
