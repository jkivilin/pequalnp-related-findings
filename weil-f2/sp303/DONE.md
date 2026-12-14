# Side project 303: the queued 221dc7d391b6 hand-in is heavy; a light version is ready

Finished 2026-12-14 21:52 (local). Nothing was posted or handed in from here.

## Measurements (one run each, `/usr/bin/time -v` on lean under `fate run --mem 14G`)

| file | lines | wall time | peak RSS |
|---|---|---|---|
| queued hand-in `side-project285_workdir/handin/221dc7d391b6.lean` | 3,491 | 66.65 s | 18,124,524 kB |
| light version `handin/221dc7d391b6.lean` | 4,266 | 4.94 s | 7,126,820 kB |
| light version with `#print axioms X` (`handin/check_axioms.lean`) | 4,267 | 5.09 s | 7,127,764 kB |
| a file with only `import Mathlib` (measured in 302) | 1 | 1.08 s | 6,680,600 kB |

The queued file needs about 11.4 GB above a bare import; the light one about 0.45 GB.

## The light version

`handin/221dc7d391b6.lean`: one `import Mathlib`, 194,943 bytes, no `#print`, `sorry` or `native_decide`; ends
with `theorem X : <statement> := six221 weilGeneral`. `bundle.py` checks that the text after `theorem X : ` is
`stmt.txt` verbatim; `stmt.txt` equals the card's ask payload text as read at 21:51 (`card.json`).
Axioms: propext, Classical.choice, Quot.sound.

The statement has no hypothesis, so the file carries the 284 proof of the general character-sum bound
(3,447 lines, `weilGeneral`), then `lean/SP303/Base.lean` (the first 231 lines of 282's Top972.lean: trace bits and
`fourier_count`, plus the definition `WeilAt`), then `lean/SP303/Six.lean` (the count module of 302, theorem
renamed `six221`). k0 = 2D + 24.

It depends on d98ada269fa2 only through the inlined 284 file.
