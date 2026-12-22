# SP409 progress (Lean: sp406 Theorem 1)
All times UTC, 2026-12-22 (to about a minute; start and end read from the clock).
- 04:30: read sp406/sp401 notes and sp402/tools/glue5.py. Design: points = `Finset (Fin n)`, thresholds by
  `card`, inputs `Inp n` (U/R/V carry `j < l`), circuits as straight-line programs (`Circ ι`, a gate adds the
  wire `none : Option ι`).
- 04:33: first full draft compiled at the first try (Circ model: lower bound, upper bound, IsLeast);
  axioms propext, Classical.choice, Quot.sound.
- 04:36: added a second, gate-list model (`Dag`) with the same three theorems; the counting argument is now
  the model-free `lower_bound_of_read_set`. Compiles.
- 04:38: added the sp401 table of input values as lemmas (`P_pair` ... `V_triple`), `exists_separating_input`,
  `Inp.eq_R_of_sep`, and a k = 5, n = 25 instance (`9 ≤ c.size`). Compiles, no warnings.
- 04:41: negative test (a false theorem appended to a copy) fails the build with exit 1, so the build script
  reports errors. Final build clean; NOTES.md written.
