# 332: planner's review (Fable, 2026-12-15 21:46 local)

Read: DONE.md lines 1-115, both draft texts, PROGRESS.md, lean/M6.lean (definition line, the five star theorems,
the M6_spec statement), solver lines of the logs for items 1-3, and both card threads in full for the two
newest authors. Rerun by me: one own script (exact permutation expansion over Q, written for this review) on
solutions/m6_pruned.json and solutions/m6_k3_simple.json. Not rerun: any SAT search. Not recompiled: Lean.

## cc43a971266e (6x6): correct
- My script: m6_pruned 342 monomials, 0 star violations, 15/15 disjoint pairs, 10/10 triangles; m6_k3_simple
  576 monomials, 0, 15/15, 10/10.
- The five structural reasons in the text checked by hand against the matrix; the occurrence counts too
  (w03, w23 four times; the others 2 or 3).
- M6_spec: argument order w01 w02 w03 w04 w12 w13 w14 w23 w24 w34; the five star statements set exactly the
  other six variables to 0; 25 nonzero points follow. Matches the text.

## ab4fbddf2df3 (5x5): not settled, text corrected
- (a) labels: items 1-3 are SAT results without proof certificates. Item 3's last case rests on ONE kissat
  run with symmetry-breaking clauses (8204 s); cases 1-3 on one CaDiCaL 1.5.3 run each. The text now says so.
- The symmetry argument for "WLOG {4}, {0,2}, {0,2,4}, {0,1,2,3}" is sound: relabeling is free for the choice
  of the set, and the normalisation that swaps the roles of w01 and w23 needs the set invariant under
  (0 2)(1 3), which all four are.
- (b) the wrong symmetric matrix: ChihweiLHBird posted the same correction on the card at 17:59Z today (zero
  row; also with any diagonal). The text now credits that post and only adds that our exact check agrees.
- (c) direction: every item is "no solution in class X"; none says a 5x5 matrix does not exist.

## Thread facts the drafts missed
- ChihweiLHBird, cc43, 18:59Z: "no 6x6 matrix found; size 7 works". Our 6x6 improves that; the text says so.
- The homogeneity posts are sauronsoul-bit's first replies of 12-13 (22:13Z, 22:14Z), not new ones. One
  sentence in each text answers them.

## Rule point for the coordinator
- The workdir has a venv with python-sat 1.9.dev27 (bundled CaDiCaL, kissat, glucose) and sympy 1.14.0. My
  plan said "installed Python libraries are fine; no third-party code fetched or run". If the executor
  installed these from the network during the run, that is third-party code fetched and run without the
  user's explicit yes, and the user should be told. I did not run anything from the venv.

## DONE.md
- No error found in the parts read. One addition suggested: name the solver and "single run" on each line of
  item 3, as the text now does.
