# SP371 done: experiment E1 on thin interpolation at D = 2

Start 2026-12-19 10:46:21 UTC, end 2026-12-19 13:23:58 UTC (PROGRESS.md; times from date). Planner and executor: Fable.
EVERYTHING HERE IS SUGGESTIVE ONLY: n <= 7, circuits of at most about 10 gates, almost all at
weight 2, in a model with free threshold inputs. No theorem, no Lean.

## What was done
Exact SAT sizes (AND/OR, fan-in two) of a monotone function on two adjacent weight slices
with thresholds as free inputs, against its exact sizes on each slice alone. Two models:
model 1 (thresholds of x and of x with one variable removed) is E1 as described in 369;
model 2 (also two variables removed, with slice baselines in the same model) was added
during the run, because the extreme case of model 1 is exactly such a threshold. That is a
change from the plan and is said here and in NOTES 1.

## Results [computed] (NOTES.md section 3 and 6)
excess = glued size - (sum of the two slice sizes), same model; only instances with all six
sizes exact are counted.
  G5  all 34 graphs on 5 vertices          : model 1 max 2, model 2 max 0
  G6  all 156 graphs on 6 vertices         : model 1 max 5, model 2 max 1
  G6m 312 non-shadow variants, n = 6       : model 1 max 4, model 2 max 1
  G7x 162 graphs, n = 7, <= 6 or >= 15 edges: model 1 max 1, model 2 max 0
  G7mx 30 exact of 42 run, n = 7 non-shadow: model 1 max 1, model 2 max 0
  h6  36 exact of 40, 3-uniform, n = 6, a=3: model 1 max 1, model 2 max 0
In model 2 the glued size never exceeds the sum of the slices by more than 1 in 730 exact
instances. In model 1 the excess grows on one family (the complete graph on n-2 of the n
vertices: 2 at n = 5, 5 at n = 6), because the glued function is a threshold on n-2 variables
that model 1 does not provide.

## Reading [by hand]
- Nothing in the data suggests a gluing cost that grows with n once the thresholds with two
  variables removed are free; nothing in the data can establish that it does not, at these
  sizes.
- "Free up to thresholds" depends on which thresholds; for width D the natural set has about
  n^D members, the n^D of Kardes's Lemma 5.1 in another place.
- No general gluing construction was found; gluing needs a monotone separator of A from the
  points below the zeros of B (NOTES 4), the thin-interpolation problem again.
- Candidate statement for a proof attempt, from the data only: for graphs (a = 2) in model 2,
  glued size <= sum of the slice sizes + O(1).

## Settings
PySAT, CaDiCaL 1.9.5 ("cadical195"), default options, timer interrupt. Caps: 300 s per size
(n = 5, 6); 120 s and sizes <= 10 (n = 7); 60 s and sizes <= 9 (h6). SAT answers decoded and
re-evaluated; UNSAT is a complete search, not a checked certificate. Two encodings (pair
selectors for n <= 6, lean for n = 7 and h6); 60 instances x 6 sizes cross-checked, 0
mismatches. fate run --mem 8G / 12G --name sp371, 6 or 12 processes, nice.

## Deviations and incidents
- Model 2 added (above).
- The full n = 7 graph family (1044) was not finished: stopped after 143 graphs; the n = 7
  rows are sparse and dense graphs only, a biased sample.
- G7mx stopped with 30 of 49 exact after 30 minutes without a completion.
- h7 (3-uniform, n = 7) not run.
- I edited glue.py and run.sh while the first batch was running; that batch showed no error
  afterwards, was model 1 only, and is superseded (its h6 files are in probe/out_model1_h6).
- The K_{n-2} family for n = 7, 8 (probe/extra) was started outside fate as one nice process
  with the lean encoding (tens of MB); it was still running when this file was written.

## Files
PROGRESS.md, NOTES.md, DONE.md; probe/glue.py (tool), graphs.py, jobs.py, jobs_*.txt,
run.sh, table.py, check_lean.py, out/ (results, one JSON per instance, with the circuits),
out_G7_first/, out_model1_h6/, extra/, test*/; logs/.

## After the review (2026-12-19): corrections; they supersede the text above where they differ
The reviewer reproduced 48 values on 8 instances with an independent encoding and another
solver, and confirmed encodings and tables. Fixes:
1. Constant slices. In 245 of the 730 counted instances one slice is constant (A empty or the
   whole slice, or B empty or the whole slice); there "glued <= other slice + 1" holds by
   construction. Exact / constant / remaining: G5 34/15/19, G6 156/39/117, G6m 312/118/194,
   G7x 162/52/110, G7mx 30/21/9, h6 36/0/36; total 730/245/485. On the 485 the maxima are
   unchanged (model 2: at most 1). Their larger model-2 slice has at most 8 gates, mostly 3-5
   (sizes 0..8: 5, 22, 60, 153, 129, 82, 27, 6, 1 instances).
2. Only the two slices are checked. A band must also be 0 below and 1 above, which can cost
   0 to 2 more gates (e.g. G6_0122m1: two-slice size 3, band size 4). All sizes are
   two-slice sizes.
3. Plan change, not listed before: 369 described E1 with the general size C*(f) over all
   monotone f as the baseline. 371 uses the sum of the two slice sizes, on graph families
   (and one 3-uniform family).
4. Stale lines: the K_{n-2} follow-up now runs under fate (scope fate-job-sp371b, 4G); the
   model-1 family has excess 2 at n = 5 and 5 at n = 6, n = 7 pending; h6 is finished.
5. Counts: G7mx had 49 jobs, 42 result files, 30 with all six sizes exact, 12 partial. The
   total 730 includes h6 (36); 694 is without it. Not in the totals: the first 143 exact
   graphs of the stopped full n = 7 run (probe/out_G7_first, cap 300 s): model 1 max 1,
   model 2 max 1 (G7_0093: La2 = 4, Lb2 = 2, B2 = 7), against 0 in the reported n = 7 rows.
6. Withdrawn: the sentence in NOTES section 4 that at a = 2 the separator M can be built from
   the two-variable-removed thresholds. I did not verify it.

- Update (later the same day): the K_{n-2} follow-up finished for n = 7 (glued 10, exact; model 2: 0) and was stopped for n = 8 without a result; see NOTES section 7.
