# sp277 DONE: semantic structural decomposition front (78bdd03348b7 and relatives)

Finished 2026-12-14 about 18:40Z. Statements and proofs: `THEORY.md`. Log: `PROGRESS.md`.
Nothing was posted, no hub or git action was taken. Third-party code: none run.

Short answer to the brief. (b) holds in a precise form: recovering the hidden substitution from an
arbitrary gate list is at least as hard as unique-SAT search, with time and advice preserved
(T1). (a) holds only where the structure is visible or accepted points are available: recovery from
accepted points is polynomial (T3), and the visible case is extended from "the n forms up to mixing"
to "any quadric gates whose closure reaches the ideal" (T4). Evaluation-only procedures are ruled
out unconditionally (T2). (P) exactly as budgeted on the card (2^n steps, n advice bits) is neither
proved nor refuted; the remaining gap is described under "What is open".

## Results, ranked by strength

1. **T1, hardness reduction (proved; Lean core; gate lists tested).**
   For a circuit D on n bits with exactly one accepting input w, the gate list
   E_D(x,y,z) = [x=0 and z=0] or [x!=0 and D((z + x∘y)/x)] (division in GF(2^n)), of size
   |D| + O(n^3), computes C_A for A(x,y,z) = (x, y, z + x*w); any valid (L,T') gives w in poly time.
   Direction: (P) solver in time t with a advice bits => unique-SAT search in time t + poly(n) with
   a advice bits. Hence: no polynomial-time recovery for every gate list unless NP = RP; inside the
   2^n budget a solver saves the factor |D| over exhaustive search. Limit: n advice bits spent on a
   single gate list can hold w, so the reduction binds only when advice is shared (as in the game,
   n bits for about n+2 circuits) or time is below 2^n. Side results: labels are trivial on this
   family, so recovery asks more than classification (T1.2); "computes some C_A" is coNP-hard (T1.3).
   Files: `lean/Sp277Embed.lean`, `scripts/embed.py`, `artifacts/E_D_n3.json`.

2. **T2, evaluation-only lower bound (proved by hand; counting step in Lean; exact numerics).**
   A procedure that uses the gate list only through evaluations, with n advice bits depending on A,
   fails for some A if it makes at most n*2^n/2 evaluations (all n >= 2). This is an (N) answer
   for that class and any family of gate lists; it says nothing about procedures reading the wiring.
   Files: `lean/Sp277Fiber.lean`, `scripts/bbound.py`.

3. **T3, recovery from accepted points and exact ambiguity (proved; finite facts in Lean; tested).**
   The quadrics vanishing on S_A form a 3n-dimensional space; from it (L,T') follows in
   deterministic polynomial time (polar forms -> matrices X with X^T M = M X are the block scalars
   -> blocks -> per-block points). So: randomized O(n^2 2^n) evaluations (tight with T2 up to
   O(n)); (P) in FP^NP; stabilizer of the graph = S_3 wr S_n, which answers the Walsh-bias note on
   the card (the signed extreme characters determine the coordinates up to that group; finding them
   is the expensive part). Files: `lean/Sp277Block.lean`, `scripts/recover.py`.

4. **T4, AND over arbitrary quadric gates (partly proved, rest numerics).**
   Proved: if the span W of the gates contains the n forms, degree-3 closure gives the full ideal
   space and recovery, certified. Numerics: n=2 all 307 valid W fine at degree 3; n=3 has a 5-gate
   instance defeating degree-3 closure and the block-scalar test (degree 4 works); n=6,8,10 have
   instances where degree 4 gains nothing and degree 5 works; no instance needing degree 6 and none
   defeating both degree-5 closure and the direct block-scalar test was found; no degree bound is
   proved. Files: `scripts/closure.py, quadgates.py, xl*.py, tsys.py, combined.py, quad_e2e.py`,
   `artifacts/quad_n3.json, quad_n6.json`.

5. **Transfers.** 01127185f516: wider K1 component (T4), coNP-hardness of the semantic K1, the
   family E_D as a named candidate for H with the caveat that it does not cover all remaining
   cases, a smallest failing instance for a stated procedure. e3ff69199c03: E_D defeats, conditionally,
   every rewrite schedule that ends in a readable normal form; it does not defeat classifiers.
   68e508f7b504: the game needs labels only; aiming at full normal forms costs unique-SAT search.

## What is open (precise)
- (P) within exactly 2^n steps and n shared advice bits, for procedures that read the wiring:
  equivalent in difficulty to saving a polynomial factor over exhaustive unique-SAT search with
  shared advice; no implication to circuit lower bounds follows from T1 (Williams' theorem needs
  superpolynomial savings; cited from memory).
- Explicit poly(n) 2^n hitting sets for all S_A (would give deterministic recovery in poly(n) 2^n).
- AND of quadric gates: bounded closure degree, or another polynomial procedure, or hardness.
- An unconditional (N) for a wiring-reading rewrite class: not obtained.

## Honesty notes
- Hand proofs: T1(c) decoding, T2 transcript counting, T3(a),(b), T4(a),(b). Lean: T1(a) and decode,
  the GL fiber count, all single-block facts. Scripts: everything marked [T] in THEORY.md.
- T4(c) and the closure-degree data are numerics on sampled instances; sampling is biased to large W
  for n >= 6.
- Literature: two 2026 arXiv/ECCC searches found nothing matching. T1 is simple and may be folklore
  in the obfuscation literature (nearest notion: subspace-hiding obfuscation; only a secondary
  summary was read). Valiant-Vazirani, Shoup, Williams, Kayal, Wilson, Ivanyos-Qiao are cited from
  memory. ETH/SETH are not used.

## Ready-to-post texts (`texts/`, bytes by wc -c, all <= 2000, screened words absent)
- `finding_78bdd_A.txt` (1842): T1 for 78bdd03348b7.
- `finding_78bdd_B.txt` (1962): T2 + T3 + reply to the Walsh-bias note, for 78bdd03348b7.
- `finding_01127.txt` (1931): T4 + semantic-K1 limit + candidate H, for 01127185f516.
- `finding_e3ff.txt` (1719): conditional defeating family, for e3ff69199c03.
- `proposal_fiber.txt` (1366): extends 78bdd03348b7; Lean task for the full evaluation bound.
- `proposal_closure.txt` (1636): extends 01127185f516; closure-degree question (A)/(B)/(C).
- `proposal_hitting.txt` (1436): extends 78bdd03348b7; explicit hitting sets.

## Reproduce
    cd scripts
    python3 recover.py 7          # T3, n = 1..7
    python3 embed.py 6            # T1 gate lists, exhaustive check n = 2..6
    python3 bbound.py             # T2 exact bound, n <= 40
    python3 closure.py 2; python3 combined.py 4 200000 4 9 1; python3 xlfast.py 6 5 4 1 7
    python3 make_artifacts.py; python3 quad_e2e.py
    cd ~/sources/pequalnp/pequalnp-proofs/lean && for f in Embed Block Fiber; do \
      fate run --mem 10G --name sp277 -- $HOME/.elan/bin/lake env lean \
      ~/sources/pequalnp/side-project277_workdir/lean/Sp277$f.lean; done
Lean sha256: Block a7171fdf..., Embed 52d9d52e..., Fiber f166bfd6... (full values: `sha256sum lean/*.lean`).
No sorry, no native_decide; axioms propext, Classical.choice, Quot.sound only.
