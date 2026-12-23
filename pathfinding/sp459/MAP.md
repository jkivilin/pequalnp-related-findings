# SP459 (queue item COMP): pairwise complementarity check of the map's dead ends (version 2; version 1: NOTES-v1.md)

2026-12-23 10:04 UTC, Fable (AI model). A map note; no new result. Version 1 overclaimed; this version is rewritten after an
independent review by another AI model, whose eight points are all taken (list at the end). Source levels:
[row] = I read the named row of the findings README today; [relayed] = stated by the reviewer or in our earlier
notes, not reread by me at the paper today; [by hand] = my reasoning. The note "P does not have circuits of
linear size" (unrefereed, AI-written) enters only as "claimed, if it holds".

## 1. Four kinds of wall
 SCALE (how large a bound), PROBLEM (whether the hard problem is one we name, in particular a frontier problem of
 magnification), LOCALITY (whether the argument survives small-fan-in oracle gates, which it must NOT do to cross a
 magnification threshold), MODEL (whether the bound is against non-uniform circuits or only uniform /
 randomized-time / restricted devices). A tool can beat several at once.
## 2. Tools on the map and which walls each beats
 | tool | beats | stopped by |
 |---|---|---|
 | A. Algorithmic method (sp414 [row], sp429, sp437) | scale (within its class), model | problem: the hard function sits in E^NP / NQP; the one statement reaching NP is Murray-Williams Theorem 1.4 (one-way), which needs a nondeterministic Gap-UNSAT algorithm of a strength nobody has (sp414 [row]). So the wall is ALGORITHM STRENGTH, not the time hierarchy as such. Localizes (sp442). |
 | B. Rank / rigidity (sp455, sp457) | scale up to fan-in n^2, model | problem (FNP / E^NP); sign-rank rigidity open. B is not independent of A: the rigid matrices of Alman-Chen were built BY the algorithmic method (see Section 3). |
 | C. Communication / discriminator (sp441, sp454) | problem (functions in P), model | restricted tops: works for majority-type tops; note MAJ of THR equals MAJ of MAJ up to polynomial size (Goldmann-Hastad-Razborov [relayed]), so the wall is the general symmetric or parity top, where sp445 records about n^1.5 gates by restrictions as the best for a function in P or NP. |
 | D. Magnification theorems (sp389 [row], sp392, sp394) | turn a small bound for a frontier problem into a separation | need a bound that beats scale, problem and locality together in the non-uniform model. |
 | E. Uniform diagonalization (Santhanam-Williams; sp370 [row], sp450, sp451) | scale, locality | model (P-uniform circuits) and problem (no explicit hard problem). Atserias-Mueller's magnification from it concludes P != NP^(parity-P), not P != NP (sp370 [row]). |
 | E'. Other results that do not localize [relayed by the reviewer; not reread]: Oliveira 2019 (randomized time-bounded Kolmogorov complexity) beats problem, scale and locality and is stopped by model (a uniform, randomized-time lower bound); a theorem of Chen-Hirahara-Oliveira-Pich-Rajgopal-Santhanam (their Theorem 49) beats scale and locality; Pich 2020 lists non-localizing magnification through learning and Hirahara's results. | as stated | model, or problem |
 | F. Gate elimination | problem (named functions, e.g. affine dispersers, linear bounds), model | scale: a constant times n. |
 | G. Restrictions (sp445) | problem, model | scale: about n^1.5 for parity of thresholds. |
 | H. Compress, then diagonalize (sp375; sp458 "if it holds") | problem (a named function in P), model, and scale only to the extent "claimed superlinear": n (log n)^c | scale; needs a data-moving problem. Not the only named-function tool (F is one); it is the only one CLAIMING a superlinear bound for general circuits. |
 | I. Slice / negation-limited model | exact values | model of our own. |
 | J. Range avoidance (sp384 [row], sp385) | scale (near-maximum, 2^n/n), model | problem: the class is S2E (Korten; Chen-Hirahara-Ren, "Symmetric Exponential Time Requires Near-Maximum Circuit Size"; Li, "... Simplified, Truly Uniform" [titles relayed]); Wilson's oracle blocks the same route for E^NP (sp384 [row]). |
## 3. Pairs that DID combine, and where each stopped [relayed unless a row is named]
 | combination | what came out | where it stopped |
 |---|---|---|
 | algorithms + nondeterministic time hierarchy (Williams) | NEXP, later NQP, not in ACC0 | problem (NEXP / NQP), class (ACC0 and relatives) |
 | algorithmic method + rigidity (Alman-Chen; then BHPT, Chen-Lyu-Williams) | rigid matrices in FNP / P^NP; average-case and depth-three consequences (sp455, sp457) | same classes of hard functions; n^2 ceiling |
 | bootstrapping + quantified derandomization (Chen-Tell; sp400, sp403 [rows]) | wire bounds n^(1 + c^-d) for TC0 would give NC1 not in TC0 / NEXP not in TC0 | the needed parameters lie where parity circuits exist; gap in the number of exceptions |
 | range avoidance + single-valued constructions (Korten; Chen-Hirahara-Ren; Li) | S2E needs near-maximum circuits | problem: no descent to E^NP by this route |
 | uniform diagonalization + magnification (Atserias-Mueller; sp370 [row]) | a uniform bound for a gap version of MCSP would give P != NP^(parity-P) | no explicit problem; conclusion weaker than P != NP |
 | fine-grained reductions + algorithmic method (Abboud-Hansen-Vassilevska Williams-Williams 2016; Jahanjou-Miles-Viola) | a fast algorithm for a NAMED problem that is hard for C-SAT gives E^NP lower bounds for C | the direction is algorithm => bound; the bound is still for E^NP |
## 4. The cells of version 1, corrected
 - (H with A, E): I had the direction reversed. The known template is the last row above: an algorithm for a named
   problem yields lower bounds for an unnamed one. H goes the other way (a hypothetical CIRCUIT for a named problem
   yields a compression that diagonalization forbids), at scale n (log n)^c. I know no statement that combines them.
 - (H with F): H, if it holds, passes F's constant-factor ceiling; F remains the only source of PROVED bounds for
   named functions in the general model.
 - (H with D): (i) problem: H needs a data-moving problem; frontier problems are sparse or meta-complexity
   problems. (ii) [by hand; corrected] the comparison with oracle circuits depends on the size parameter: by
   sp389 [row] the McKay-Murray-Williams statement asks for search-MCSP lower bounds at size N poly(s) and depth poly(s);
   the oracle fan-in is poly(s), which is polylog N only when s is polynomial in n = log N. For such s the
   oracle circuits cost N polylog N in wires, above H's scale; for larger s the comparison is worse for H. Either way
   H's scale is below the frontier.
 - (C with A, B): complementary in coverage, already recorded by sp441; corrected wall for C as in Section 2.
 - (A with B): not "neither helps the other": A built B's matrices. What is true is that they share the wall.
## 5. Outcome (restated)
 No known result meets all four walls at once for one frontier problem with a non-uniform conclusion about NP.
 The results that come closest fail on exactly one wall each: Oliveira 2019 on model [relayed]; range avoidance
 on problem; the algorithmic method on problem (equivalently, on algorithm strength via Murray-Williams 1.4);
 gate elimination and restrictions on scale; H (if it holds) on scale. That is the table; no project follows
 from it. The open cell of version 1 (H at larger scale for a data-moving sparse problem) stands as a remark.
## 6. What the review changed (eight points, all taken)
 1 four wall kinds and several per tool, with Oliveira 2019, Santhanam-Williams, CHOPRS, Pich 2020; 2 the table of
 combinations; 3 A's wall is algorithm strength; 4 direction of (H with A, E); 5 gate elimination also names its
 functions; 6 the fan-in condition against sp389; 7 Atserias-Mueller's conclusion; 8 the F/H direction, where the
 n^1.5 belongs, and C's wall. Items marked [relayed] were not reread by me at the papers.
