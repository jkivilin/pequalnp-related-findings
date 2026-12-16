# Side project 332: DONE

Executor: Opus subagent, 2026-12-15, 15:04-19:47 UTC. Plan: PLAN.md (Fable).
Status words: "Lean" = compiled Mathlib proof; "exhaustive SAT" = complete
search over all cell patterns modulo the stated symmetry reduction, UNSAT
returned by the named solver through PySAT (python-sat 1.9.dev27), no proof
certificate, reproducible by the named script; "exact" = exact rational or
symbolic computation; "by hand" = written proof only; "sampled" = random
samples only.  Times and RSS are from /usr/bin/time -v in the logs.

## Reading of the cards

Cells: one variable w_ij or one rational constant; a variable may occupy
several cells (plan's reading; neither card text forbids it).  The no-repeat
case is reported separately (by hand, below).  "det is the zero polynomial
on S" = after setting all variables outside S to 0.  Over Q this equals
vanishing at every rational point, so the Lean star statements
"for all a b c d : Q, det = 0" are the polynomial identities.
Reduction (H12838 and Emenowicz on the threads, rechecked here): det|_S keeps
exactly the monomials of det supported in S, so the 30 conditions say: no
monomial is supported in a star; each of the 15 disjoint pairs and each of
the 10 triangles is the exact support of some monomial.

## cc43a971266e (6x6): SOLVED, a matrix exists (exact + Lean)

solutions/m6_pruned.json, all constants 1:

    w01  1   w03 w23 w13 w12
    w14  0   1   1   0   1
    w04  w13 w01 w14 w03 w34
    w24  0   1   w23 1   w14
    w02  w03 w04 w34 w23 w24
    w12  1   w02 w13 w03 w23

Why the stars vanish (structural, Frobenius-Koenig): star 1: row 4 has no
constant and no variable at point 1, so it is a zero row of the restriction;
star 2: row 2 likewise; star 3: column 0 likewise; star 0: columns 3 and 5
are nonzero only in row 1 (dependent); star 4: rows 0 and 5 are nonzero only
in column 1 (dependent).
- exact: checker.py (expansion over all 720 permutations over Q) PASS 30/30;
  verify_sympy.py (independent, sympy Berkowitz det) PASS.
- Lean: lean/M6.lean, theorem SP332.M6_spec = the five star identities
  (forall a b c d : Q, det = 0) and det != 0 at one explicit integer point
  inside each of the 25 required sets (each also as its own theorem
  M6_pair_* / M6_tri_* with the exact value).  Mathlib only, no sorry, no
  native_decide; compile 3.25 s, 2.5 GB RSS; check twin lean/M6_check.lean
  prints axioms [propext, Classical.choice, Quot.sound].
- second matrix, every variable in at most 3 cells, constants +-1:
  solutions/m6_k3_simple.json, checker + sympy PASS, Lean lean/M6b.lean
  (SP332.M6b_spec, 3.76 s, same axioms).
- how found: sc_sat.py 6 (SAT over 6x6 patterns whose five stars are
  structurally singular; 25 positive conditions at support level; models
  checked exactly), first model in 80.2 s (541 MB); K_3 variant 67.6 s.
  Constants then simplified (simplify_consts.py) and zero cells pruned
  (prune_cells.py), each step re-checked exactly.
- open: whether a 6x6 solution with every variable in at most 2 cells exists
  (class SC(6) with K_2: CaDiCaL 1.5.3 40 min, kissat 4.0.4 with and without
  lex 26 min; all stopped without answer, undecided).

## ab4fbddf2df3 (5x5)

Status: NOT SETTLED.  Partial no-go by exhaustive SAT (not Lean): the
classes SC(5) and FC(5) are empty, and in every 5x5 solution, if one exists,
no star vanishes formally: all five stars vanish only through the
particular constant values (item 3).  The remaining case (all five stars
value-dependent) gave no answer in the time available.

Exact statements proved (5x5, rational constants, repeated variables allowed):

1. (exhaustive SAT) Class SC(5) is empty: no 5x5 solution in which every star
   restriction is structurally singular (no transversal through nonzero
   constants and that star's variables).  sc_sat.py 5: UNSAT with CaDiCaL
   1.5.3 (5.0 s, 63 MB, logs/sc5.log) and kissat 4.0.4 (5.9 s, 50 MB,
   logs/sc5_kissat.log).
2. (exhaustive SAT) Class FC(5) is empty: no 5x5 solution in which every star
   restriction vanishes with the constants treated as independent
   indeterminates (one per constant cell).  n2_sat.py 5 --cegar --formal:
   UNSAT with 0 refinements, 228.7 s CaDiCaL 1.5.3 (logs/fn2_5.log, 409 MB);
   re-run with kissat 4.0.4 112.3 s, CaDiCaL 1.9.5 209.0 s, both UNSAT.
3. (exhaustive SAT) In no 5x5 solution does any star vanish formally (as in
   2): all five stars vanish only because of the particular constant values.
   Built up in steps: runs of n2_sat.py 5 --cegar --formal --gen G, where the
   stars in G may vanish by value (condition N2) and the others must vanish
   formally (FN2); each UNSAT with 0 refinements, CaDiCaL 1.5.3:
   G = {4}: 172.9 s, 453 MB (logs/gen4_5.log)    -> >= 2 value-dependent
   G = {0,2}: 243.0 s, 503 MB (logs/gen02_5.log)  -> >= 3
   G = {0,2,4}: 336.3 s, 557 MB (logs/gen024_5.log) -> >= 4
   G = {0,1,2,3}: 8203.5 s, 435 MB, kissat 4.0.4 with lex-leader breaking
   and the stronger necessary condition N2* for stars 0-3
   (logs/gen0123l_5.log)                           -> all five.
   So: no 5x5 solution has a star that vanishes formally.  Only this one
   run decided the last case; other runs of it (CaDiCaL 1.5.3 with N2 and
   with N2*, 46 and 52 min; kissat without lex, 52 min) were stopped
   without answer.
   Items 1-3 are exhaustive SAT searches over all cell patterns modulo the
   symmetry reduction below, on necessary support conditions; the encodings
   were validated against brute force on random samples (numbers below).
   They are not Lean proofs and the SAT runs produced no proof certificates.
4. (by hand) No solution of any size n <= 9 uses each variable in at most one
   cell: two edges are either a disjoint pair or lie in a common triangle,
   so some transversal uses both of their cells; hence the 10 cells are in
   10 distinct rows.
5. (exhaustive SAT, sanity) The 25 positive conditions alone are satisfiable
   at 5x5 (pos_only_sat.py, 98.1 s): the stars are what fails.

Method.  Reduction (H12838, Emenowicz): det|_S keeps exactly the monomials of
det supported in S.  Hence: no monomial with support inside a star; each
matching and triangle is the exact support of a monomial (a proper subset of
a matching or triangle lies in a star).  Necessary support conditions used:
 - positive: for each of the 25 sets T, a permutation inside the cells
   labelled K or with an edge of T, using every edge of T;
 - formal star v (FN2): every permutation inside G_v (cells K or with an edge
   at v) has a partner inside G_v with the same monomial, opposite sign and
   the same set of constant cells (otherwise the coefficient of that
   monomial times that product of constants is nonzero);
 - value-dependent star v (N2): the partner only needs the same monomial;
   N2*: the partner has opposite sign or a different set of constant cells.
   Proof of N2*: group the permutations with monomial m by their set Q of
   constant cells; the coefficient of m is sum_Q kappa(Q) c_Q with c_Q the
   signed count.  If c_Q(sigma) = 0, sigma has an opposite-sign partner in
   its group; else some other group Q' must cancel it.
Symmetry reduction (valid for every class above, all closed under row and
column permutations, transposition and relabelling the 5 points): the
witness transversal of matching {01,23} is the main diagonal, sorted as w01
cells, w23 cells, constant cells, with #w01 >= #w23 >= 1; for --gen runs the
value-dependent set is chosen invariant under (0 2)(1 3) (one star {4}, two
{0,2}, three {0,2,4}, four {0,1,2,3}), which covers every case after
relabelling.  Optional lex-leader constraints (symlex.py, --lex): P <=lex g(P)
for g = transpose, relabel (0 1), relabel (2 3) (and in-block swaps when the
diagonal cube is fixed); these keep the diagonal normalisation and map the
classes used to themselves (for G = {0,1,2,3} both relabellings fix G), so
the lex-least member of each orbit survives.  Encoding brute-force checked
on 3x3 (lexcheck.py, 3000/3000).
CEGAR (n2_sat.py --cegar): a model whose star equations in the constants are
infeasible (single nonzero term, or Groebner basis {1} over Q with
z*prod(k)-1 to force nonzero constants; sympy) gets its star-view blocked;
survivors would be checked exactly by checker.py.
Encoding validation against brute force on random patterns: N2 800/800,
N2* 800/800, FN2 600/600, positives 4000/4000 (741 positive instances),
star FC => FN2 on 1985/1985 formally vanishing random stars.

Not covered / open: the case of no formal star (all five stars vanishing
by value).  Runs without an answer (stopped, logs kept): full N2* split into
the six diagonal cubes (a,b) = #w01,#w23 on the diagonal, kissat 4.0.4:
without lex 70 min each (logs/kcube*_5.log), cube (1,1) kept to the end;
with lex 121 min each (logs/lcube*_5.log); CaDiCaL 1.5.3 cubes 40 min
(logs/cube*_5.log); full N2* in K_2 / K_3 (each variable in <= 2 / 3 cells)
64 min (logs/n2s_k2_5.log, logs/n2s_k3_5.log); plain N2 in K_2 / K_3 60 min;
cube (1,1) without lex: 150 min, own timeout (logs/kcube11_5.log).
Rank route (planner's item, open point 2): the support consequences of
rank C = 4 added to the full N2* search (rank4.py, n2_sat.py --rank4;
encoding vs brute force 2000/2000, rank4_validate.py): kissat+lex and
CaDiCaL 1.5.3, 35 min each, own timeout, no answer (logs/rank4_5.log,
logs/rank4_5_cd15.log).  The known 6x6 solutions all have rank C = 3, so
they do not exercise this case.

## e59d16c978f5 (3-colourability as a determinant): only an exploratory step

- (exhaustive, all 1024 graphs) On 5 vertices a graph is 3-colourable
  iff its missing-edge set Y is not inside any star (equivalently: it has no
  K4).  So with y = 1 - x the n = 5 case asks for det N(1_Y) = 0 for the 66
  sets Y inside a star and != 0 for the other 958: the Boolean-point version
  of ab4f/cc43.  A matrix N in y with cells 1 - x_e becomes a matrix in edge
  bits by a border: N(1 - x) = J - X with J constant of rank r = U V, and
  det [[X, U], [V, I_r]] = det(X - J) = (-1)^m det N(1 - x), size m + r.
  e59d_check.py builds this and checks all 1024 graphs exactly.
- The cc43 6x6 matrices do NOT transfer: they fail on 387 (main), 478, 383
  graphs with their constants; with generic random constants the main one
  still fails on 22 of the 958 sets (e.g. rows 2 and 4 contain only
  variables, so they become equal all-ones rows once Y holds their labels).
- Searches for a 6x6 N of class SC with the 958 conditions (e59d_sat.py,
  CEGAR on Y-views; e59d_local.py, local search) found nothing in the time
  available: best 18 failing sets (CEGAR stopped after 61 models, 43 min;
  6x6 K_2 runs likewise undecided).  Not a result; the card's 4..15 gap at
  n = 5 is unchanged by this work.

## Corrections and checks of thread claims

- R6 (despotak, symmetric zero-diagonal K5 matrix): WRONG.  Exact check:
  stars 5/5 zero, but all 10 triangles and all 15 disjoint pairs give the
  zero polynomial (logs/selftest.log).  Reason: on a triangle {i,j,k} the two
  rows of the other points are zero rows of the 5x5 matrix (the 3x3 minor is
  not the determinant); on a disjoint pair the fifth row is zero.
- R4 (H12838, [[W,1],[1^T,g]], alpha, b, g in {0,+-1}): 0 of 27 pass (exact).
- R3 (drch13, [[D+W,u],[v,0]], D invertible diagonal): 200 random exact
  samples, all fail on a star, consistent with the claimed no-go
  (logs/r3_samples.log; sampled, not a proof).
- R2 (TheLarkInn, rank C >= 3): not used; none of the results below rely on it.

## Files

All in /home/jussi/sources/pequalnp/side-project332_workdir.
- PLAN.md (planner), PROGRESS.md (timestamped log), reproduce.sh (commands).
- checker.py: exact checker (expansion over all permutations over Q, plus a
  Fraction Gaussian-elimination cross-check); --selftest covers R6, R4, a
  toy and a planted 7x7 bordered matrix.  verify_sympy.py: independent check.
- sc_sat.py: SAT search for class SC(n) (structurally singular stars).
- n2_sat.py: SAT search with the N2 / N2* / FN2 star conditions, CEGAR with
  exact Groebner side checks (alg_check.py); --gen, --cube, --lex, --maxocc.
- pos_only_sat.py: positive conditions alone.  symlex.py + lexcheck.py:
  lex-leader symmetry breaking and its brute-force test.
- validate_pos.py, test_fc_implies_fn2.py: encoding validations.
- simplify_consts.py, prune_cells.py: simplification of found matrices.
- gen_lean.py: writes the Lean files.  lean/M6.lean, lean/M6b.lean (hand-in
  style, no #print), lean/M6_check.lean, lean/M6b_check.lean (axioms).
- solutions/*.json: m6_pruned (main 6x6), m6_k3_simple (K_3 6x6), raw models.
- e59d_check.py, e59d_sat.py, e59d_local.py: the e59d experiment (above).
- rank4.py, rank4_validate.py: the rank C = 4 constraints and their test.
- r3_samples.py, sck_sat.py (constructive +-1 search, no result), planted7.json.
- logs/: one log per run, each with /usr/bin/time -v output.
- texts/ab4fbddf2df3.txt, texts/cc43a971266e.txt: post drafts (ASCII).
Tools: python3 3.14.4, sympy 1.14.0; venv: python-sat 1.9.dev27 (CaDiCaL
1.5.3 "cd15", CaDiCaL 1.9.5, kissat 4.0.4 as shipped with PySAT), sympy
1.14.0, mpmath 1.3.0; Lean toolchain v4.36.0 + Mathlib from pequalnp-proofs.

## Open points

1. ab4f, general case: 5x5 solutions in which all five stars vanish by value.  The
   full N2* search did not finish (see the ab4f section).  A smaller
   encoding could come from the route below.
2. Hand route to a NO (planner's suggestion; recorded, not attempted).
   C = constant matrix (all variables 0); det C = 0 because the empty set
   lies in a star.  If rank C = 4: adj(C) = u w^T with C u = 0, w^T C = 0,
   and the coefficient of t in det(C + t P_e) is w^T P_e u (P_e = 0/1
   indicator of the cells of edge e).  Every single edge lies in a star, so
   w^T P_e u = 0 for all ten edges.  With I = supp(w), J = supp(u): every
   variable has no cell or at least two cells in I x J; if |I| = |J| = 1 the
   cell (i,j) is the constant 0 and row i, column j of C are zero.  As SAT
   constraints: branch on (I, J) up to symmetry, add "0 or >= 2 cells per
   variable in I x J" and the zero pattern of C forced by C u = 0, w^T C = 0
   for |I|, |J| <= 2.  The first two constraints (plus the row/column
   support rule) were tried as SAT for 35 min without answer (ab4f section);
   the (I, J) branching was not done.  Second case rank C = 3 (the floor claimed by
   TheLarkInn): all first-order terms vanish; the degree-2 terms are then
   governed by 2x2 minors of the P_e against the 2-dimensional kernels.
   Not attempted.  (The known 6x6 solutions have rank C = 3 of 6.)
3. No construction family is suggested by this work: the 6x6 solutions are
   structural (zero rows, dependent lines), and SC(5) being empty says that
   this type does not fit in 5x5; a 5x5 solution would have to cancel
   numerically on all five stars (item 3).
4. cc43: a 6x6 solution in K_2 (undecided).
5. e59d: n = 5 gap 4..15 unchanged; the y = 1 - x link above is the only
   contribution.
6. R2 (rank C >= 3, TheLarkInn) was not checked or used.

Note (archive): the Lean files here carry watermarks and were recompiled after marking (exit 0, axioms unchanged); any sha256 or size above is for the unmarked files.

Note (nightly review 12-16): in ab4fbddf2df3.txt, "ran 1 to 2.5 h per part" should read "40 min to 2.5 h per part" (logs).
