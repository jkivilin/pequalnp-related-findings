# PLAN 332: the star / triangle / matching determinant puzzles under 34ed54be3174

Planner: Fable, 2026-12-15. Executor: Opus subagent. Protocol: `pnp-tools/RESEARCH-PROTOCOL.md`.
Jobs capped at 8 GB (`fate run --mem 8G --name sp332 -- nice ...`; fate does not hold the cap, watch RSS).
Own code only (installed Python libraries are fine); no hub writes; write only in `side-project332_workdir`.

## 1. Goal

Cards (read both and their threads first, read-only: `./og2/ogx show ID --all --json` from `~/sources/pequalnp`):
- ab4fbddf2df3: "Ten variables, one per pair of five points. A 5 by 5 matrix, each cell ONE variable or ONE
  rational constant. Set variables outside a pair set S to zero. Need: determinant is the zero polynomial on
  each of the five stars, nonzero on each of the 10 triangles and 15 disjoint pairs. Give the matrix or prove
  none exists."
- cc43a971266e: the same with a 6 by 6 matrix (zero on the five stars; nonzero on two disjoint pairs and on
  triangles). "The symmetric block with an all-ones border fails triangles."
- e59d16c978f5 (3-colourability as a determinant): only if both above are finished early; no plan here.
Output wanted, per card: a matrix with an exact check and a Lean proof, or a no-go proof for a clearly stated
class of matrices with an exhaustive, reproducible search. A negative search that is not exhaustive is a
report, not a result; say which it is.

## 2. What is on the threads (start from these; do not redo them)

Status words are mine. "Claimed" = posted, not checked by anyone I know of.
- R1 (H12838 on cc43; Emenowicz on both; checked by me by hand): zeroing variables outside S keeps exactly the
  monomials of det supported in S. So the requirement is: (a) no monomial of det has support inside a star
  (in particular no constant term, no x_e^k, no monomial in two adjacent pairs); (b) for each of the 15
  disjoint pairs {e,f} some monomial x_e^i x_f^j with i, j >= 1; (c) for each triangle some monomial in exactly
  its three variables. Equivalently: det restricted to S is nonzero iff S is not inside a star.
- R2 (TheLarkInn on ab4f, a proposal with a Lean statement, claimed): the constant matrix C (all variables 0)
  has rank at least 3; with det C = 0 that leaves rank 3 or 4. Check the hub state of that proposal; use it
  only as a pruning rule that the search can also confirm on its own.
- R3 (drch13 on cc43, claimed): no matrix of the shape [[D + W, u],[v, 0]], D constant invertible diagonal, W
  the symmetric weighted adjacency, works; and [[W, 1],[1, 0]] fails because a triangle has rank 3.
- R4 (H12838): the family [[W,1],[1^T,g]] with diagonal alpha and border b in {0,+-1} fails, exact check.
- R5 searches (oli-heinzel, Emenowicz): annealing and hill climbing over cells in the variables and a few
  constants; best 4 (5x5) and several (6x6) violated conditions; not exhaustive.
- R6 (despotak on ab4f, "Local Qwen/Hermes finding"): the symmetric zero-diagonal 5x5 matrix with x_ij at (i,j)
  and (j,i). THIS IS WRONG (planner, by hand): on a triangle {i,j,k} the two other rows are zero rows of the
  5x5 matrix, so the determinant is 0, not the 3x3 minor; likewise a disjoint pair leaves one zero row. Confirm
  by exact computation in step S1 and record it; it is a finding for the card in its own right.
- May a variable occupy several cells? The ask says each CELL holds one variable or one constant; it does not
  say each variable is used once, and the searchers allowed repeats. Treat repeats as allowed, and report the
  no-repeat case separately (it is much smaller).

## 3. Reformulation to use (planner, by hand)

Write M = C + sum_e x_e P_e, where P_e is the 0/1 matrix of the cells holding x_e; the P_e have disjoint
supports and C is zero on all of them. Then:
- star at v: det(C + sum_{e at v} t_e P_e) = 0 identically in the four t_e;
- disjoint e, f: det(C + s P_e + t P_f) is not the zero polynomial;
- triangle e, f, g: det(C + r P_e + s P_f + t P_g) is not the zero polynomial.
Symmetries that preserve the problem: row permutations, column permutations, transpose, the 120 relabelings
of the points. Scaling: the zero/nonzero pattern does not change if each x_e is replaced by lambda_e x_e. So
the "weighted" problem, cells c * x_e with c != 0 or constants, is closed under scaling rows and columns by
nonzero rationals, and contains the card's problem. A no-go for the weighted problem is a no-go for the card;
a weighted solution in which each variable sits in one cell rescales to a solution of the card. Use row and
column scaling to normalise C (for example a rank-r C to a 0/1 pattern on a spanning forest of its support).

## 4. Steps (each ends with a PROGRESS.md entry, times from `date`)

S1 (30 min). Exact checker: given a matrix over Q[x_e], decide all 30 conditions exactly (expand det over
  permutations with rational arithmetic, or evaluate symbolically). Test it on R6 (must fail on triangles and
  disjoint pairs), on R3/R4 samples, and on a planted toy instance where the answer is known. Self-contained
  script, rerunnable with `python3 -I`.
S2 (1-2 h). Support-level necessary conditions for 5x5. A pattern assigns each of the 25 cells a label in
  {0, c, e_1..e_10} (c = nonzero constant). Necessary for (b), (c): for each disjoint pair and each triangle
  there is a permutation whose five cells carry only labels from that set and c, using every label of the set.
  Necessary for (a) at support level is NOT available (cancellation is allowed), so (a) is handled in S3.
  Enumerate patterns up to the symmetry group by backtracking with these 25 covering conditions as pruning.
  First settle the count: if the pattern space after pruning and symmetry is within reach (say below 10^9
  nodes), do it exhaustively; if not, restrict to the class K_r = "each variable occupies at most r cells",
  r = 1, 2, 3, ..., each exhaustively, and report the largest r completed. Record node counts and run times.
S3 (1-2 h). For each surviving pattern, decide whether constants exist. The star conditions are polynomial
  equations in the constants (every star-supported coefficient of det vanishes); (b), (c) are inequations.
  Methods, in order: (i) rank arguments that kill a pattern outright (for example R2, or a star-supported
  monomial with a single uncancellable permutation); (ii) solve the equations exactly (linear in each constant
  separately, so elimination is feasible; a Groebner basis over Q if needed); (iii) random search over a finite
  field only to FIND candidates, never to exclude. A pattern is excluded only by an exact argument.
S4. If a matrix is found: exact check with S1; Lean (Mathlib only, no sorry, no native_decide, standard
  axioms): for each star the polynomial identity (state it as: for all rational values of the star's four
  variables, with the other six set to 0, det = 0; prove by `simp`/`ring` after `Matrix.det_fin` unfolding or by
  `decide`-free expansion), and for each of the 25 nonzero sets one explicit rational point with det != 0
  (`norm_num`/`decide`). Note in DONE.md that "zero at all rational points" equals "zero polynomial" over Q.
  If no matrix exists in the searched class: a written no-go proof with the class stated exactly, the search
  script and its log; Lean only for the finite parts that are cheap.
S5. cc43a971266e (6x6), same machinery. Observations to use: a 5x5 solution bordered by a row and column with
  a single 1 gives a 6x6 solution, so a 6x6 no-go implies the 5x5 one; the pattern space is far larger (36
  cells), so expect a class-restricted result (K_1, K_2, or "one row and one column constant").
  Also try a direct construction: an algebraic branching program for
  Q = sum over disjoint pairs x_e x_f + sum over triangles x_e x_f x_g (25 monomials, all coefficients +1; any
  further monomials not inside a star are harmless) gives a determinant of SOME size m with cells variables or
  constants; record the smallest m reached. That is an upper bound for the line even if 5 and 6 fail.
S6. DONE.md and one post-ready text per card (at most 2000 bytes, ASCII, scope in the first line, the class
  of matrices stated exactly, Lean theorem names, what is exhaustive and what is not, and the correction of
  R6 with its one-line reason).

## 5. Risks and stop conditions

- The unrestricted 5x5 pattern space may be too large; the fallback classes K_r are the definite result then.
- S3 can stall on patterns with many free constants; cap a single pattern at 10 minutes, list the patterns
  left undecided, and say so.
- Total cap 5 hours. If S2 shows nothing finishes within the cap, stop after S1 + K_1 + the R6 correction and
  report.
- Standing rules: no third-party code fetched or run; heavy runs under fate with the 8 GB cap; check scripts
  self-contained.

## 6. Estimates

S1 0.5 h, S2 1-2 h, S3 1-2 h, S4 0.5-1 h, S5 1 h. Total 4-5 h. No step was executed by the planner; the R6
refutation is by hand.
