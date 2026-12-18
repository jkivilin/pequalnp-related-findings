# 362: Fable review as planner (2026-12-18 15:45Z)

Read by me in lean/Lemma42.lean: Clause, fC, wordOp, polyOp, canonOrd, LocalEval, TVar, edgePos,
edgePair, vertexCl, tseitin, and the statements of lemma42, lemma42_charP, connected_of_XEquiv,
good_forces_large, lemma42_vacuous_small, one_vertex_counterexample, degree_hyps_necessary; in
lean/TseitinLocalEval.lean the statement of tseitin_local_eval. Compared with the paper's text
(side-project349_workdir/papers/arxiv_2612.22450.txt): Section 2.1 (the formula), the definition of the
violation polynomial, Definition 3.1, Proposition 3.2's statement, Section 4.2.
Checked: the three sha256 files match; the three logs end with exit 0 and have no sorryAx; no sorry,
native_decide, axiom or opaque declarations by grep; NOTES, PROGRESS and DONE do not mention a
repository. The coordinator recompiled all three files. NOT read: any proof; NOTES.md; the definitions
of Omega, Tsh and Usp (taken from the docstrings); the q = 2 file.

## LocalEval against Definition 3.1: faithful
- Property 1 (paper: "For u in U, the value of T_{i_s} ... T_{i_1} u for s <= D depends only on the set
  {i_1, ..., i_s}"). Lean setDep: for u in U and words w, w' of length at most D with the same set of
  letters, wordOp T w u = wordOp T w' u. Same statement, including words of different lengths.
- Property 2 (paper: "For every clause C of F, deg f_C <= D and f_C(T) u = 0 for all u in U", with f_C
  the violation polynomial, "the product of 1 - x_i for positive" literals and x_i for negative ones).
  Lean: fC is exactly that product; deg uses totalDegree; kill evaluates f_C at T with one fixed order
  of the factors of each monomial (canonOrd), as the paper says ("fix an order for the factors").
  polyOp_order_indep proves the paper's remark that on U every order gives the same answer.

## tseitin against Section 2.1: faithful, for a general graph
Paper: variables x_{e,a}; "for each edge e, include OR_a x_{e,a} and all (not x_{e,a} or not x_{e,a'})
for a != a'"; "for each vertex v and each tuple (a_e)_{e at v} with sum B_{v,e} a_e != beta_v, include
OR_{e at v} not x_{e,a_e}". Lean: TVar = edges x Z/q; edgePos, edgePair, vertexCl are these three kinds
(the tuple at v is given as a full edge labeling restricted to the incident edges, which yields the same
set of clauses). B is taken along an arbitrary orientation; the paper fixes one (+1 at the tail).
The paper's charge has total sum one; Lean allows any charge, and the lemma does not need it.

## Is lemma42's conclusion what Proposition 3.2 consumes? Yes, with one condition outside it
Proposition 3.2: "Suppose a CNF of width at most three has a local evaluation through degree D with
dim U >= dim V / 2", V "a nonzero finite-dimensional space over a field K of characteristic p".
- lemma42 gives a LocalEval through degree D on V = K^Omega with 0 < dim V <= 2 dim U: nonzero, finite
  dimensional, and the dimension inequality.
- lemma42_charP gives K of characteristic p (an algebraic closure of F_p, for p not dividing q). The
  paper takes a finite extension; Definition 3.1 only asks for a field of characteristic p.
- D is free in [q, L] subject to deg v <= D; the paper uses D = L.
- NOT covered, and it must be said: Proposition 3.2 is stated for width at most three. The Tseitin CNF
  here has clauses of width q (edgePos) and deg v (vertex clauses). So Proposition 3.2 as printed
  applies only for q <= 3 on graphs of maximum degree 3. For larger q or degree one needs the
  constant-width variant (project 350's Proposition 3.2', by hand).

## Findings (3) and (4): real properties of the definitions, not artefacts
(3) n >= 2. On one vertex there are no edges, the vertex clause for the empty tuple is the empty
    clause when beta != 0, its violation polynomial is 1, so U = 0, while V is one-dimensional. And
    s = 0 does satisfy (4.1) there, because the only gradients are of constants. This is a true edge
    case of the paper's statement read literally for a one-vertex graph; it is irrelevant for the
    paper's graphs and costs one hypothesis.
(4) No instance with n < 20. For a = B^T 1_v (supported on the deg v <= L edges at v), (4.1) forces
    s(c + a) - s(c) = 1_v + const, which is not constant outside fewer than one vertex when n >= 2. So
    with the threshold n/20 no labeling is good on fewer than 20 vertices. That is a consequence of
    (4.1) and (4.2) as Xiao states them, so small instances are genuinely vacuous; a non-vacuity
    example must have at least 20 vertices and enough labelings that are good, which is again the
    spectral statement.
Also real: connectivity follows from (4.1) (finding 2), so it is not an extra hypothesis of the lemma.

## What this does and does not give
Given: the by-hand claim of projects 351-352 that Lemma 4.2's proof works on every connected graph is
now a Lean theorem, and tseitin_local_eval chains it with 361: spectral hypotheses on enough labelings
imply a local evaluation of the Tseitin formula.
Not given: (a) the spectral hypotheses for any graph; (b) Proposition 3.2, which is the step from a
local evaluation to a proof-size bound and needs the proof system of Section 2.2; (c) a non-vacuous
instance. No lower bound follows from these files alone.

## Verdict
Confirmed against the plan: T1-T8 as asked; the definitions I compared are faithful to the paper's text;
no step of the paper's proof of Lemma 4.2 failed for general graphs. The statements say what DONE.md
claims, on the points I read.
