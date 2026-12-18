# 361: plan (Fable, 2026-12-18 16:23). From Theorem B to its corollaries, in Lean

Executor: Opus xhigh. No time or size cap: prove first, and report the measured time (start and end from
date, in PROGRESS.md and DONE.md). Lean only, Mathlib only; no third-party code. No sorry, no
native_decide, no axiom declarations; #print axioms for every main theorem (expected: propext,
Classical.choice, Quot.sound). Work in side-project361_workdir/lean/, never in the hub tree or in
side-project360_workdir. Compile from ~/sources/pequalnp/pequalnp-proofs/lean with
  fate run --mem 10G --name sp361 -- nice $HOME/.elan/bin/lake env lean FILE
Write NOTES.md (definitions next to the by-hand text), PROGRESS.md, DONE.md. Post nothing.

## What exists (read before writing anything)
Project 360 formalized the decoder theorems of projects 351/352. Read, in this order:
- side-project360_workdir/DONE.md: every statement, the findings, the table of constant differences,
  the list "Not done in 360".
- side-project352_workdir/THEOREMS.md: the by-hand source. Sections 2.4 (Corollary B1), 2.5
  (Proposition B', a sketch), 3 (Corollaries A and C, conditional on Xiao arXiv 2612.22450).
- side-project360_workdir/lean/DecoderQ.lean (3,187 lines, namespace SP360C, with SP360P, SP360H inside):
  q >= 3. Key names: QLab, Anti, phaseAdj, suppQ, endsQ, addL, gaugeQ, LGoodQ, phaseDecoder,
  phaseDecoder_equivariant, Spectral, alphaOf, gaussMeasure, probB, unifAngle, eOf, GoodEvent,
  good_of_events, prob_bound, theoremB_final, theoremB_smallball, theoremB_uniform, complex_tail,
  small_ball_lin, arc_bound, CodeSet_card.
- side-project360_workdir/lean/DecoderQ2.lean (1,068 lines, namespace SP360): q = 2. Key names:
  Labeling, signedAdj, supp, addLab, gauge, LGood, eqDecoder, eqDecoder_equivariant, theoremA_cond,
  theoremA_eqDecoder.
The 360 files are not in a lake package, so they cannot be imported. Start each new file as a COPY of
the 360 file it extends (keep the copy unchanged above a clearly marked line, and say so in the header),
and add the new material below. Check that the copy still compiles before adding anything.

## What the theorems say, in one paragraph (for an executor who has not seen 360)
G is a graph on n vertices; a labeling c gives each edge a value in Z/q. A(c) is the Hermitian matrix
with zeta^(c_e) on the edges. A decoder s maps labelings to vertex labels modulo constants; c is "L-good"
for s if s(c + a) - s(c) is constant outside n/20 vertices for every perturbation a on at most L edges
(Xiao's (4.2)); s is equivariant if s(c + B^T g) = s(c) + g up to a constant (Xiao's (4.1)). Theorem A
(q = 2) and Theorem B (q >= 3) say: if A(c) has a spectral gap and a delocalized top eigenvector in a
quantified sense (the "spectral hypotheses" plus a numerical condition (A) or (D)), then c is L-good for
an explicit spectral decoder; for q >= 3 this holds with probability close to 1 over the decoder's random
data (alpha, theta). Xiao's Lemma 4.2 then turns "an equivariant decoder for which at least half of all
labelings are L-good" into a proof-size lower bound. 360 proved Theorems A and B. Missing: the step from
"each labeling is good with high probability" to "one fixed (alpha, theta) is good for most labelings",
the interface to labelings as elements of (Z/q)^E, and the final corollaries.

## Targets, in order. Each is a separate theorem; stop conditions are about correctness only.
T1. Corollary B1 (averaging). By-hand statement: THEOREMS.md Section 2.4.
    Lean form to prove: let Omega be a finite set of antisymmetric labelings (a Finset of QLab) such that
    every c in Omega satisfies the hypotheses of theoremB_uniform with common parameters, and let delta_F
    be the right side of theoremB_uniform's bound. Then there exist alpha and e (one point of the
    probability space) such that the number of c in Omega that are NOT L-good for
    phaseDecoder G q L alpha e is at most delta_F * #Omega.
    Route: the bad sets need not be measurable. Use theoremB's own structure, not its conclusion: for
    each c the complement of GoodEvent is measurable or is covered by the three measurable sets of
    prob_bound (read its proof: A1, A2, B3). Sum the indicator of that measurable cover over c in Omega,
    integrate (lintegral of a finite sum), get that the integral is at most delta_F * #Omega, hence some
    point has the sum at most that (a function cannot be everywhere above its mean: use the standard
    Mathlib lemma for lintegral or integral, e.g. exists_le_lintegral / exists_le_integral; find the
    current name). At that point, for each c either the point is in the cover or good_of_events applies.
    If prob_bound's cover is not exposed as a lemma, first refactor in the COPY: state
    "there is a measurable set M_c containing the complement of GoodEvent with measure at most the bound"
    as its own theorem and re-derive prob_bound from it. Do not weaken any existing statement.
    Then the count form with delta_S: if Omega has at least (1 - delta_S) q^m of all labelings... needs
    T2's notion of "all labelings"; state it after T2.
T2. Labelings as (Z/q)^E. 360's QLab is a function on ordered pairs with Anti; two QLabs that agree on
    adjacent pairs give the same matrix, the same decoder output (Wsel_edge_congr and its consequences)
    and the same goodness. Define the type of edge labelings with a fixed orientation (choose one: a
    function on the subtype of ordered adjacent pairs modulo the swap, or G.edgeSet -> ZMod q with an
    orientation function given as a parameter) and prove: (i) a bijection between edge labelings and
    QLabs that are antisymmetric and zero off the edges; (ii) the number of edge labelings is q^m,
    m = #edges; (iii) LGoodQ for a QLab depends only on its edge values; (iv) the perturbations "at most
    L edges" correspond. State Xiao's (4.1) and (4.2) for a decoder on edge labelings and show that the
    decoder induced by phaseDecoder satisfies (4.1) (from phaseDecoder_equivariant, connected G).
    Same for q = 2 (Labeling = Sym2 -> Bool, eqDecoder) in the DecoderQ2 copy.
T3. Corollary B1 in final form: if at least (1 - delta_S) q^m edge labelings satisfy the hypotheses,
    then some (alpha, e) makes at least (1 - delta_S - delta_F) q^m edge labelings L-good; with
    delta_S + delta_F <= 1/2, at least half. For q = 2 the same with no probability (Theorem A is
    deterministic): if at least half the signings satisfy the hypotheses of theoremA_cond, at least half
    are L-good for eqDecoder.
T4. Corollaries A and C as CONDITIONAL statements. Xiao's Lemma 4.2 and Proposition 3.2 are not
    formalized anywhere. Do not formalize them and do not fetch anything. Write the interface as a
    hypothesis: a Prop "XiaoBound G q L X" quantified as in THEOREMS.md Section 3 is NOT wanted either,
    because nobody could check that it matches the paper. Instead stop at T3's conclusion, which is
    exactly the premise of Lemma 4.2 ("an equivariant decoder for which at least half of all labelings
    are L-good"), and write in NOTES.md, next to the quoted by-hand Corollaries A and C, the one-line
    by-hand step that remains. So T4 is a NOTES item, not a Lean item.
T5. Sharper constants (each independent, any order, after T1-T3):
    (a) arc bound with q in place of q + 1: use periodicity of the bad set under theta -> theta + 2pi/q,
        or count the arcs meeting (-pi, pi] exactly;
    (b) small ball: P(|H(v)| < h) = 1 - exp(-h^2). Needs the law of |Z|^2 for a standard complex
        Gaussian; if the exact law is long, any constant below 4/pi with proof is progress;
    (c) union tail: the K-rotation argument (if |Z| >= s then Re(e^(-2 pi i k / K) Z) >= s cos(pi/K) for
        some k < K), giving K exp(-s^2 cos^2(pi/K) / |y|^2) from 360's gaussian_linear_tail;
    (d) the count (1 + (q - 1) m)^L: codes with a fixed orientation and nonzero values.
    For each, restate the final theorem with the better constant and keep the old one.
T6 (only if everything above is done). Proposition B' of THEOREMS.md 2.5 is a by-hand SKETCH that cites
    Dudley's bound from memory. Do not formalize it. Instead write in NOTES.md what exactly it assumes
    ((C4)) and which step is unproved, so that a later project can decide.

## Checks about correctness
- Non-vacuity of T3: exhibit one explicit small instance (for example the complete graph, the zero
  labeling, as the 360 reviewers did) where the hypotheses of the pointwise theorem hold, or say plainly
  that non-vacuity of the "at least half of all labelings" hypothesis is NOT shown: it is the open
  spectral statement (S1)-(S3) / (C1)-(C3) about random signings, which nobody has proved.
- The final theorems must carry every hypothesis explicitly. Nothing about random graphs may appear as
  proved.
- Elaborated statements of all 360 theorems in the copies must be unchanged; say how this was checked.

## What counts
Success: T1 compiled. More: T2, T3 (these three give the exact premise of Xiao's Lemma 4.2 as a Lean
theorem under explicit spectral hypotheses), then T5 items.
Worth reporting as a finding: any hypothesis of the by-hand Corollary B1 that is unnecessary or
insufficient (for example whether "common parameters" is needed, or whether the bound must be uniform).
Partial results are reported as partial with the remaining goals listed.

## Deliverables
lean/TheoremBCor.lean (copy of DecoderQ.lean plus T1-T3, T5), lean/TheoremACor.lean (copy of
DecoderQ2.lean plus T2, T3 for q = 2), logs, sha256 files; NOTES.md; DONE.md with exact statements,
axioms, measured time, the list of what is not done, and the sentence that everything is conditional on
unproved spectral hypotheses about most labelings and, for proof complexity, on Xiao's unrefereed paper.
