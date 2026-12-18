# 361: Fable review as planner (2026-12-18 15:01Z)

Read by me: DONE.md (head and the lists), and in lean/TheoremBCor.lean the definitions Orient, ELab,
toQ, cob, XEquiv, XGood, edgeDecoder, HypB, HypBe, boundB, boundBs, boundBe and the statements of
premise_lemma42, premise_lemma42_exact, arc_bound_q; in lean/TheoremACor.lean premise_lemma42_q2.
Checked: both sha256 files match the files; both logs end with exit 0 and contain no sorryAx; a grep for
sorry, native_decide, axiom and opaque declarations finds nothing. The coordinator recompiled both
files independently. NOT read: the proofs, NOTES.md, the T5 proofs (exact small ball, exact tail, the
count), the q = 2 definitions other than the one theorem, the verbatim-copy diff (taken from DONE.md).

## Against the plan
- T1 (averaging): done as planned, through measurable hulls; prob_bound was not changed.
- T2 (edge labelings): ELab = G.edgeSet -> ZMod q with an orientation o given as a tournament on all
  pairs; toQ puts x_e along the orientation, -x_e against it, 0 off the edges. card_ELab = q^m with
  m = G.edgeFinset.card. This is the form the plan asked for.
- T3: premise_lemma42 and premise_lemma42_exact. See below.
- T4, T6: left by hand in NOTES, as the plan required.
- T5: all four constants, and beyond the plan the exact laws (small ball 1 - exp(-h^2), tail
  exp(-s^2/|y|^2)).

## premise_lemma42 against the premise of Xiao's Lemma 4.2
Statement: G connected, q >= 3, Omega a finite set of edge labelings with
#Omega >= (1 - deltaS) q^m, every x in Omega satisfying the pointwise hypotheses with bound deltaF,
0 <= deltaF, deltaS + deltaF <= 1/2. Then there is one point omega = (alpha, theta) such that the
decoder s = edgeDecoder (alpha, e) satisfies XEquiv (for ALL labelings and all g) and
#(all edge labelings) <= 2 * #{x : XGood L s x}.
- XEquiv: s(x + B^T g) = s(x) + g + t for a constant t depending on (x, g). That is (4.1) modulo
  constants, with cob g = g_tail - g_head along the orientation, Xiao's sign convention.
- XGood: for every a supported on at most L edges, s(x + a) - s(x) is constant outside n/20 vertices.
  That is (4.2) as used in 349-352.
- The count is over all q^m labelings, not only Omega: "at least half of all labelings are L-good".
So the conclusion is the premise of Lemma 4.2 as we have read it since project 349: an equivariant
decoder with at least half of all labelings L-good. Whether our reading of Lemma 4.2's premise is
right is a statement about Xiao's paper, checked by hand in 349-351 and not here.
One thing to carry forward: the pointwise hypotheses are bundled as HypB / HypBe with existential
parameters (only L is common). That is a real weakening of the by-hand "common parameters" and is
sound, since the decoder depends only on L; it is the executor's finding (1).

## Do the theoremB_exact constants equal (P)?
boundBe = (1 - exp(-h0^2)) + (1 + m (q - 1))^L exp(-(h0 sin(q beta/2))^2 / ((1+2q)^2 eta2))
          + exp(-2 n t0^2), with m = G.edgeFinset.card;
HypBe's condition (D) has the boundary fraction q beta / pi + t0; eta2 >= 2 rho' E0 + 2 sqrt(mu E0/lam1)
with rho' >= max(1/lam1, 1/g).
By-hand (P): h0^2 + exp(L Lambda - h0^2 sin^2(q beta/2) / ((1+2q)^2 eta_H^2)) + exp(-2 n t0^2), with
Lambda = ln(1 + (q-1) m) and eta_H^2 = 2 E0 max(1/lam1, 1/g) + 2 sqrt(mu E0 / lam1).
Term by term: the second and third terms are equal, and (D) is equal. The first term is
1 - exp(-h0^2) <= h0^2, so the Lean bound is at most the by-hand bound. So (P) holds in Lean exactly
as stated by hand, with a slightly smaller first term available.

## The L table
No recomputation is needed for the by-hand table: every parameter choice that makes the by-hand (P) and
(D) hold makes the Lean bound hold, because each Lean term is at most the corresponding by-hand term
and (D) is identical. So the values of 352's table (24, 260, 22203 for q = 3 at n = 1e42, 1e48, 1e60;
13, 158, 14069 for q = 5) are admissible L for theoremB_exact [by hand, from the comparison above; I did
not rerun constants.py]. A rerun could only give equal or larger L through the smaller first term.
The reduced table in 360's DONE.md (11, 121, 10368, ...) describes theoremB_uniform's weaker
constants and is superseded by this for theoremB_exact.

## Not done, and what the result is not
- No Lean non-vacuity instance for the pointwise hypotheses in the new files (360's reviewers checked
  K_n by floating point).
- "At least (1 - deltaS) q^m labelings satisfy the hypotheses" is the open spectral statement about
  random labelings. Nothing here proves it. The theorems say: IF that holds, THEN the premise of
  Lemma 4.2 holds.
- Corollaries A and C need Xiao's Lemma 4.2 and Proposition 3.2 (unrefereed paper), applied by hand.
- Proposition B' remains a sketch.

## Verdict
Confirmed against the plan: T1, T2, T3, T5 are what was asked, and the final bound equals the by-hand
(P). The statements I read say what DONE.md claims. A second reader for the T5 proofs' statements
(gauss2_disc, complex_tail_exact, card_EPert) would be the natural next check; they compile, so the
risk is only in whether their statements are the intended ones.

## Coordinator check

Recompiled both files (before and after watermarking): exit 0, 65 and 22 axiom prints, all standard. Read the statements Fable did not: gauss2_disc (N(0,1/2)^2 disc = 1 - e^{-h^2}), complex_tail_exact (equality exp(-s^2/sum|y|^2)), small_ball_exact, card_EPert ((1 + m(q-1))^L over edge labelings with support <= L). All as intended.
