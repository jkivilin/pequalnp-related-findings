# SP431: review of PROOF.md (planner's review, Fable)

2026-12-22 19:36:46 UTC. Read in full: PROOF.md (300 lines). By hand; I did not run the check scripts. I planned
this project, so this is not an independent review; an independent one is still needed.

## Verdict
THEOREM 1 (Lb2(k) >= k for k >= 5, n >= 3k), THEOREM 2 (structure of a (k-1)-gate circuit) and THEOREM 3
(Lb2(k) >= k + 1 for k >= 6): no error found; every step checked below. The executor replaced my
planned top-gate case analysis by a Kraft-type inequality (Hansel's counting), which is
shorter and explains why k = 4 is the last case. The mandatory tests are met: k = 3 and k = 4 are
not excluded, with the known circuits satisfying every lemma (k = 4 with equality).

## Theorem 1 and 2, step by step
- Step 0 (slots): 2s' operand slots, the output gate fills none, every other gate at least one;
  so at most s' + 1 distinct inputs, with equality only if every input and every non-output
  gate fills exactly one slot (a read-once formula). Correct.
- Step 1 (fresh vertices), including the case where the crude count fails (at most one vertex
  of S mentioned): the good triple {p1, y, z} against the bad triple {p1, p2, p3} with all three
  p unmentioned; every read input is at most as large on the bad triple. Correct; needs k >= 4,
  n >= 3k. This case was missing from my plan; it is needed.
- Step 2 (servers of (i, v): Q_v, R_iv, and V-inputs containing v and not i): correct, as in sp406.
- Step 3: (3a) a single input at v must be Q_v or V_vl with l outside S; (3b) the weight count gives
  2k <= 2|D| <= 2k; (3c) the equality structure S = A ∪ B. Correct. (3d) is correct and unused.
- Step 4: on the test triples t_X (X a 1- or 2-subset of S, padded by w, w') the inputs become
  y_v, y_v, y_u OR y_v, y_u AND y_v with y_x = [x not in X]; the circuit becomes a formula Phi with
  m_v = 1 on A and 2 on B leaves, Phi = 1 at every "one zero" point and 0 at every "two zeros" point.
- Lemma H: (H2) the walk to an OR gate separating x from z keeps the invariant and cannot end at
  a leaf; (H3) Hansel's count over the 2^N side choices, at most one survivor per choice;
  (H4) N_x(H) <= m_x(H) - [H is 0 at the point with x zero], by induction, all three OR cases
  checked. Hence sum 2^(-m_x) <= 1. Correct.
- End: |A|/2 + |B|/4 <= 1 gives k + |A| <= 4. So k - 1 gates are impossible for k >= 5, and at k = 4 force
  A empty.

## Theorem 3, step by step
- (T0)-(T3): all gates used, no constant-1 input read, slot counts (k + 1, k - 1) or (k, k), fresh
  vertices for k >= 6, and the refined count sum (r_v - 2) + 2 e_0 = 2|D| - 2k with the two kinds of
  non-serving inputs (x_v; R_vl with l outside S) each costing 2. Correct.
- Lemma H' (constants and outside variables allowed, by simplification) and Lemma K ((K1): Hansel's
  count holds for DAGs; (K2): the slot identity c_x = sum of fan-outs over the zero set minus
  the zero gates minus the gates with two zero operands): both correct; I re-derived (K2) and
  its special case (K3) for one gate used twice.
- Cases (alpha1), (alpha2), (alpha3) (k + 1 distinct inputs, a formula), (beta) (one input used twice),
  (gamma) (one gate used twice; the claim |Z*| <= 2 by replacing the reused gate with 0 and
  applying Lemma H' on its zero set): each ends in (k - 1)/4 <= 1 or k + |A| <= 4. Correct. The cases
  exhaust the slot counts.
- Consistency: k = 5 survives exactly where it must (equality (k - 1)/4 = 1), and the sp424 optimum
  at k = 5 is case (alpha3) with sum 2^(-m) = 1.

## What is and is not established
Established [by hand, two AI readers, no independent review yet]: Lb2(k) >= k for k >= 5 and
Lb2(k) >= k + 1 for k >= 6 (n >= 3k). With sp424: Lb2 = 2, 3, 5, 7 for k = 3..6 (tight for both theorems at
k = 5 and k = 6) and 8 <= Lb2(7) <= 10.
Not established: Lb2(7) >= 9 (a sketch only, as the file says); 2k - 5 in general; the formula-class
bound in Section 11 rests on an [assumed] standard fact and is outside the theorems.

## Recommendations
1. An independent adversarial review of Lemma H, Lemma K and case (gamma).
2. Lean: Theorem 1 with Lemma H is a natural extension of sp422's file (the read-set and
   server lemmas are already there); Theorem 3 afterwards. Not before the independent review.
3. In any public wording: "Lemma H is Hansel's counting argument, written out; the theorems
   are in the model of sp406 with free threshold inputs", and novelty as for sp426 (our own
   model; elementary).
