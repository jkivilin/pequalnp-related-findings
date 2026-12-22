# SP431 PLAN (queue item J): a better general lower bound for the triple slice, and k = 7

2026-12-22 19:11 UTC, Fable (AI model). Plan for an executor (by-hand proof first; SAT second, when compute is
free and one solver at a time). Not started.

## Known
Model and target as in sp406 / sp422 / sp424. Lean (sp422): k - 1 <= Lb2(k) <= 2k - 4 - [k even] for k >= 3,
n >= 3k. Computed with checked proofs (sp424): Lb2 = 2, 3, 5, 7 for k = 3, 4, 5, 6 (every n >= 3k);
7 <= Lb2(7) <= 10. So the lower bound k - 1 is tight at k = 3, 4 and not from k = 5 on.
Observation only (four data points, nothing claimed): the values equal 2k - 5 for k = 4, 5, 6.

## Target 1 (by hand, then Lean if it holds): Lb2(k) >= k for every k >= 5 (and n >= 3k)
Approach: analyse the equality case of sp406's counting. Suppose a correct circuit has
s = k - 1 gates. Then [to be proved in order]:
 (a) it reads exactly k inputs and every input and every non-output gate is used exactly
     once: it is a read-once formula (if some gate were unused, a smaller correct circuit
     would read fewer than k inputs, against the lower bound; count wire ends: 2s = (s+1) + (s-1));
 (b) equality in sp406's count |I1| + |I2| >= k forces the structure: a set A of vertices each
     contained in exactly one read input, which contains no other vertex of S (Q_v, or V_vl
     with l outside S); every other vertex of S lies in exactly two read inputs, each of the
     form R or V on two vertices of S outside A; no further inputs;
 (c) the serving condition of sp406 (for every ordered pair (i, k') of S the circuit reads
     Q_k', R_ik' or some V_k'l with l != i) restricts the two inputs at each vertex: for k >= 4 at
     least one of them is a V;
 (d) a read-once formula splits at its top gate into two formulas on disjoint input sets.
     Top OR: with G_1, G_2 the sets of i whose good triple {i, w, w'} is accepted by the first,
     second part, each part must contain serving inputs for all pairs (i, k') with i in its
     G; derive a contradiction for k >= 5 from (b), (c). Top AND: the dual analysis with the
     bad triples {i, k', w} rejected by one of the parts.
 The case k = 4 must NOT lead to a contradiction: R_01 AND (V_23 OR (V_01 AND R_23)) is a correct
 read-once formula with 3 = k - 1 gates (sp424). Use it as the test of every step: a step that
 would also exclude k = 4 is wrong. Likewise k = 3: R_02 AND R_12 AND R_01.
 Kill: the case analysis does not close within a clean argument; then report the cases that
 remain. Success: a complete proof, checked against k = 3, 4 (where equality holds) and against
 the computed values at k = 5, 6.

## Target 2 (optional, by hand): is 2k - 5 a lower bound for k >= 4?
Only if Target 1's method suggests how to go further (circuits with s = k, k + 1, ... gates read
at most s + 1 inputs but are no longer read-once). No claim is made; the data are four points.

## Target 3 (SAT; needs compute, one solver at a time, memory checked before each start)
Lb2(7) at n = 21: sizes 7, 8, 9 with side-project424_workdir/tools/slice3.py; each ran 3600 s without
an answer under 8 parallel runs; rerun singly with longer limits, size 9 first (a SAT answer
there would show the chain is not optimal at k = 7), writing CNFs for proof production by the
coordinator if UNSAT.

## Rules
By-hand proofs labelled [proved here]; every use of sp406/sp422 statements named exactly; small
cases checked before the general argument; no Lean before the hand proof is reviewed.
