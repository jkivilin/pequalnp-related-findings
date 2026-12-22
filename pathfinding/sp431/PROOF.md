# SP431 PROOF: Lb2(k) >= k for k >= 5, and Lb2(k) >= k + 1 for k >= 6 (n >= 3k)

2026-12-22, executor claude-opus-5-5 (plan: Fable, PLAN.md). By hand; not yet reviewed.
Labels: [proved here] = full proof below; [computed] = check431.py (0.02 s) or sp424 SAT runs;
[sp422 Lean] = statement compiled in sp422/lean/GlueSlices.lean; [sp406] = sp406 NOTES.md (reviewed).

## 0. Setting
n vertices, S a set of k of them. On a triple t (|t| = 3) the target is f(t) = 1 iff |t ∩ S| <= 1.
Inputs (sp406, Lean `Inp`) and their values on triples [sp422 Lean: P_triple, Q_triple, T_triple,
U_triple, R_triple, V_triple]:

    x_j(t) = [j in t]          P_j(t) = T(t) = U_jl(t) = 1
    Q_j(t) = [j not in t]      R_jl(t) = [{j,l} not a subset of t]      V_jl(t) = [t ∩ {j,l} = ∅]

verts(a) = {j} for x_j, P_j, Q_j; ∅ for T; {j, l} for U_jl, R_jl, V_jl. Write E_a = verts(a) ∩ S.
A circuit is a straight-line program of fan-in-2 AND/OR gates, each on two earlier wires
(inputs or gates); its output is one wire; its size is the number of gates (Lean `Circ` and
`Dag`; everything below uses only this description, so it holds in both models).
"Correct" = equal to f on every triple (Lean `TripleCorrectFn`). Lb2(k) = least size of a correct
circuit.

## 1. Result
THEOREM 1 [proved here]. Let k >= 5, n >= 3k, |S| = k. Every correct circuit has at least k gates.
So Lb2(k) >= k for k >= 5 (and n >= 3k), one more than sp422's k - 1.

THEOREM 2 (structure, used inside the proof) [proved here]. Let k >= 4, n >= 3k. A correct circuit
with k - 1 gates is a read-once formula on k inputs, and there is a partition S = A ∪ B such that
the inputs are: for each v in A one input a_v in {Q_v} ∪ {V_vl : l outside S}; and, for B, R- or
V-inputs on pairs inside B, each vertex of B lying in exactly two of them. Moreover (plan step (c))
two inputs at the same v in B on pairs {v,u1}, {v,u2} are both V if u1 != u2, and are {R_uv, V_uv} if
u1 = u2 = u. Finally |A| = 0 and |B| = k = 4 (so k - 1 gates are possible only for k <= 4).

Agreement with data: Lb2 = 2, 3, 5, 7 for k = 3, 4, 5, 6 [computed, sp424, proofs checked]: Theorem 1
gives >= 5 and >= 6 at k = 5, 6. Theorem 1 does not apply at k = 3, 4 and the proof does not exclude
them (Section 8). For k = 7 Theorem 1 alone gives nothing new (7 followed from monotonicity in k).

THEOREM 3 (Target 2, partial; Section 10) [proved here]. Let k >= 6, n >= 3k: every correct circuit
has at least k + 1 gates. Tight at k = 6 (Lb2(6) = 7); at k = 7 it gives 8 <= Lb2(7) <= 10.

## 2. Step 0: all gates used, the read set, the slot count [proved here]
Let C be correct with s <= k - 1 gates. Delete every gate from which the output cannot be reached.
The output function does not change, so the new circuit C' (s' <= s gates) is correct and every
gate of C' is used.
If s' = 0 the output is an input a; put D = {a}. If s' >= 1 the output is a gate (if it were an
input, no gate would be used); put D = the set of inputs occurring as operands of gates. In both
cases the output is a monotone function of the values (a(t))_{a in D}, since AND and OR are
monotone.
Slot count (s' >= 1). There are 2s' operand slots. No gate takes the output gate o as an operand:
such a gate g comes after o, every path from g goes to later gates, so o is not reachable from g
and g would be unused. Every other gate is used, so it fills at least one slot. Hence at most
2s' - (s' - 1) = s' + 1 slots hold inputs, and
    |D| <= s' + 1 <= k.                                                         (0.1)
Equality |D| = s' + 1 holds only if every non-output gate fills exactly one slot and every input
of D fills exactly one slot (count the slots: input slots >= |D|, gate slots >= s' - 1).   (0.2)

## 3. Step 1: two fresh outside vertices (uses k >= 4, n >= 3k, |D| <= k) [proved here]
Let M = union of verts(a), a in D; |M| <= 2|D| <= 2k.
Case |M ∩ S| >= 2: |S ∪ M| = k + |M| - |M ∩ S| <= 3k - 2 <= n - 2. Take w != w' outside S ∪ M.
Case |M ∩ S| <= 1: then at least k - 1 >= 3 vertices of S are not in M; take three, p1, p2, p3.
The outside vertices y with x_y not in D number at least (n - k) - |D| >= 2k - k >= 2; take two, y, z.
Good triple g = {p1, y, z} (one element of S: f = 1), bad triple b = {p1, p2, p3} (f = 0). Every
input a' in D mentions none of p1, p2, p3, and:
  x_j: j != p1 (p1 is not in M) and j != y, z (x_y, x_z not in D), so x_j(g) = 0;
  P_j, T, U_jl: 1 on b;  Q_j: j not in b, so 1 on b;  R_jl, V_jl: {j,l} ∩ b = ∅, so 1 on b.
So a'(g) <= a'(b) for every a' in D, and monotonicity gives C'(g) <= C'(b), i.e. 1 <= 0. This case
does not occur. Hence fresh w != w' (outside S, mentioned by no input of D) exist.

## 4. Step 2: servers [proved here; same as sp406 and sp422 Lean `hsep`]
For distinct i, v in S let g_i = {i, w, w'} (f = 1) and b_iv = {i, v, w} (f = 0). Since C'(g_i) = 1,
C'(b_iv) = 0 and C' is monotone in D, some a in D has a(g_i) = 1, a(b_iv) = 0 [sp422 Lean
`exists_separating_input`]; call a a server of (i, v). For a in D (so w, w' not in verts(a)):
  x_j: 1 on g_i only if j = i, and then 1 on b_iv: never a server.
  P_j, T, U_jl: 1 on all triples: never.
  Q_j: 1 on g_i iff j != i; 0 on b_iv iff j in {i, v}: server iff j = v.
  R_jl: always 1 on g_i (|{j,l} ∩ g_i| <= 1); 0 on b_iv iff {j,l} = {i, v}: server iff {j,l} = {i,v}.
  V_jl: 1 on g_i iff i not in {j,l}; 0 on b_iv iff {j,l} meets {i, v}: server iff v in {j,l}, i not in {j,l}.
So the servers of (i, v) are exactly Q_v, R_iv and the V-inputs containing v but not i. All of
them mention v.

## 5. Step 3: the count and its equality case [proved here]
D_v := {a in D : v in verts(a)} for v in S.
(3a) For every v in S: some a in D_v has E_a = {v}, or |D_v| >= 2.
  Proof. D_v is nonempty (servers mention v). Suppose D_v = {a}; then a serves (i, v) for every
  i in S - {v}. If a = R_jv: pick i in S - {v, j} (k >= 3); R_jv is not a server of (i, v).
  If a = V_vl with l in S: a is not a server of (l, v). Since a is a server, a is Q_v or V_vl
  with l outside S, so E_a = {v}.                                              (3a.1)
(3b) Weights (the count of sp406, Lean `card_le_of_cover`): every a in D with E_a != ∅ gives
  2/|E_a| to each element of E_a; a gives 2 in all if E_a != ∅, else 0. By (3a) every v in S
  receives at least 2 (2 from one a with E_a = {v}, or at least 1 + 1 from two inputs). Hence
      2k <= (total received) = (total given) <= 2|D| <= 2(s' + 1) <= 2k.
  So all are equalities:
  (E1) s' = k - 1 = s (so C' = C) and |D| = s + 1 = k; by (0.2) every non-output gate and every
       input of D fills exactly one slot: C is a read-once formula (a tree) with k distinct leaves.
  (E2) every a in D has E_a != ∅;
  (E3) every v in S receives exactly 2.
(3c) Types. v receives the sum over a in D_v of 2 (if E_a = {v}) or 1 (if |E_a| = 2). The sum is 2,
  and by (3a) it is not a single 1. So exactly one of:
  - v in A: D_v = {a_v} with E_{a_v} = {v}; by (3a.1) a_v = Q_v or V_vl with l outside S.
  - v in B: D_v = {a1, a2} with |E_a1| = |E_a2| = 2, E_a1 = {v, u1}, E_a2 = {v, u2}.
  For v in B: u1, u2 are not in A (for u in A the only input containing u has E = {u}). An input
  with two vertices is U, R or V. If a1 = U (never a server), a2 alone serves all (i, v):
  a2 = R_{u2 v} fails at any i != u2 (k >= 3), a2 = V_{v u2} fails at i = u2, a2 = U fails. So
  a1, a2 are R or V inputs on pairs inside B.
  By (E2) every input of D lies in some D_v, so D = {a_v : v in A} ∪ D_B, D_B = the R/V inputs on
  pairs of B, each vertex of B in exactly two of them. In particular no x, P, T, U is read.
(3d) Plan step (c), for k >= 4 (not used in Section 7). Let v in B, D_v = {a1, a2} as above.
  If u1 != u2: i in S - {v, u1, u2} exists (k >= 4) and (i, v) has a server in D_v, which can only be
  a V; the pair (u1, v) is served by a1 = R_{u1 v} or by a2 = V_{v u2}; the pair (u2, v) by a2 = R or
  a1 = V. Checking the four type choices: (V,V) works; (R,V) leaves (u2, v) unserved; (V,R) leaves
  (u1, v) unserved; (R,R) leaves (i, v) unserved. So both are V.
  If u1 = u2 = u: a1 != a2 are R/V inputs on {u, v}, so {a1, a2} = {R_uv, V_uv}.

## 6. Step 4: the formula on the test triples [proved here]
For X a subset of S with |X| = 1 or 2 put t_X = {v, w, w'} if X = {v}, t_X = {u, v, w} if X = {u, v},
and y_x(X) = [x not in X] for x in S. Since w, w' are outside S and outside M:
  a_v = Q_v:            [v not in t_X] = y_v;
  a_v = V_vl, l outside S (l in M, so l != w, w', and l not in X): y_v;
  R_uv, u, v in B:      [not both u, v in X] = y_u OR y_v;
  V_uv, u, v in B:      y_u AND y_v.
Let Φ be C with each leaf a_v replaced by the variable y_v, each R_uv by (y_u OR y_v) and each V_uv
by (y_u AND y_v). By (E1) Φ is a formula (a tree) whose leaves are variables, and the number m_v
of leaves labelled y_v is |D_v|: m_v = 1 for v in A, m_v = 2 for v in B. With x̄ := 1 - e_x and
x̄z̄ := 1 - e_x - e_z (vectors indexed by S), correctness of C on t_X gives
    Φ(x̄) = 1 for every x in S,   Φ(x̄z̄) = 0 for all x != z in S.            (6.1)

## 7. Step 5: a Kraft inequality for formulas (Hansel / Krichevskii) and the end of the proof
LEMMA H [proved here; the argument is Hansel's lemma (1964) with Krichevskii's (1964) reduction,
written out in full]. Let U be a finite set with |U| >= 2 and Φ a formula of fan-in-2 AND/OR gates
whose leaves are variables y_x (x in U); m_x = number of leaves labelled y_x. If Φ(x̄) = 1 for all
x in U and Φ(x̄z̄) = 0 for all x != z in U, then  sum_{x in U} 2^(-m_x) <= 1.
Proof. Every node H of Φ is a subformula; H(p) is its value at the point p.
(H1) For an OR gate g = H1 OR H2 let A_g = {x : H1(x̄) = 1, H2(x̄) = 0}, B_g = {x : H2(x̄) = 1,
  H1(x̄) = 0}. A_g ∩ B_g = ∅.
(H2) Covering: for x != z in U some OR gate g has x in A_g, z in B_g, or z in A_g, x in B_g.
  Walk down from the root keeping the invariant H(x̄) = H(z̄) = 1, H(x̄z̄) = 0 (true at the root).
  - H a leaf y_q: H(x̄z̄) = 0 forces q in {x, z}, and then H(q̄) = 0: impossible. So H is a gate.
  - H = H1 AND H2: both children are 1 at x̄ and at z̄; one child is 0 at x̄z̄; go to it.
  - H = H1 OR H2: both children are 0 at x̄z̄. If one child is 1 at x̄ and at z̄, go to it.
    Otherwise name the children so that H1(x̄) = 1; then H1(z̄) = 0, so H2(z̄) = 1 (as H(z̄) = 1) and
    H2(x̄) = 0. Then x in A_H and z in B_H: stop.
  Each move goes to a proper subformula and a leaf is never reached, so the walk stops at such a gate.
(H3) Hansel's count: let c_x = number of OR gates g with x in A_g ∪ B_g. Then sum_x 2^(-c_x) <= 1.
  Let G be the set of OR gates, N = |G|. For each of the 2^N maps σ : G -> {A, B}, say x survives σ
  if x is not in A_g when σ(g) = A and not in B_g when σ(g) = B, for every g in G. For fixed x, at
  each of the c_x gates with x in A_g ∪ B_g exactly one value of σ(g) kills x (the sides are
  disjoint), so x survives exactly 2^(N - c_x) maps. For fixed σ at most one x survives: if x != z
  both survived, the gate g of (H2) kills x or z whatever σ(g) is. Counting pairs (σ, x) with x
  surviving σ: sum_x 2^(N - c_x) <= 2^N.
(H4) c_x <= m_x. For a subformula H let N_x(H) = number of OR gates g in H with x in A_g ∪ B_g,
  m_x(H) = number of leaves y_x in H, ζ(H) = [H(x̄) = 0]. Claim N_x(H) <= m_x(H) - ζ(H); induction:
  - leaf y_x: 0 <= 1 - 1; leaf y_q, q != x: 0 <= 0 - 0.
  - H = H1 AND H2: ζ = max(ζ1, ζ2) <= ζ1 + ζ2 and N = N1 + N2 <= m - ζ1 - ζ2 <= m - ζ.
  - H = H1 OR H2: x in A_H ∪ B_H iff ζ1 != ζ2, and ζ = min(ζ1, ζ2). N = N1 + N2 + [ζ1 != ζ2]
    <= m - ζ1 - ζ2 + [ζ1 != ζ2], which is m - 1 = m - ζ if ζ1 = ζ2 = 1 (bound m - 2), m = m - ζ if
    ζ1 = ζ2 = 0, and m = m - ζ if ζ1 != ζ2 (then ζ = 0).
  At the root ζ = 0 (Φ(x̄) = 1), so c_x = N_x(Φ) <= m_x.
Hence sum 2^(-m_x) <= sum 2^(-c_x) <= 1.  QED

End of the proof of Theorems 1 and 2. Apply Lemma H to Φ of Section 6 with U = S (by (6.1)):
    |A|/2 + |B|/4 <= 1,  i.e.  2|A| + |B| <= 4,  and with |A| + |B| = k:  k + |A| <= 4.
For k >= 5 this is false: no correct circuit has k - 1 gates; with Section 2 (s' <= k - 1 leads to
s' = k - 1 by (E1)) no correct circuit has at most k - 1 gates. This proves Theorem 1. For k = 4 it
forces |A| = 0, |B| = 4, which completes Theorem 2.

## 8. The required tests: k = 3 and k = 4 are not excluded [proved here, and computed]
Where k enters: Step 1 needs k >= 4 (three unmentioned vertices of S); (3a), (3c) need k >= 3;
(3d) needs k >= 4 only for u1 != u2; the contradiction needs k >= 5 and nothing else does.
k = 4, the sp424 circuit C4 = R01 AND (V23 OR (V01 AND R23)), 3 gates:
  Step 0: all gates used, D = {R01, V01, R23, V23}, |D| = 4 = s + 1. Step 1: M ∩ S = S, w, w' exist
  for n >= 12. Step 2: every ordered pair served [computed: the server sets equal the table].
  Step 3: D_0 = {R01, V01}, D_1 = {R01, V01}, D_2 = D_3 = {R23, V23}; every vertex receives 1 + 1 = 2;
  A = ∅, B = S; (3d): two double edges {R, V}. Step 4:
  Φ4 = (y0 OR y1) AND ((y2 AND y3) OR ((y0 AND y1) AND (y2 OR y3))), m = (2, 2, 2, 2).
  Lemma H: OR gates y0 OR y1: A|B = {1}|{0}; y2 OR y3: {3}|{2}; the middle OR: {0, 1}|{2, 3};
  they cover all six pairs; c = (2, 2, 2, 2), sum 2^(-c) = 1 <= 1. End: k + |A| = 4 <= 4: allowed.
  (Theorem 2 also allows (V01 OR V23) AND (V12 OR V03): A = ∅, a 4-cycle of V's; it is correct, since a
  clause (V_p OR V_q) with disjoint p, q is 0 exactly on triples meeting both p and q, and the two
  clauses cover the six pairs of S.)
k = 3, the sp424 circuit C3 = (R02 AND R12) AND R01, 2 gates: Step 1: M ∩ S = S, so its first case
  gives w, w' for n >= 9 (its second case needs k >= 4 and is not reached); Steps 2-3: each vertex in two R inputs, A = ∅, B = S (a triangle
  of R's; (3d) does not apply at k = 3); Φ3 = (y0 OR y2) AND (y1 OR y2) AND (y0 OR y1), m = (2, 2, 2),
  c = (2, 2, 2), sum 3/4 <= 1; k + |A| = 3 <= 4: allowed.
Other sp424 circuits [computed, check431.py]: all six certificates are correct on all triples at
n = 3k and 3k + 1; every ordered pair has a server and the server sets equal the table of Step 2;
the count of (3b) holds; for the four that are formulas (k = 3, 4; k = 5 with 5 gates; k = 6 with 7
gates) c_v <= m_v and sum 2^(-m_v) = 0.75, 1, 1, 1; for the two DAGs (k = 5 with 6 gates, k = 7 with
10 gates) the covering and sum 2^(-c_v) <= 1 hold (0.9375 at k = 7), as (H2), (H3) claim for any
circuit. No lemma is contradicted.

## 9. Deviations from the plan
- Step (d): no top-gate case analysis. Lemma H (Hansel's count on the read-once formula) closes
  the argument at once and shows why k = 4 is the last case: k + |A| <= 4.
- Step (c) is proved (3d) but not needed.
- n >= 3k is kept (Step 1 handles the case where the crude count leaves no fresh vertex).

## 10. Target 2 (partial): one gate more for k >= 6
THEOREM 3 [proved here]. Let k >= 6, n >= 3k, |S| = k. Every correct circuit has at least k + 1
gates. So Lb2(k) >= k + 1 for k >= 6: tight at k = 6 (Lb2(6) = 7, sp424), and 8 <= Lb2(7) <= 10
(sp424 had 7..10). Nothing is claimed for 2k - 5 in general (Section 11).

Two tools.
LEMMA H' [proved here]. Lemma H holds when the leaves of Φ may also be constants 0, 1 or variables
y_q with q outside U (the points x̄, x̄z̄ are 1 at every coordinate outside their zeros), with m_x
= number of leaves y_x of the given Φ.
Proof. On the points of the hypothesis every y_q, q not in U, is 1: replace those leaves by 1.
Then simplify, as long as possible: AND(1, φ) -> φ, OR(0, φ) -> φ, AND(0, φ) -> 0, OR(1, φ) -> 1
(either operand order). Each step keeps the function on all points and removes leaves. The
result is not constant (it is 1 at x̄ and 0 at x̄z̄), so it is a formula with variable leaves in U
and leaf counts m'_x <= m_x. Lemma H gives sum 2^(-m'_x) <= 1, and 2^(-m_x) <= 2^(-m'_x).  QED
LEMMA K [proved here]. Let Φ be a circuit (DAG) of AND/OR gates whose leaves are variables y_q,
q in S, |S| >= 2, with Φ(x̄) = 1 and Φ(x̄z̄) = 0 for x != z in S. Define A_g, B_g, c_x as in
Lemma H (c_x = number of OR gates whose two operands differ at x̄). Then
  (K1) sum_x 2^(-c_x) <= 1;
  (K2) c_x = sum_{h in Z_x} fo(h) - |Z_x ∩ gates| - σ_x, where Z_x = the nodes with value 0 at x̄,
       fo(h) = the number of operand slots h fills, σ_x = the number of gates with both operand
       slots filled by nodes of Z_x.
Proof. (K1): (H2) and (H3) never used that Φ is a tree: the walk moves from a gate to one of its
operands, and the DAG is finite and acyclic. (K2): count the operand slots filled by nodes of Z_x.
A slot of a gate p outside Z_x filled from Z_x: p is 1 with an operand 0, so p is an OR with
exactly one operand 0, i.e. one of the c_x gates; conversely each of the c_x gates is 1 at x̄ and
has exactly one slot filled from Z_x. A
gate p in Z_x has one operand slot from Z_x (an AND with one 0 operand) or two (both operands 0):
|Z_x ∩ gates| + σ_x slots in all. The root is 1, so it is not in Z_x.  QED
For a formula (all fo <= 1) (K2) gives c_x <= m_x again. With fo(G) = 2 for one gate G and
fo = 1 for every other non-root node: c_x = m_x + [G(x̄) = 0] - σ_x.               (K3)

Proof of Theorem 3. Let C be correct with at most k gates; by Theorem 1 it has exactly k.
(T0) Every gate is used (else deleting the unused ones leaves at most k - 1 gates, against
Theorem 1). No P_j, T or U_jl (constant 1 on triples) fills a slot: AND(1, φ) can be replaced by
φ, OR(1, φ) by the input T, each time with one gate less (against Theorem 1).
(T1) Slots as in Section 2: I + G_s = 2k, where I = slots filled by inputs (I >= |D|) and G_s =
slots filled by gates (G_s >= k - 1). So (I, G_s) = (k + 1, k - 1) or (k, k), and |D| <= k + 1.
(T2) Fresh w, w' (k >= 6): |M| <= 2k + 2. If |M ∩ S| >= 4, |S ∪ M| <= 3k - 2 <= n - 2. Otherwise at
least k - 3 >= 3 vertices of S are unmentioned, and at least (n - k) - (k + 1) >= 2 outside vertices
y have x_y not in D; the argument of Section 3 gives a contradiction.
(T3) Servers as in Section 4. Refined count: call an input of D_v serving at v if it is a server of
some pair (i, v). By the table, R_uv (u in S) serves (u, v); V_uv (u in S) serves (i, v) for i
outside {u, v}; Q_v and V_vl (l outside S) serve; the inputs of D_v that serve at no pair are x_v and
R_vl with l outside S (P_v, U excluded by T0), and each gives 2 to v. By the argument of (3a), the
serving inputs of D_v give v at least 2 (one serving input serves every pair and is then Q_v or
V_vl, l outside S; else there are two, each giving at least 1). So, with r_v = what v receives and
e_0 = the number of a in D with E_a = ∅:
    r_v >= 2 + (2 for each of x_v, R_vl (l outside S) in D),   sum_v (r_v - 2) + 2 e_0 = 2|D| - 2k.  (T3.1)
In particular |D| >= k. When |D| = k, every r_v = 2, e_0 = 0, no x_v or R_vl (l outside S) is read,
and (3c) applies word for word: D = {a_v : v in A} ∪ D_B with m_v := |D_v| = 1 on A and 2 on B.
Cases.
(α) I = k + 1, G_s = k - 1, |D| = k + 1: every gate and input fills one slot, C is a read-once
  formula. By (T3.1), sum (r_v - 2) + 2 e_0 = 2.
  (α1) e_0 = 1: then all r_v = 2; the other k inputs have the structure of (3c), and the input a_0
  with E = ∅ (x_l, Q_l, or R/V on two outside vertices; l in M, so l != w, w') is constant on the
  test triples (x_l = 0, the others 1). Lemma H' on U = S with m_v in {1, 2}: k + |A| <= 4, false.
  (α2) e_0 = 0 and some x_v or R_vl (l outside S) is read: by (T3.1) r_v = 4 and r_u = 2 for u != v.
  Take U = S - {v}: on X inside U, x_v = 0, R_vl = R_uv = Q_v = V_vl = 1, V_uv = y_u; every leaf is a
  constant, a variable of U, or an OR/AND of two of them; m_u <= |D_u| <= r_u = 2 for u in U
  (every input of D_u gives u at least 1). Lemma H': (k - 1)/4 <= 1, false for k >= 6.
  (α3) e_0 = 0, no such input: every input is Q_v, V_vl (l outside S), R_uv or V_uv (u, v in S);
  on the test triples they are y_v, y_v, y_u OR y_v, y_u AND y_v, so m_v = |D_v| <= r_v, and the
  excess sum (r_v - 2) = 2 sits on one vertex (r = 4) or two (r = 3). Lemma H':
  sum 2^(-m_v) >= (k - 1)/4 + 1/16 or (k - 2)/4 + 2/8 = (k - 1)/4, more than 1 for k >= 6.
(β) I = k + 1, G_s = k - 1, |D| = k: every gate fills one slot and one input a+ fills two: C is a
  formula in which a+ labels two leaves. |D| = k gives (3c). Lemma H (leaves = slots) with
  m_v = |D_v| + [v in verts(a+)], at most two vertices with m_v = 3: sum >= (k - 2)/4 + 2/8 =
  (k - 1)/4 > 1. False.
(γ) I = k, G_s = k, |D| = k: every input fills one slot, one non-output gate G fills two, every
  other gate one. (3c) holds. Let Φ be the expansion of Section 6 (now a DAG; G is its only node
  with two slots, every y-leaf fills one slot). Put Z* = {x in S : G(x̄) = 0}.
  Claim |Z*| <= 2. Suppose |Z*| >= 2. For X inside Z*, G(y(X)) = 0 (G is monotone and
  y(X) <= x̄ for x in X). Let Φ' be Φ with G replaced by the constant 0; every remaining node fills
  one slot, so Φ' is a formula, and Φ' = Φ on these points. G(1) = 1 (no constants) and G(x̄) = 0,
  so G has a leaf y_x for each x in Z*; these leaves are below G only, so Φ' has m'_x <= m_x - 1 <= 1
  leaves y_x. Lemma H' on U = Z*: |Z*|/2 <= 1.
  By (K3), c_x <= 2 + [x in Z*], and (K1) gives 1 >= sum 2^(-c_x) >= (k - 2)/4 + 2/8 = (k - 1)/4,
  false for k >= 6.
The three cases exhaust (T1).  QED
Where k = 5 survives (as it must: Lb2(5) = 5): (α2), (α3), (β), (γ) end in (k - 1)/4 <= 1, which
holds with equality at k = 5, and (T2) needs k >= 6. The sp424 k = 5 circuit with 5 gates is case
(α3) with r = m = (2, 2, 2, 3, 3) and sum 2^(-m) = 1 exactly [computed]. At k = 6 Theorem 3 agrees
with the drat-checked UNSAT of sp424 at 6 gates.

## 11. Target 2: what is not done
- 2k - 5 in general: not proved. For formulas (every gate fills at most one slot) whose leaves
  are Q_v, V_vl (l outside S), R_uv, V_uv (u, v in S), with fresh w, w', Lemma H gives
  sum 2^(-m_v) <= 1 with sum m_v <= 2L (L leaves), so 2L >= λ(k) = kq + 2(k - 2^q), q = floor(log2 k)
  (the least sum of k integers m_v with sum 2^(-m_v) <= 1, attained by a complete binary tree;
  standard, [assumed]), i.e. at least ceil(λ(k)/2) - 1 gates: 2, 3, 5, 7, 9, 11 for k = 3..8
  [proved here for that class, given λ; formulas with x-leaves are not covered].
  This equals Lb2 at k = 3..6, and the sp424 optimal circuits at k = 3, 4, 5, 6 are formulas; so a
  bound near 2k must come from how much gate reuse saves (the k = 7 circuit with 10 gates reuses a
  gate with Z = {3, 4, 6}), where the formula bound grows like (k log2 k)/2.
- s = k + 1 (Lb2 >= k + 2): the same counting needs bounds on the zero sets of two reused gates.
  Sketch only, not a proof: with |D| = k and two reused gates G1, G2, restricting to Z(G1), Z(G2)
  as in (γ) gives |Z(G_i) - Z(G_j)|/2 + |Z(G1) ∩ Z(G2)|/4 <= 1 in the sub-cases I looked at, which
  is enough for k >= 7 except in one: G2 below G1 with one of its two consumers outside G1 and
  Z(G1) = Z(G2) of size 4, where the bound is met with equality at k = 7 (3/4 + 4/16 = 1). This
  sketch also uses Lemma K with constant leaves, which is not proved (simplifying constants in a
  DAG moves fan-out between gates). The cases |D| = k + 1, k + 2 with a reused gate were not
  examined. So Lb2(7) >= 9 is not shown.
- The restriction of sp424 Section 6 (drop a vertex v of S) kills one gate per R_v*, Q_v leaf in an
  AND and two per such leaf in an OR, but the all-V optimum at k = 5 kills none for any v; so gate
  elimination by this restriction alone cannot give +2 per step.
