# SP448 PROOF: the second-order term of the triple-slice glue size

2026-12-22, v2, executor claude-opus-5-5 (plan: Fable, PLAN.md). v1 kept as PROOF-v1.md.
Status: AI-proved, AI-reviewed (planner + independent), not refereed. Theorem A's Kraft and slot lemmas are
compiled in Lean; the assembly is a paper proof here; Theorem A's assembly was later also proved in Lean (lean/GlueSlicesK4.lean, see DONE.md). Theorem B is conditional on Sergeev's theorem (statement
checked, proof not).
Labels: [proved here] = full argument below; [checked by script] = tools/*.py, output in out/, read after the
run; [quoted: source] = taken from the named source, not re-derived here; [open] = not settled.

## 0. Summary
Setting and notation as in sp431 PROOF.md Section 0: n vertices, |S| = k, target f(t) = [|t ∩ S| <= 1] on
triples, inputs x, P, Q, T, U, R, V, fan-in-2 AND/OR gates, Lb2(k) = least size of a correct circuit.

| statement | status |
|---|---|
| A. every correct circuit has >= k + log2 k - 3 gates (k >= 5, n >= 3k); beats sp431's k + 1 from k = 17 | [proved here]; its Kraft and slot lemmas are compiled in Lean [quoted: sp431/lean/GlueSlicesK3.lean] |
| B. circuits reading no x_v (v in S): >= k + sqrt((k-2)/6) - 25/12 gates; all circuits: >= k + sqrt((k-2)/6) - 37/12 (exact form in 3.2) | [proved here] from Sergeev's T2 lower bound [quoted, statement checked at source, proof not]; B_xfree and the combined bound beat A from k = 395, B_gen alone from 402, the 37/12 form from 498 [checked by script] |
| U1. sp447 grid size = k + (o_r + o_c)/2 + 2(a + b) - 9 (o = rows/columns of odd size); k + 2(a + b) - 9 for a, b even, k = ab | [proved here], [checked by script] for all a, k <= 48; equal to sp447 grid.out for k <= 26 |
| U2. recursive grid: Lb2(k) <= k + 2 sqrt k + O(k^(1/4)) | [proved here]; circuits [checked by script] |
| U4. multipartite scheme (adapted from Krapivin-Przybocki-Subercaseaux): Lb2(k) <= k + sqrt(2k) + O(k^(1/3)) | [proved here]; circuits [checked by script]; new best sizes at many small k (Section 5) |
| U3. higher-dimensional grids | partial (Section 6): a leaf-slot count for the naive variant, a heuristic for sharing; given B nothing beats k + Omega(sqrt k) |
| The gap | unconditional: k + log2 k - 3 <= Lb2(k) <= k + sqrt(2k) + O(k^(1/3)). With Sergeev's theorem: Lb2(k) = k + Theta(sqrt k); constants 1/sqrt 6 ~ 0.41 vs sqrt 2 ~ 1.41 [open] |

Gate G1 (kill test for Target L): Lemma K as literally read in the plan (pair-OR leaves not counted as
splitters) is FALSE for circuits with R leaves; the corrected version (each R_uv is a splitter at u and v)
holds and costs nothing in inequality (3). Details in Section 2.1. Not a kill.

## 1. Common tools [proved here unless marked]
### 1.1 Slot identity
Let C have g gates, all used (delete unused gates first: the function is unchanged and g only drops, so a
lower bound for the pruned circuit is one for C). D = read inputs, fo(h) = number of operand slots filled
by h, I = sum_{a in D} fo(a) (input slots), R = sum over non-output gates of (fo(h) - 1) >= 0 (every
non-output gate is used, so fo >= 1; the output fills no slot, sp431 Section 2). Counting the 2g slots:
2g = I + (R + g - 1), so
    g = I + R - 1  >=  I - 1.                                                                 (1.1)
[quoted: Lean `Dag.sum_fanout_le` (GlueSlicesK3.lean l. 3828) proves the needed direction I + R <= g + 1.]

### 1.2 Freshness
Lemma F. Let k >= 4, L a number, and C correct with g <= L - 1 gates, all used. If
n >= max(2(L - 1) + 6, k + L + 2), there are w != w' outside S mentioned by no input of D.
Proof (sp431 Section 3 with other constants). |D| <= I = g + 1 - R <= g + 1 by (1.1).
Let M = union of verts(a), a in D, |M| <= 2|D|. If |M ∩ S| <= k - 3, take p1, p2, p3 in S - M and two
outside y, z with x_y, x_z not in D (possible as n - k - |D| >= 2); every a in D has a(g) <= a(b) for
g = {p1, y, z}, b = {p1, p2, p3} (sp431 Section 3 case list), so 1 = C(g) <= C(b) = 0, impossible.
So |M ∩ S| >= k - 2, |S ∪ M| <= |M| + 2 <= 2g + 4 <= n - 2, and w, w' exist.  QED
[checked by script, out/bounds.out]: for L = the larger of the bounds A, B below, n = 3k satisfies the
hypothesis for every 5 <= k <= 10^6; for k > 10^6 by hand: L <= k + sqrt k, and 3k >= 2k + 2 sqrt k + 4,
3k >= 2k + sqrt k + 2 hold for k >= 12.

### 1.3 Test points and the input table
With w, w' fresh, for V a subset of S and X a subset of V with |X| in {1, 2} let t_X = X ∪ {w, w'} if
|X| = 1, X ∪ {w} if |X| = 2, and y_u = [u not in X] (u in V). Write x̄ for X = {x}, x̄z̄ for X = {x, z}.
Correctness gives C(x̄) = 1, C(x̄z̄) = 0 (x != z in V). Let W = {v in S : x_v in D}. For V a subset of S - W
the inputs take these values on the test points of V (direct from Lean `Inp.val`):
  x_j: 0 (j not in V, j != w, w');   P_j, T, U_jl: 1;   Q_j: y_j if j in V, else 1;
  R_jl: y_j OR y_l if j, l in V, else 1;   V_jl: y_j AND y_l if j, l in V; y_j if only j in V; else 1.

### 1.4 Server count (sp431 (3a), (T3.1), restated for any correct circuit)
Lemma S. k >= 3, w, w' fresh: |D| >= k + |W|.
Proof. sp431 Section 4: the servers of (i, v) (inputs a with a(t_{i}) = 1, a(t_{iv}) = 0, which exist by
monotonicity) are Q_v, R_iv and the V-inputs containing v but not i. Give each a in D with E_a = verts(a)
∩ S nonempty 2/|E_a| to each element of E_a. For v in S: if a single input serves every (i, v), it is Q_v
or V_vl with l outside S (R_iv fails at another i since k >= 3; V_vu with u in S fails at i = u) and gives
2; otherwise two serving inputs give >= 1 each. x_v is no server and gives another 2. So v receives >= 2,
and >= 4 if v in W; the total given is <= 2|D|.  QED

### 1.5 Lemma D (constant propagation)
Let Ψ be an AND/OR DAG with all gates used, some leaves marked constant. Propagate syntactically
(AND(0, φ) = 0, AND(1, φ) = φ, OR(1, φ) = 1, OR(0, φ) = φ, both constant: evaluate). A gate is dead if it
gets a constant operand (then it becomes a constant or is bypassed), alive otherwise. If the output is
not turned into a constant, then #dead >= κ := number of slots filled by constant leaves.
Proof. Every slot filled by a constant (a constant leaf, or a dead gate turned constant) lies in a dead
gate. A bypassed gate holds exactly one such slot, a constant dead gate at most two. A constant dead gate
is not the output and is used, so it fills >= 1 slot, all constant. Hence
κ + #const <= κ + sum_{const} fo = #constant slots <= 2 #const + #bypassed, i.e. κ <= #dead.  QED
[checked by script: tools/general.py part A, 180129 random DAGs with non-constant output, out/general.out.]
After propagation and pruning, the rebuilt circuit Φ' has g' <= g - κ gates and agrees with Ψ on every
point where the constant leaves have their marked values.

## 2. Theorem A: Lb2(k) >= k + log2 k - 3 [proved here]
### 2.1 The Kraft lemma with pair leaves (plan step (1); gate G1)
On the test points of V (Section 1.3), R_uv (u, v in V) is the function y_u OR y_v. The covering walk of
sp431 (H2) can end at such a leaf: it is 1 at ū and at v̄ and 0 at ūv̄. So R_uv must be counted as a
splitter of the pair (u, v), i.e. c_x = c'_x + ρ_x, where c'_x = number of OR gates whose operands differ at
x̄ and ρ_x = number of R_uv in D (u, v in S) with x in {u, v}. With this c_x, sum_x 2^(-c_x) <= 1: expand
each R_uv, V_uv leaf into an OR/AND gate on variable leaves and apply sp431 Lemma K (K1) [quoted: sp431
PROOF.md Section 10]; for constants and arbitrary V the statement is compiled in Lean as `kraft_live`
(splitters: R_jl with j, l in S at j and l, and OR gates with both operands live on V)
[quoted: sp431/lean/GlueSlicesK3.lean l. 3888; GlueSlicesK3.out lists only propext, Classical.choice,
Quot.sound; not recompiled here].
G1 test [checked by script, tools/kgate.py, out/kgate.out]: with c' alone, sum 2^(-c'_x) = 3, 2, 2, 1.75 for
the sp424 circuits k = 3, 4, 6, 7 (all have R leaves): the literal reading fails. With c = c' + ρ the sum
is <= 1 on all 29 circuits (6 sp424 certificates, best sp447 grid for k = 4..26); the identity
c'_x = sum_{h in Z_x} fo(h) - |Z_x ∩ gates| - σ_x (sp431 (K2)) holds exactly on all 29.

### 2.2 The slot bound (plan step (3), corrected)
Let V = S - W, |V| >= 3. For x in V let Z_x = wires with value 0 at x̄. A splitter gate at x is 1 at x̄
with exactly one operand in Z_x; a gate in Z_x has at least one operand in Z_x. So
    c'_x <= sum_{h in Z_x} fo(h) - |Z_x ∩ gates|,      c_x <= that + ρ_x.
Constants are handled by liveness: call a wire live if it is 1 at some ȳ, y in V, and count as splitters
only the R_uv (u, v in S, at u and v) and the OR gates with both operands live. K1 still holds: on the
walk of sp431 (H2) every node is 1 at x̄, the stopping OR gate has one operand 1 at x̄ and the other 1 at
z̄ (both live), and by the table an input can stop the walk only if it is R_xz; Hansel's count (H3) is
unchanged. For the bound: a live gate h in Z_x has a live operand in Z_x (a live AND has both operands
live; a live OR in Z_x has both operands 0 at x̄ and one of them live), and a splitter at x has exactly
one operand in Z_x, which is live. So c'_x <= sum over live inputs a in Z_x of fo(a) + sum over live
gates h in Z_x of (fo(h) - 1). By the table a live input that is 0 at x̄ contains x (x_j with j not in V
is never live), so it lies in Z_x for at most 2 values of x; R_uv lies in no Z_x and adds ρ at <= 2
vertices. Summing over x in V:
    sum_{x in V} c_x <= sum_{a in D} 2 fo(a) + |V| R = 2I + |V| R.                              (2.1)
[quoted: Lean `cx_le` (l. 3937) is the per-vertex form c_x <= |D_x| + sum_{live q, 0 at x} (fo(q) - 1),
under the hypothesis that no x_j with j in V is read; summing it over V gives (2.1).]
[checked by script: (2.1) and the per-vertex form on 120 constructed circuits with x_v inputs and
constant junk, tools/general.py, out/general.out; and on the 29 circuits of 2.1 for V = S.]

### 2.3 End of the proof
Theorem A. Let k >= 5, n >= 3k. Every correct circuit has g >= k + log2 k - 3 gates.
Proof. Suppose g < k + log2 k - 3; prune; by 1.2 fresh w, w' exist. Let w := |W|.
(i) By Lemma S and (1.1): g >= I - 1 >= |D| - 1 >= k + w - 1.
(ii) If k - w >= 3: from sum_V 2^(-c_x) <= 1 and convexity (|V| 2^(-mean c) <= sum 2^(-c_x)),
sum_V c_x >= |V| log2 |V|; with (2.1), R >= log2 |V| - 2I/|V|; with (1.1) and I >= k + w (Lemma S),
    g >= I (1 - 2/(k - w)) + log2(k - w) - 1 >= (k + w)(1 - 2/(k - w)) + log2(k - w) - 1
      =  k + log2(k - w) - 3 + w (k - w - 4)/(k - w).
For w = 0 this is k + log2 k - 3. For 1 <= w < log2 k - 2 (so k >= 9 and k - w > k - log2 k + 2 >= 7), using
-log2(1 - u) <= u / ((1 - u) ln 2): log2 k - log2(k - w) <= w / ((k - w) ln 2) <= w (k - w - 4)/(k - w), since
k - w >= 4 + 1/ln 2. For w >= log2 k - 2, (i) gives g >= k + log2 k - 3. Either way a contradiction.  QED
[checked by script, out/bounds.out]: the minimum over w of ceil(max((i), (ii))) equals ceil(k + log2 k - 3)
for every 5 <= k <= 20000 (A_gen = A_xfree column; no exception).
Values: ceil(k + log2 k - 3) = 5, 6, 7, 8 at k = 5..8 (not above the known Lb2(5) = 5, Lb2(6) = 7, nor above
sp431's k + 1: no contradiction, no gain); 19 at k = 17
(sp431: 18), 34 at k = 32, 67 at k = 64, 104 at k = 100, 1007 at k = 1000. First k where A beats sp431's
k + 1: k = 17 [checked by script].
Note on the plan's route: the plan bounded I >= k by (T3.1) and expanded only the clean class. The
constant-propagation route (Lemma D, then the weight argument on the simplified DAG) also works and gives
g >= κ + k + log2(k - w) - 3, which is weaker for w >= 1; both are checked in out/general.out (columns
gL and thmA).

## 3. Theorem B: k + Omega(sqrt k), conditional on Sergeev's theorem
### 3.1 The quoted theorem
[quoted: I. S. Sergeev, On the complexity of monotone circuits for threshold symmetric Boolean functions,
Diskretnaya Matematika 32(1) (2020) 81-109, doi:10.4213/dm1547; English: Discrete Math. Appl. 31(5)
(2021) 345-366. Abstract (mathnet.ru): the monotone {∨, ∧} complexity of the threshold-2 function is
2n + Θ(sqrt n). Exact constant as quoted by A. Krapivin, B. Przybocki, B. Subercaseaux, Near-optimal
encodings of cardinality constraints, arXiv:2603.28954v2, Section 3.4: "every monotone boolean circuit for
T2(x1, ..., xn) has at least 2n + sqrt((2n - 4)/3) - 19/6 gates".] I did not read Sergeev's proof (Russian
journal paper, not on arXiv). Status: Sergeev, Thm 2(ii), p. 86, for all n: C(T2^n) >= 2n + sqrt((2n - 4)/3)
- 19/6; statement confirmed at source (Diskr. Mat. 32(1):81-109, free on Mathnet; checked by the independent
reviewer and by me in its text); proof unchecked. English translation: Discrete Math. Appl. 31(5) (2021)
345-366. KPS report that a different bound of the same paper (single-level circuits) was stated with an
error and corrected by the author; Thm 2(ii) is not affected by that remark.

### 3.2 Transfer [proved here]
Let V = S - W, |V| = k - w >= 2, and C pruned with fresh w, w'. On the test points of V mark the inputs
whose entry in table 1.3 is a constant; κ >= w since each x_v, v in W, is read and is constant 0. Lemma D gives Φ' with
g' <= g - κ <= g - w gates whose leaves are y_u, y_u OR y_v, y_u AND y_v (u, v in V) and Φ'(x̄) = 1,
Φ'(x̄z̄) = 0. Its De Morgan dual Ψ(z) = NOT Φ'(NOT z) has leaves z_u, z_u AND z_v, z_u OR z_v, is monotone,
0 at every e_x and 1 at every e_x + e_z; so Ψ = T2 on all of {0,1}^V (weight 0 by monotonicity, weight >= 2
above some e_x + e_z). Expanding the p pair leaves gives an ordinary monotone circuit for T2 on k - w
variables with g' + p gates. Every leaf node is read, so p <= I' = g' + 1 - R' <= g' + 1 by (1.1) for Φ'.
Hence 2g' + 1 >= 2(k - w) + sqrt((2(k - w) - 4)/3) - 19/6, i.e.
    g >= w + g' >= k + sqrt((k - w - 2)/6) - 25/12,        and by 2.3(i) g >= k + w - 1.
For circuits reading no x_v (w = 0): Lb2 >= k + sqrt((k - 2)/6) - 25/12. For all circuits:
Lb2(k) >= min_w ceil(max(k + w - 1, k + sqrt((k - w - 2)/6) - 25/12, bound 2.3(ii))) [n >= 3k, k >= 5].
Simplified: if w > sqrt(k/6), the first term gives >= k + sqrt(k/6) - 1; if w <= sqrt(k/6) and k >= 10,
concavity gives sqrt((k-2)/6) - sqrt((k-w-2)/6) <= w / (2 sqrt(6 (k - w - 2))) <= 1. So every correct
circuit has >= k + sqrt((k - 2)/6) - 37/12 gates (k >= 10, n >= 3k).
### 3.3 Values [checked by script, out/bounds.out]
B_xfree (no x_v) and the combined general bound beat A from k = 395; B_gen alone from k = 402; the
simplified k + sqrt((k - 2)/6) - 37/12 from k = 498. Combined general bound minus k: 11 at k = 1000, 17 at 2000, 27 at 5000,
39 at 10^4, 127 at 10^5, 407 at 10^6. The w-loss is at most 1 at the listed k (B_gen vs B_xfree).
The factor 1/2 (sqrt((k-2)/6) instead of sqrt((2k-4)/3)) comes only from p <= g' + 1; whether pair leaves
can be bought for free in the second-order term is [open].

## 4. Target U1, U2 [proved here; checked by script]
U1. sp447's circuit: a row of r vertices costs ceil(r/2) - 1 gates (pair NORs ANDed), T2 of m >= 2 wires by
the running chain costs 3m - 5 (first AND and first OR, then per further wire 2 gates for the T2 update
and 1 for the running OR, the OR not after the last wire; m = 2: one gate), one final gate. With a rows and b columns (a, b >= 2), sum_i ceil(r_i/2) = (k + o_r)/2:
    size = (k + o_r)/2 - a + (k + o_c)/2 - b + (3a - 5) + (3b - 5) + 1 = k + (o_r + o_c)/2 + 2(a + b) - 9,
k + 2(a + b) - 9 when k = ab with a, b even. [checked by script: asserted for every a in 2..k/2 and
every 4 <= k <= 48, tools/upper.py; the sp447 column of out/upper.out equals sp447 grid.out for k <= 26.]
U2. T2 of m wires by a grid on the wires: (m - a') + (m - b') + T2(a') + T2(b') + 1 (with the OR of all m
wires as well: rows by the S2 variant). With H(m) := T2cost(m) - 2m: H(m) <= a' + b' + H(a') + H(b') + 1,
so H(m) = 2 sqrt m + O(m^(1/4)) (this is Adleman's classical 2n + 2 sqrt n + O(n^(1/4)), first printed by
Bloniarz, PhD thesis, MIT 1979 [quoted: KPS Section 3.4]). Top level with even margins (k even; full 2x2 blocks covering all row and column pairs,
plus one domino if k = 2 mod 4: o_r + o_c <= 2; this needs k/4 blocks to meet all a/2 row pairs and b/2
column pairs, i.e. only k >= 2 max(a, b), e.g. a = b = 2 ceil(sqrt(k)/2) and k >= 2a; odd k
by Lb2(k) <= Lb2(k + 1) [quoted: sp424 NOTES.md Section 6]):
Lb2(k) <= k + 1 + a + b + H(a) + H(b) + 1 = k + 2 sqrt k + O(k^(1/4)) with a = b = 2 ceil(sqrt(k)/2).
Measured [checked by script]: recursion pays off only for large rows (gridR < gridChain first at k = 46,
66 vs 67); k = 100: 131, k = 1000: 1093, k = 10^4: 10261 (counted, not evaluated for k > 1000).

## 5. Target U4: the multipartite scheme [proved here; adapted, construction quoted]
[quoted: KPS arXiv:2603.28954v2, Theorem 6 and Appendix A.2 (the multipartite scheme is theirs): classical monotone T2 in
2n + sqrt(2n) + O(n^(1/3)) gates via a complete p-partite graph.] Adaptation to the model: assign the k
vertices of S injectively to edges of a graph G; v_i := OR of the elements on edges at i (free pair ORs:
ceil(deg_i/2) - 1 gates). Two distinct edges cover >= 3 vertices, one edge 2, so T2(z) = T3(v). For G
complete multipartite with parts P_1..P_p, an edge never lies inside a part, so
T3(v) = OR_j T2(v | P_j) OR T3(u_1, ..., u_p), u_j = OR(v | P_j). Cost:
    k + o/2 - |V(G)| + sum_j S2(|P_j|) + T3(p) + p,     o = number of odd-degree vertices,
S2(q) = cost of (OR, T2) of q wires <= 2q + 2(a' + b') - 8 (one grid level), T3 by a chain <= 5p.
Asymptotics: p = ceil(k^(1/6)) + 1, q even and minimal with C(p, 2) q^2 >= k. Start from all edges (degrees
(p - 1) q, even), delete edge-disjoint triangles {(i, a), (j, b), (l, a + b mod q)} of disjoint part
triples (floor(p/3) q^2 of them, enough once q >= 10p/3) and at most two more edges: o <= 4; vertices left
without edges are dropped. Then |V| <= pq <= sqrt(2k)(1 + 1/(p - 1)) + 2p, and the total is
k + sqrt(2k) + O(k^(1/3)).
Built circuits [checked by script, tools/upper.py, out/upper.out, seed 448; edge sets by hill-climbing on the
exact count; the count of each built circuit is asserted equal to the cost formula]: correct on all triples
for k <= 20 and on all X = t ∩ S (|X| <= 3) for k <= 48; for large k the weight-<= 2 check (equivalent, by
monotonicity and De Morgan) ran only at k = 100, 200, 500, 1000. Best sizes found (min of sp447, even grid, recursive grid,
multipartite, this run) against sp447 and the Lean chain 2k - 5 + k % 2 [quoted: sp422]; best known upper
bound = min(built, chain):
 k:     9  10  11  12  13  14  15  16  17  18  19  20  22  24  26  27  32  40  48
 built:14  16  17  17  20  22  22  23  27  28  29  31  33  35  38  38  45  57  65
 sp447:15  16  18  19  22  22  23  23  27  28  30  31  34  35  40  42  47  59  67
 chain:14  15  18  19  22  23  26  27  30  31  34  35  39  43  47  50  59  75  91
So Lb2(12) <= 17 (was 19), Lb2(27) <= 38 (was 42), Lb2(48) <= 65. At k = 10, 2k - 5 = 15 stays best; at
k = 7 this run found 11 (an earlier debug run with another seed found 10 = sp424's value).
Large k [checked by script (weight <= 2) at k = 100, 200, 500, 1000 only; counted only at 2000, 5000, 10^4]: multipartite 130, 242, 572, 1092, 2132,
5189, 10266 against the recursive grid 131, 245, 569, 1093, 2127, 5191, 10261 at k = 100, 200, 500, 1000,
2000, 5000, 10^4. The asymptotic advantage (sqrt 2 vs 2 in front of sqrt k) is NOT visible up to 10^4: the
O(k^(1/3)) term (per-part S2 overhead and T3) dominates there.

## 6. Target U3: higher-dimensional grids [partial]
(a) [proved here, trivial] Naive variant only: a d-dimensional grid whose d coordinate partitions are read
from scratch puts every vertex of S into d leaf inputs with at most two S-vertices, so I >= dk/2 and by (1.1)
g >= dk/2 - 1 (1.5k - 1 for d = 3). This is a leaf-slot count for that variant, not a statement about
sharing schemes.
(b) [heuristic, not proved] Sharing (lines along one axis, slabs from lines, as in the plan) seems to need T2
inside the lines or an extra separating partition. The only rigorous limit is Theorem B (conditional): no
scheme of any kind beats k + sqrt((k - 2)/6) - O(1).
(c) The construction that does improve the constant is a graph scheme, not a higher-dimensional grid: the
grid is G = K_{a,b} (|V(G)| = a + b >= 2 sqrt k), the complete multipartite graph reaches |V(G)| ~ sqrt(2k)
(Section 5). "Cost k + |V(G)| + lower order" is the accounting of that construction, not a lower bound for
graph schemes; whether any scheme beats k + sqrt(2k) - o(sqrt k) is [open].

## 7. The gap and what is open
- Unconditional: k + log2 k - 3 <= Lb2(k) <= k + sqrt(2k) + O(k^(1/3)) (asymptotic), with exact best
  values in Section 5 for k <= 48.
- Given Sergeev's theorem: Lb2(k) = k + Θ(sqrt k), with k + sqrt((k - 2)/6) - 37/12 below and
  k + sqrt(2k) + O(k^(1/3)) above. The constants are [open]; the lower one loses a factor 2 in the
  transfer (Section 3.3).
- The classical analogue [quoted: Sergeev 2020, Thm 2(ii), p. 86 (DMA 31(5) 345-366 in translation); KPS
  2026, Thm 6 / App. A.2]: monotone complexity of T2 on n variables is 2n + Θ(sqrt n), lower
  2n + sqrt((2n - 4)/3) - 19/6 for all n, upper 2n + sqrt(2n) + O(n^(1/3)) (KPS's multipartite scheme),
  improving Adleman's 2n + 2 sqrt n + O(n^(1/4)) (first printed by Bloniarz, PhD thesis, MIT 1979).
  The grid decomposition and its recursion are Adleman's; the multipartite scheme is KPS's; what is done
  here is only their transfer to the model with free pair inputs, and the transfer of Sergeev's bound.
  Wegener's book was not reachable (ECCC served a maintenance page; the Dortmund page returned HTTP 500).
- Not done: exact Lb2(7); Lean statements of Theorems A, B (A's two counting lemmas are in Lean already;
  missing: Lemma S for general circuits, convexity, assembly); checking Sergeev's proof.

## 8. Deviations from the plan
- Target L for all circuits, not only the clean class: the Lean `kraft_live`/`cx_le` route (pointed out by
  the coordinator during the run) handles constants by liveness and needs only "no x_j read for j in V";
  x_v inputs are handled by V = S - W plus Lemma S. Lemma D (constant propagation) is still needed for
  Theorem B.
- The literature search changed the answer: the order is Θ(sqrt k) given Sergeev's theorem; Theorem B
  and the multipartite scheme were not in the plan.
- Labels follow the coordinator's set ([proved here] / [checked by script] / [quoted] / [open]).

## 9. Files and runs (all python3 -I under fate run --mem 4G --name x448; MemAvailable 21-25 GB before each)
- tools/kgate.py -> out/kgate.out (gate G1, 29 circuits; 2.3 s)
- tools/general.py -> out/general.out (Lemma D on 180129 random DAGs; 120 constructed correct circuits with
  x_v peeling and constant junk, all checks; 2 s)
- tools/upper.py -> out/upper.out (U1, U2, U4, k = 4..48 and 100..10^4; 11 s, out/upper.err)
- tools/bounds.py -> out/bounds.out (bound tables, crossovers 395 / 402 / 498, freshness for 5 <= k <= 10^6; 1 s)
Fetched (untrusted, scratchpad ex448/): arXiv:2603.28954v2 PDF; mathnet.ru abstract of Sergeev 2020 read
through the web fetcher. Sergeev's full text: the reviewer's copy, scratchpad rev448/dl_sergeev/ (Thm 2
read there, p. 86).
