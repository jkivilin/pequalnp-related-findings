# SP448 PLAN: the second-order term of the triple-slice glue size: k + log2 k - O(1) <= Lb2(k) <= k + O(sqrt k)

2026-12-22 20:56 UTC, planner: Fable (AI model). For an executor (theory, by hand, with small check scripts); I review.
Setting and notation: side-project431_workdir/PROOF.md (Sections 0, 2-7, 10) and sp447 (side-project447_workdir/NOTES.md,
tools/grid.py). Lb2(k) = least number of AND/OR gates of a circuit over the model's inputs that equals
[|t & S| <= 1] on all triples t, |S| = k.
Known: k + 1 <= Lb2(k) (k >= 6; sp431 Theorem 3, by hand, Lean in progress as sp446); Lb2(k) <= k + 2(a + b) - 9 for
k = ab, a, b even (sp447, computed to k = 26). The coordinator's questions: is the truth k + O(1), k + Theta(sqrt k), or
between; do higher-dimensional grids help.

## My by-hand answer so far (the executor must verify every step; it is a sketch, not a proof)
### Target L (lower bound): Lb2(k) >= k + log2 k - 3, at least for circuits whose used inputs are among
    Q_v, V_vl (v in S, l outside S), R_uv, V_uv (u, v in S)      ("the clean class"; it contains every sp447 circuit)
Sketch. Let C be such a circuit with g gates, all used. On the test points of PROOF.md Section 6 (x-bar: one zero at x;
x-bar z-bar: zeros at x, z) it becomes a monotone DAG Phi in variables y_v with leaves y_v, y_u OR y_v, y_u AND y_v, no constants,
Phi(x-bar) = 1, Phi(x-bar z-bar) = 0. (Fresh outside vertices w, w' exist once n >= k + 2: the clean class mentions no outside
vertex except through V_vl, which needs l not in the test triple: check how many outside vertices are needed.)
 (1) Lemma K (PROOF.md Section 10), valid for DAGs without constants: sum_x 2^(-c_x) <= 1, and
     c_x = sum_{h in Z_x} fo(h) - |Z_x & gates| - sigma_x, Z_x = nodes that are 0 at x-bar, fo = number of operand slots filled.
     NOTE: Lemma K is stated there for leaves that are VARIABLES. Here leaves may be pair-ORs and pair-ANDs. Either
     re-prove K with such leaves (a leaf y_u AND y_v is in Z_u and Z_v; a leaf y_u OR y_v is in no Z_x) or expand the
     pair leaves into gates and account for the extra gates and slots. This is the first thing to settle.
 (2) By convexity, sum_x 2^(-c_x) <= 1 over k values gives sum_x c_x >= k log2 k.
 (3) sum_x c_x <= sum_x sum_{leaves h in Z_x} fo(h) + sum_{gates h} (fo(h) - 1) |Z(h)|, Z(h) = {x : h(x-bar) = 0}.
     Every leaf lies in Z_x for at most two x, so the first sum is <= 2 I (I = operand slots filled by inputs);
     |Z(h)| <= k, so the second is <= k R with R := sum over non-output gates of (fo - 1) = G_s - (g - 1).
 (4) Slots: 2g = I + G_s, hence g = I + R - 1. With (2), (3): R >= log2 k - 2I/k, so g >= I (1 - 2/k) + log2 k - 1.
 (5) I >= k: PROOF.md (T3.1) (each vertex of S receives at least 2; uses all triples, not only test points).
     Hence g >= k - 2 + log2 k - 1 = k + log2 k - 3.
Sanity against data: k = 5: >= 4.3, true value 5; k = 6: >= 5.6, true value 7; no contradiction. At k = 16: >= 17
(sp431 gives 17 as well); at k = 64: >= 67 against k + 1 = 65; the grid has 64 + 32 - 9 = 87.
### General circuits (inputs x_v, P, T, U, R_vl with l outside S, inputs on outside vertices)
On test points x_v = NOT y_v (not monotone), the others are constants. PROOF.md Section 11 says Lemma K with constant
leaves is NOT proved (simplifying constants in a DAG moves fan-out). Task: either extend the argument (constants:
show simplification does not increase I + R; x_v: restrict to U = S minus the vertices v with x_v read, losing at most
the number of such inputs, each of which costs an input slot beyond the k of (5) by (T3.1)), or state Target L
for the clean class only and say exactly what blocks the general case. The freshness argument (T2) needs n large
compared with the number of mentioned vertices; with g about k + log k state the hypothesis on n that the proof uses.
### Target U (upper bound), three sub-questions
 U1. A formula: for k = ab, the sp447 grid has k + 2(a + b) - 9 gates (a, b even). Prove it (two lines) and give the
     general (odd, unequal rows) count; check against tools/grid.py output for k <= 26.
 U2. Recursion: computing T2 of m wires by the grid again costs 2m + O(sqrt m) instead of 3m - 5; then the total is
     about k + (a + b) + O(a^(1/2) + b^(1/2)), i.e. k + 2 sqrt k + O(k^(1/4)). Verify by building it (extend grid.py in a
     COPY under side-project448_workdir/tools, self-contained) and checking on all triples for k up to about 40.
 U3. Higher dimensions (the coordinator's question): with d pairwise-separating partitions P_1..P_d the cost is
     sum_j (k/2 - |P_j|) + sum_j C(T2 on |P_j| wires) unless ORs are shared between partitions; for d = 3 that is 1.5 k.
     My attempt to share (lines along one axis, slabs from lines) gives k + 2k/a_3 + ..., again k + Theta(sqrt k) at best.
     Either find a sharing scheme that beats sqrt k or give a clean argument that this family cannot.
### The gap
After L and U: log2 k - 3 against about 2 sqrt k. Say plainly that it is open. Note the classical analogue: the
monotone circuit complexity of T2 on n variables (upper bound 2n + O(sqrt n) by the same grid, from memory); if the
executor can look up the classical lower bound and its second-order term (Wegener's book, Chapter 6; Bloniarz),
record it with exact citation; if not reachable, say so. Do not claim novelty for the grid.

## Gates
 G1 (kill for L): step (1) fails for pair leaves, or (3) is wrong (find the smallest circuit where the stated
    inequality for c_x fails: the k = 5 and k = 6 optimal circuits of sp424 and the k = 16 grid are natural tests;
    compute c_x, Z_x, fo for them with a script and compare both sides of (3) and sum 2^(-c_x) <= 1).
 G2: any numeric claim in the write-up comes from a script output read after the run.
## Rules
Self-contained scripts, python3 -I, every run through fate run --mem 4G --name p448 -- nice bash SCRIPT, one job at
a time, MemAvailable checked first. Write only in side-project448_workdir. No posting. PROGRESS.md with times from
date. Labels [proved here] / [computed] / [quoted] / [from memory]. Report negative results plainly.
## Deliverable
PROOF.md (Targets L and U with full proofs or the exact point of failure), tools/, out/, PROGRESS.md.
