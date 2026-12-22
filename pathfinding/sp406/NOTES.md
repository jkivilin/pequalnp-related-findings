# SP406: the glue excess is unbounded in sp371's model 2 at weight 2

2026-12-22 04:06:56 UTC, Fable (AI model); by hand. Reviewed by another AI model (Opus): Theorem 1 and
the corollary correct (it also checked every input's values on q and b exhaustively for
k = 2..5, n <= 12); Theorem 2 correct after one fix; corrections applied 2026-12-22 04:11:28 UTC
(first version: NOTES-v1.md).
Setting and notation as in sp401/sp402: n vertices, S a set of k of them, A = K_n minus S.
Target h: on a pair q, h = 1 iff q avoids S; on a triple t, h = 1 iff t has at most one
element of S. Monotone circuits (AND, OR, fan-in 2) over the free inputs
x_j, P_j = Thr_2(x - x_j), Q_j = Thr_3(x - x_j), T = Thr_3(x), and
U_jl, R_jl, V_jl = Thr_1, Thr_2, Thr_3 of x minus x_j, x_l.
B2 = least size of a circuit correct on all pairs and triples; La2, Lb2 = the same for
pairs only, triples only.
Labels: [proved here] = by hand, in full below; [computed] = SAT results of sp402 and one
small run here.

## Result
THEOREM 1 [proved here]. For k >= 2 and n >= k^2: B2 = C(k,2) - 1 exactly.
THEOREM 2 [proved here]. For k >= 2 and n >= 2k + 2: La2 = ceil(k/2) - 1 exactly. For k >= 3
and n >= 10k: k - 1 <= Lb2 <= 4k - 7.
COROLLARY. For n >= k^2 the excess B2 - La2 - Lb2 is at least C(k,2) - 5k (positive from
k = 12 on; unbounded), and
the ratio B2 / (La2 + Lb2) is at least (k - 1)/9 for k >= 3 (so it is of order k). With k = floor(sqrt n): the glued circuit needs about n/2 gates
where the two slices need O(sqrt n) each. So "glue <= slice sum + O(1)" is FALSE in model 2,
and so is "glue = O(slice sum)". This answers the question of sp401 (weight 2).
Agreement with data [computed]: g(5) = 9 (sp402, drat-trim checked by the coordinator);
g(4) = 5 (SAT runs of sp401/sp402, not proof-checked; now covered by Theorem 1); k = 3: size 1 UNSAT, size 2 SAT at n = 9 (out/, run
here under fate); La2(5) = 2 and Lb2(5) = 5 (sp402 reviewer) lie in the stated ranges.

## Proof of Theorem 1
Upper bound: the AND of R_ik over all pairs {i,k} of S (sp401 Section 3): C(k,2) - 1 gates.
Lower bound. Remove unused gates first (the size only drops). A circuit with s gates in
which every gate is used reads at most s + 1 distinct inputs (it has 2s input wires in all, of which at least s - 1 come from gates).
Suppose a correct circuit has s <= C(k,2) - 2 gates. Each input mentions at most two
vertices, so at most 2(s + 1) <= 2 C(k,2) - 2 = k^2 - k - 2 vertices are mentioned by the
inputs it reads. As n - k >= k^2 - k, there are two vertices w, w' outside S that no read
input mentions ("fresh").
Fix a pair {i, k} of S and compare the GOOD pair q = {w, w'} (h = 1) with the BAD triple
b = {i, k, w} (h = 0). Values of an input that mentions neither w nor w':
   x_j:   0 on q.
   P_j:   1 on q; 1 on b (every input P is 1 on triples).
   Q_j, T, V_jl: 0 on q (they are 0 on all pairs).
   U_jl:  1 on q; 1 on b (every U is 1 on triples).
   R_jl:  1 on q (q is disjoint from {j, l}); on b it is 0 iff {j, l} is inside
          b = {i, k, w}, i.e. iff {j, l} = {i, k}, since j, l differ from w.
So the only read input that is 1 on q and 0 on b is R_ik. The circuit computes a
monotone function of its inputs; if it did not read R_ik, every read input would be at
least as large on b as on q, so the output on b would be at least the output on q:
0 >= 1, a contradiction. Hence the circuit reads R_ik for every pair {i, k} of S: at
least C(k,2) distinct inputs, so s + 1 >= C(k,2), contradicting s <= C(k,2) - 2. QED
(For k = 2 this gives size 0: the target is R_01, as the sp402 reviewer noted.)
Remark. The bound needs the fresh vertices: for small n cheaper circuits exist (k = 4:
B2(7) = 4, sp402 reviewer), e.g. through the positive threshold on the vertices outside S.
n >= k^2 is sufficient, not necessary: [computed, reviewer] B2 = C(k,2) - 1 already from
n = 6 at k = 3, n = 8 at k = 4, n = 11 at k = 5.
Reconciliation with sp401 Section 3 ("input counting gives nothing") [per review, I
agree]: there the count was of inputs separating EVERY good point from every bad point
at once, which O(n) inputs do (x_w for all outside w, plus P_i, Q_i), and O(n) is at
least C(k,2) when n >= k^2, so that global count cannot give more. The argument here is
local: fewer than C(k,2) read inputs leave two outside vertices unmentioned, and for
those the positive literals are not available.

## Proof of Theorem 2
La2, upper bound: AND of R_p over a perfect matching of S, with one P_i if k is odd:
ceil(k/2) inputs, ceil(k/2) - 1 gates; on pairs it is "q avoids S".
La2, lower bound: a circuit with s <= ceil(k/2) - 2 gates reads at most ceil(k/2) - 1
inputs, mentioning at most 2 ceil(k/2) - 2 <= k - 1 vertices, so (n >= 2k + 2) two fresh outside vertices w, w' exist. For i in S compare
the good pair q = {w, w'} with the bad pair b = {i, w}. An input not mentioning w, w'
that is 1 on q and 0 on b: x_j no (0 on q); Q, T, V no (0 on pairs); U_jl no (b != {j, l}
since w is not mentioned); P_j is 0 on b iff j is in b, i.e. j = i; R_jl is 0 on b iff
{j, l} meets b, i.e. contains i. So the circuit reads P_i or some R_il, for every i in S.
Each input contains at most two elements of S, so at least ceil(k/2) inputs are read:
s + 1 >= ceil(k/2), a contradiction.
Lb2, upper bound: on triples Q_i = [i not in t]. "At most one element of S in t" is the
OR over j in S of A_j = AND of Q_i over i != j. With prefix ANDs p_2..p_(k-1) and suffix
ANDs s_2..s_(k-1) (k - 2 gates each; p_1 = Q_1, s_k = Q_k are inputs), A_1 = s_2,
A_k = p_(k-1), A_j = p_(j-1) AND s_(j+1) for 1 < j < k (k - 2 gates), and k - 1 OR gates:
4k - 7 gates.
Lb2, lower bound: suppose s <= k - 3 gates, so at most k - 2 inputs and at most 2k - 4
mentioned vertices; fresh outside w, w' exist. For an ordered pair (i, k') of distinct
elements of S compare the good triple g = {i, w, w'} with the bad triple b = {i, k', w}.
An input not mentioning w, w' that is 1 on g and 0 on b: x_j no (it is 1 on g only for
j = i, and x_i is 1 on b);
P, T, U no (1 on all triples); Q_j iff j = k'; R_jl iff {j, l} = {i, k'}; V_jl iff
{j, l} contains k' and avoids i. So for every ordered pair (i, k') the circuit reads
Q_k', R_ik', or some V_k'l with l != i. Count incidences with S [corrected per review]: a vertex k'
is served either by ONE input containing k' and no other element of S (Q_k', or V_k'l
with l outside S), or by at least two inputs containing k' (a single R_ik' serves only
i; a single V_k'l with l in S fails for i = l). Let a = the number of vertices served
the first way, I1 = the read inputs with exactly one element of S, I2 = those with two.
Then |I1| >= a and |I1| + 2 |I2| >= a + 2(k - a) = 2k - a, so
|I1| + |I2| >= |I1|/2 + (2k - a)/2 >= k. So s + 1 >= k, contradicting s <= k - 3.
Hence Lb2 >= k - 1.
(The bound n >= 10k covers both existence claims with room to spare.)

## What this does and does not say
- In model 2 (thresholds with at most two variables removed free) gluing two adjacent
  slices at weight 2 can cost far more than the slices: the family is exactly the one
  sp371 flagged for model 1, one level up: the glued function is Thr_2 of x with the k
  variables of S removed, and each pair of S needs its own two-removed threshold.
- One-way consequence for sp371 Section 4: its "if that held in general a two-layer
  band would cost O(s) plus the thresholds" is not available; this family's excess first exceeds
  sp371's maximum of 1 at k = 5 (sp402, n = 11), outside sp371's range n <= 7. Nothing follows about the true
  cost of bands in the real model (where thresholds are computed, and this glued
  function costs O(n) anyway), and nothing about Kardes's equivalence.
- The argument is an input-counting ("who can separate q from b") argument, not a
  monotone circuit lower bound of the hard kind; it works because the inputs are a
  fixed small family. With thresholds removing up to k variables free the family
  becomes trivial again, as sp371 noted for the choice of free thresholds.
