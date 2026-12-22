# SP401: route 3 of the 397 plan: thin interpolation at width D = 2, weight a = 2
# (is gluing two adjacent slices free up to O(1) when thresholds are free inputs?)

2026-12-21 22:17:55 UTC, Fable (AI model); by hand; reviewed by another AI model (Opus), whose
corrections are applied 2026-12-21 22:48:14 UTC (first version: NOTES-v1.md). OUTCOME: NOT DECIDED. No proof of the
"+O(1)" pattern of sp371 and no counterexample. What is here: the exact question, one lemma
(L1), two remarks (L2 informal, L3), one family worked out, and why counting cannot
settle it. Nothing computed by me; the reviewer's computation is in Section 6.
SCOPE: weight a = 2 only (the 397 plan's target was every weight a). And a = 2, D = 2 says
nothing about Kardes's iff, which needs D around log n - log log n [repo, sp369]; even
"+O(1)" at every weight would only improve the two-layer band bound (sp371 Section 8,
one-way).
Source: side-project371_workdir/NOTES.md (our own experiment; Sections 1-4 read today).
Not re-read: Kardes arXiv 2612.00464, sp348, sp358, sp369.

## 1. The question [repo, sp371 model 2]
n variables. A = a graph on [n] (the weight-2 points where f = 1), B = a set of triples
containing every triple that contains an edge of A. Monotone circuits (AND, OR, fan-in
2) over these free inputs, whose values on the two slices are:
   input                         | on a pair q            | on a triple t
   x_i                           | [i in q]               | [i in t]
   P_i = Thr_2(x minus x_i)      | [i not in q]           | 1
   Q_i = Thr_3(x minus x_i)      | 0                      | [i not in t]
   T = Thr_3(x)                  | 0                      | 1
   U_ik = Thr_1(x minus x_i,x_k) | [q != {i,k}]           | 1
   R_ik = Thr_2(x minus x_i,x_k) | [q disjoint from {i,k}]| [t does not contain {i,k}]
   V_ik = Thr_3(x minus x_i,x_k) | 0                      | [t disjoint from {i,k}]
La2, Lb2 = least size of a circuit correct on slice 2, resp. slice 3; B2 = least size of
one circuit correct on both. sp371: B2 <= La2 + Lb2 + 1 on 730 exact instances, n <= 7.
Question: is B2 <= La2 + Lb2 + O(1) for all A, B? (Or O(La2 + Lb2)? Or is there a family
with B2 / (La2 + Lb2) unbounded?)

## 2. Lemma and remarks [by hand]
L1 (no negation across the two slices). Let J be any monotone function of x.
 (a) If J = [i not in t] on all triples, then J = 0 on all pairs. (For a pair q, the
     triple q + {i} if i is not in q, or any triple above q if it is, has J = 0.)
     The same for J = [t disjoint from {i,k}].
 (b) If J = [i not in q] on all pairs, then J = 1 on all triples (n >= 3: every triple
     contains a pair avoiding i).
 (c) If J = [t does not contain {i,k}] on triples, then J <= [q disjoint from {i,k}] on
     pairs; R_ik attains this. If J = [q disjoint from {i,k}] on pairs then
     J >= [t does not contain {i,k}] on triples; R_ik attains this.
 So P, Q, V, U are already extremal, and R_ik is the only kind of input that carries
 negative information on both slices.
L2 (remark on gluing by rewiring) [by hand, informal]. Take C_a in its minimal
 extension (its inputs Q, V, T set to 0, which keeps it correct on pairs) and let g be
 the function it then computes on triples. Take C_b and evaluate it on pairs with the
 largest inputs L1 allows: C_b(x; P = U = T = 1, Q = V = 0, R). Two constructions are
 correct:
   if g <= B on triples:                      (C_b and T) or C_a,        size La2 + Lb2 + 2;
   if C_b(x; 1, 1, 1, 0, 0, R) >= A on pairs:  C_b' and (C_a or T),      size La2 + Lb2 + 2,
 where C_b' is C_b with P = U = T replaced by 1; Q, V stay inputs. Informally, exchanging inputs cannot do more
 than this, because by L1 the inputs are already extremal; this is a remark, not a
 theorem (it says nothing about circuits that are not built from C_a and C_b).
L3. With Sh(A) = the triples containing an edge of A, and "two-slice circuit" meaning
 a circuit correct on pairs and triples (sp371 keeps this apart from the band):
   B2(A, B) <= B2(A, Sh A) + Lb2(B) + 2,
 by (two-slice circuit for (A, Sh A)) or (C_b and T). Hence
   excess(A, B) <= B2(A, Sh A) - La2(A) + 2.
 [per review] This does NOT reduce the question to B = Sh(A): a proof along L3 would
 need B2(A, Sh A) <= La2(A) + O(1), which is stronger than the question, and
 counterexamples need not have B = Sh(A).
Frame [by hand; second part per review, mem, to be checked]: B2(A, Sh A) <= 2|A| - 1 (the
DNF of edges, positive literals only, correct on both slices). Better: a biclique
cover, an OR over the cover of [(OR over X) AND (OR over Y)] with X, Y disjoint, is exact on both
slices, so B2(A, Sh A) = O(n^2 / log n) for every graph (Chung-Erdos-Spencer / Tuza).
Since La2 is of order n^2 / log n for almost all graphs by counting, the ratio is O(1)
for almost all graphs. The question is about structured graphs with small slice
circuits.

## 3. One family worked out [by hand]
A = the complete graph on [n] minus S, |S| = k (the sp371 extremal family, generalized).
 Slice 2: "q avoids S": the AND of k/2 inputs R_p over a matching of S: k/2 - 1 gates.
 Slice 3: "at most one element of S in t": R_p for each matching pair, and at most one
   matching pair touched, a threshold (m-1 of m) of the inputs V_p: O(k) gates.
 Glue: (i) the AND of R_ik over ALL pairs of S: C(k,2) - 1 gates, correct on both
   slices; (ii) Thr_2 of the n - k variables outside S, positive literals only: O(n - k)
   gates, correct on both slices.
 So B2 = O(min(k^2, n - k)) against La2 + Lb2 = O(k): the ratio is at most about
 min(k, n/k). [per review] It can grow whenever 1 << k << n, with the largest room,
 about sqrt n, at k about sqrt n, IF neither (i) nor (ii) can be beaten. I could not prove a lower bound: the necessary
 condition "the inputs read separate every good point from every bad point" is met by
 O(n) inputs (the x_w for w outside S, and P_i, Q_i for i in S), so input counting
 gives nothing, and a real monotone lower bound with free threshold inputs is needed.

## 4. Why this was not decided
- Proof of "+O(1)": it needs a general gluing construction in which only R-type
  inputs carry negative information across the slices (L1). I found none; the two
  constructions of L2 cover special cases only.
- Counterexample: needs a monotone circuit lower bound in a model with about n^2 free
  threshold inputs; exact search stops near 10 gates (sp371).
- Counting cannot separate: the glued function is the pair (A, B), and its counting
  bound is the sum of the slices' bounds.
Against the plan's criteria: neither success nor kill. The first step as planned
("prove or refute as a theorem") is not achievable by me in a day; what is achievable
is a narrower question, below.

## 5. A narrower question [per review, I agree]
Refuting "+O(1)" needs only an unbounded excess, not a growing ratio. For A = K_n minus
S, |S| = k: setting x_w = 0 for a vertex w outside S turns a two-slice circuit for n + 1
into one for n, so B2 is non-decreasing in n; and it is at most C(k,2) - 1. So
   g(k) := the limit of B2 over n
exists (reached, by symmetry, once n >= k + 4 (C(k,2) - 1) + 3). Every model-2 input is
allowed (L1 is about inputs, not gates; my first version wrongly restricted the glue
to R_ik and positive literals). The question: is g(k) - La2 - Lb2 unbounded in k?

## 6. Computation by the reviewer [computed, reviewer; solver UNSAT, not certified]
sp371's solve_lean encoding with cadical195 (the reviewer's scripts are in its own
scratchpad, not in this workdir; not rerun by me):
- k = 4: La2 = 1, Lb2 = 3, glue = 5 exactly (sizes 1-4 UNSAT at n = 9, 10, 12): g(4) = 5 =
  C(4,2) - 1, excess 1.
- k = 5, n = 12: La2 = 2, Lb2 = 5; the glue search for size <= 8 did not finish in 25
  minutes at 240 s per size. If g(5) = 9 the excess is 2, which would be the first
  instance above sp371's maximum of 1. Open.
