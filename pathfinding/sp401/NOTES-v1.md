# SP401: route 3 of the 397 plan: thin interpolation at width D = 2, weight a = 2
# (is gluing two adjacent slices free up to O(1) when thresholds are free inputs?)

2026-12-21 22:17:55 UTC, Fable (AI model); by hand, not reviewed. OUTCOME: NOT DECIDED. No proof of the
"+O(1)" pattern of sp371 and no counterexample. What is here: the exact question, three
small lemmas [proved here], one reduction, one family worked out, and why neither exact
search nor counting can settle it. Nothing computed today.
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

## 2. Lemmas [proved here]
L1 (no negation across the two slices). Let J be any monotone function of x.
 (a) If J = [i not in t] on all triples, then J = 0 on all pairs. (For a pair q, the
     triple q + {i} if i is not in q, or any triple above q if it is, has J = 0.)
     The same for J = [t disjoint from {i,k}].
 (b) If J = [i not in q] on all pairs, then J = 1 on all triples (n >= 4: every triple
     contains a pair avoiding i).
 (c) If J = [t does not contain {i,k}] on triples, then J <= [q disjoint from {i,k}] on
     pairs; R_ik attains this. If J = [q disjoint from {i,k}] on pairs then
     J >= [t does not contain {i,k}] on triples; R_ik attains this.
 So P, Q, V, U are already extremal, and R_ik is the only kind of input that carries
 negative information on both slices.
L2 (gluing by rewiring is impossible in general). Let C_a, C_b be circuits for the
 slices and g = the function C_a computes on triples. By L1 no substitution of inputs
 that keeps C_a correct on pairs can lower g, and none that keeps C_b correct on
 triples can raise C_b's values on pairs above C_b(x, 0, R, 0, 1). So a glue of the form
 "C_a and C_b with inputs exchanged, plus O(1) gates" works only if g <= B already, or
 if C_b(x, 0, R, 0, 1) >= A on pairs; then B2 <= La2 + Lb2 + 2 by
 (C_b and T) or C_a, resp. (C_b' and (C_a or T)).
L3 (reduction to the shadow). With Sh(A) = the triples containing an edge of A:
 B2(A, B) <= B2(A, Sh(A)) + Lb2(B) + 2, by band(A, Sh A) or (C_b and T). So the question
 is about B = Sh(A): does computing "t contains an A-edge" together with A cost more
 than computing them separately?
Known two-sided frame [by hand]: B2(A, Sh A) <= 2|A| - 1 (the DNF of edges, positive
literals only, correct on both slices), and for a random graph La2 is of order
n^2 / log n by counting, so the ratio B2 / (La2 + Lb2) is at most O(log n) for almost
all graphs. The question is about structured graphs with small slice circuits.

## 3. One family worked out [by hand]
A = the complete graph on [n] minus S, |S| = k (the sp371 extremal family, generalized).
 Slice 2: "q avoids S": the AND of k/2 inputs R_p over a matching of S: k/2 - 1 gates.
 Slice 3: "at most one element of S in t": R_p for each matching pair, and at most one
   matching pair touched, a threshold (m-1 of m) of the inputs V_p: O(k) gates.
 Glue: (i) the AND of R_ik over ALL pairs of S: C(k,2) - 1 gates, correct on both
   slices; (ii) Thr_2 of the n - k variables outside S, positive literals only: O(n - k)
   gates, correct on both slices.
 So B2 = O(min(k^2, n - k)) against La2 + Lb2 = O(k). For k constant the excess is
 O(1) (k = 4: slices 1 + 3, glue at most 5); for k about n/2 both are linear. The only
 window where this family could show a growing ratio is sqrt n << k << n, IF neither
 (i) nor (ii) can be beaten there. I could not prove a lower bound: the necessary
 condition "the inputs read separate every good point from every bad point" is met by
 O(n) inputs (the x_w for w outside S, and P_i, Q_i for i in S), so input counting
 gives nothing, and a real monotone lower bound with free threshold inputs is needed.

## 4. Why this was not decided
- Proof of "+O(1)": by L3 it would be a general construction computing the shadow of a
  graph for free on top of the graph, with only R-type inputs carrying negative
  information across slices (L1). I found none; L2 rules out the obvious kind.
- Counterexample: needs a monotone circuit lower bound in a model with about n^2 free
  threshold inputs; exact search stops near 10 gates (sp371), below the sizes where
  the family of Section 3 separates (k of order sqrt n needs n in the hundreds).
- Counting cannot separate: the glued function is the pair (A, B), and its counting
  bound is the sum of the slices' bounds.
Against the plan's criteria: neither success nor kill. The first step as planned
("prove or refute as a theorem") is not achievable by me in a day; what is achievable
is a narrower question, below.

## 5. A narrower question that might be decidable
For A = K_n minus S with |S| = k and n >= k^3 (so that the positive glue (ii) is useless):
is the least glue size Theta(k^2), or O(k)? An O(k) glue would have to use only the R_ik
(by L1) plus positive literals; a lower bound would be about monotone circuits over
the inputs R_ik computing "all of S absent" on pairs and "at most one of S present" on
triples. On triples this is the complement of the k-vertex clique-edge indicator; a
Theta(k^2) bound would be a first example with excess growing, and it is a clean
combinatorial statement: every such circuit must read R_ik for almost all pairs?
(Not obviously true: Q_i or Q_k detects the pair {i,k} on triples, at the price of a
separator that is 1 on the good pairs.)
