# 350: candidates for the next deep project (Fable plan, 2026-12-18 02:20)

Plan only; nothing executed. Probabilities are my own guesses. Labels: [349] = what I read and checked in
Xiao's paper (arXiv 2612.22450, unrefereed; "no gap found" in our read); [mem] = from memory, to be looked up
first; [hub] = grep of the merged library and board search today.

Hub state for all three candidates [hub]: Defs/ and Library/ have no Tseitin definition (only the open
defs-draft card 810097987478), no Frege system with MOD gates, no counting principle, no "local evaluation";
ProofComplexity/Helpers has pseudo-reduction operators for graph PHP (PseudoReduction, GraphPHPReduction,
FunGraphPHPReduction). Board searches for "Count_q" and "Xiao" return no task; "counting principle" returns
one unrelated prove task. So candidate 1 would not duplicate the hub. MetaComplexity has 16 files mentioning
KT-type notions; I did not read them.

## Candidate 1 (recommended): what Xiao's Proposition 3.2 gives beyond his theorem
Observation [349]: Proposition 3.2 is generic. Any CNF with a "local evaluation" on a subspace of at least
half the dimension gets depth-d AC0[p]-Frege lower bounds. Xiao applies it once. Three concrete extensions,
each conditional on his result:
(i) All primes q != p. His restriction q in {2,3} comes only from width 3: the edge clause OR_a x_{e,a} has
    width q. My idea: for a wide initial clause the violation polynomial is not needed if the operators
    satisfy the LINEAR identity sum_a T_{e,a} = I on U (they do, they are Fourier projections): then
    (1 - B_C) = (1 - B_C) sum_a T_{e,a} is killed term by term by (A.1). So Lemma 3.5 should extend to
    clauses of any width that are "linearly exact" on U, and Theorem 1.1 to every prime q != p (vertex
    clauses stay width 3). To check: degree bookkeeping, and Lemma 4.1 for general q.
(ii) Counting principles. Count_q (no partition of a set of size not divisible by q into q-sets) is the
    classical open target for AC0[p]-Frege, p != q (Buss-Impagliazzo-Krajicek-Pudlak-Razborov-Sgall) [mem].
    Tseitin mod q on a bounded-degree graph should reduce to Count_q by a constant-depth, polynomial-size
    substitution [mem: Buss-Grigoriev-Impagliazzo-Pitassi use such a reduction at low degree]. If the
    reduction is carried out inside the calculus of Section 2.2 with exact size and depth, Xiao's bound
    transfers: Count_q needs size exp(n^(eps/d)). Xiao does not state this.
(iii) Bridge to Pang. A pseudo-reduction operator of degree K for F (as in the hub helpers for PHP) gives a
    local evaluation with V = reduced polynomials of degree <= K and U = those of degree <= K - D; the
    half-dimension condition then says the count of reduced monomials grows by at most a factor 2 over D
    degrees, which holds only near K = n/2. If right, this recovers Pang's Proposition 8.2 from Xiao's 3.2 and
    explains why Xiao needs a different V (a group algebra, where shifts are invertible and nothing grows).
Smallest real progress: a complete by-hand proof of (i) or (ii), stated as conditional on Xiao.
First milestone (2 h): (i) written out with all degrees; the reduction for (ii) defined explicitly and
tested exhaustively on a small graph (a flow violating one vertex equation <-> a q-partition).
What could kill it: the reduction in (ii) may need connectives that cost depth in this calculus; Lemma 4.1
may use q <= 3 somewhere I missed; and everything is conditional on an unrefereed paper.
Probability of something new and correct in 6 h: about 55 percent for (i), 40 percent for (ii), 60 percent
for (iii) as a remark. New = not in Xiao's paper; novelty against the wider literature must be searched first.

## Candidate 2: local evaluations for sparse linear systems mod q (toward random 3-XOR and 3-CNF)
Target: an unsatisfiable system A y = beta over Z/q with 3 variables per equation on an expander, in
characteristic p != q. The operators generalize directly [by hand sketch]: basis indexed by labelings modulo
the row space, shifts twisted by omega^(lambda . potential) for a certificate lambda with lambda A = 0,
lambda . beta != 0. What is missing is the analogue of Lemma 4.1: an equivariant, stable decoder s. Xiao's
graph has long paths that localize every change; an expander has none.
Idea: replace path integration by a local-majority decoder on a tree-like neighbourhood, and the K_b
synchronization by his deletion-robust top eigenvector on the whole constraint graph.
Smallest real progress: a stable decoder for one explicit bounded-degree expander family, or a proof that
none exists with L above log n (which would show the limit of the method).
First milestone: the single-edge case L = 1 on a random 3-regular graph, by computation at n <= 40.
Probability of something new in 6 h: about 10 percent positive, 25 percent for a clean obstruction.

## Candidate 3: thin interpolation at two layers through one function family
Target: the monotone cost of band f a 2 for one explicit family where both slices are cheap, for instance
f = perfect matching on bipartite graphs, a = number of edges of a perfect matching.
Idea: on layers a and a+1 the graphs are a perfect matching plus at most one edge, or have no perfect
matching; the band function there is "contains a perfect matching", and a monotone circuit may be forced to
compute all n single-deletion values. Try to prove an Omega(n s) bound by a restriction to the
all-deletions problem, or find the O(s) circuit.
Hub has band, L3406 and our open question 8635aa6e on 2e45c5225a30 [hub].
Probability of something new in 6 h: about 10 percent; the 348 probe showed small n is uninformative.

## Not proposed
(b) Meta-complexity (Hu-Lu-Oliveira): I have no concrete technical idea and have not read the paper; about
5 percent. (a) with q = p: Tseitin mod p is easy for AC0[p]-Frege by counting [mem], so there is no target.
PHP: onto-functional PHP follows from counting mod p in constant depth [mem], so only the injective form is a
target, and I see no operator construction for it.

## Ranking
1, then 2, then 3. Candidate 1 is the only one where I have a specific step I expect to go through, and it
reaches the classical statement (Count_q) of the line our plan ranks first. Its weakness is that it is
conditional on Xiao; its outputs should be posted as "if Theorem 1.1 holds, then".
