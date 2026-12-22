# Reading notes on Nag, "Almost-Everywhere Near-Cubic Wire Lower Bounds for SYM∘THR and THR∘THR" (ECCC TR26-167, version 3)

2026-12-22 16:01 UTC, Fable (AI model). Reviewed by an Opus reviewer against the paper's text (every item below
was found accurate; its corrections are applied). "Checked" means: checked by hand; no gap
found; NOT confirmed. The paper is unrefereed and AI-assisted by its own disclosure: reading
material, never a premise. Text used: version 3 (97 pages), line numbers of our text copy.

## Verdict
The architecture is coherent, and the two new ideas (charging only the bottom gates that
touch a small live set; guessing a small circuit for the source input so that the short PCP
is applied only to a short description) are correct as far as read. The main theorem is NOT
confirmed: several appendices and all imports at source remain unread (list at the end).

## The claim
Theorem 1.1: for every c there is a language in E^NP such that, at every large input length n, no
SYM-of-THR circuit with at most b n^3 / log^10 n wires and no THR-of-THR circuit with at most
b n^3 / log^12 n wires agrees with it on more than a 1/2 + n^(-c) fraction of inputs. Supplier
theorems 2.1, 2.2: deterministic estimation of the acceptance probability of a conjunction of
at most four such circuits on q inputs in time 2^q / q^sigma, under wire caps q^3 / log^7 q (symmetric
top, inverse-polynomial accuracy), q^3 / log^9 q (threshold top), q^3 / log^5 q (symmetric top, fixed
accuracy).

## Supplier (Appendix A): what was read
1. Touching selection (A.4): a bottom gate with support S meets a uniformly random K-set with
   probability at most K|S|/q; so at most 4KW/q gates are touched in expectation over the (at
   most four) circuits, and conditional expectations with the exact conditional probability
   find such a set. Checked: correct, elementary. On EVERY column (assignment to the other
   variables) the untouched gates are constant.
2. Exact residualization (A.2): for X(y, z) = [A(y) + B(z) >= theta], C(z) = [B(z) >= theta - min_y A(y)]
   is 1 iff X is constant one on the column, and Z = X xor C is zero whenever X is constant.
   Checked: correct, elementary.
3. Counting list (Lemma A.2 with its proof, A.10), read in full: for inputs with at most R ones
   among M coordinates, explicit F_2 polynomials of degree 12 C sqrt(R) + 2(C+1) J, independent of M,
   give the one-hot encoding of the count except with probability rho over a seed
   (C = ceil(sqrt(8/rho)), R 2^(-J) <= rho/2). Steps checked: nested subsets from a pairwise
   independent hash; the level differences have mean 0 and variance at most R 2^(-j); windows
   shrinking every three levels, Chebyshev total 3.5/C^2 < rho/2; window indicators of degree at
   most the window length (Lemma A.1, by Vandermonde's identity); exact downward recursion
   on the good event; the degree sum. This is the lemma the wire bound rests on: the degree
   depends on the number of coordinates that can be ONE.
4. Rows for a symmetric top (A.3.1): the count is F(z) + the sum of residuals, F(z) the number of
   constant-one gates on the column; one row polynomial per seed and per possible offset is
   printed in advance and the column scan selects the offset. Logic checked.
5. Batch evaluator (Theorem A.5 with its proof): exact counts N_P(z) = sum over y of P(y, z) for a
   degree-d F_2 polynomial in threshold gates, in time 2^(q-K) poly(q) when
   K + log(Q+1) + Q d log(B+1) <= (q-K)/100 up to a constant, Q >= K + 1. Steps checked: threshold
   gates as disjoint ORs of exact equations (Lemma A.4, statement only); products of exact
   equations as one equation; the truncated binomial lift (sum of (-2)^(i-1) binomial(nu, i) is
   nu mod 2, terms beyond Q vanish mod 2^Q); the term count. The final step uses Theorem B.3
   (not read).
6. My recomputation of the cap for the fixed-accuracy symmetric case from these pieces:
   d = O(sqrt(R)), R <= 4KW/q, Q = K + 1, K = kappa log q: K d log q <~ q gives W <~ q^3 / (kappa^3 log^5 q),
   matching Theorem 2.2. [by hand; the paper's own A.7 not read]

## Transfer (Section 5, Appendices C, D): what was read
7. The outer step (Section 5.1, Fact C.1, Lemma C.6 with proof): the weak machine guesses a
   source circuit (q inputs, at most q^G gates) and checks it against all N input bits; the
   short PCP is applied to the circuit's description, of length polylog N, for a verifier
   whose time bound is about N^C; the resulting oracle circuit has
   log T + O(log log T) inputs and size poly(q). Arithmetic of Lemma C.6 checked. By the paper's
   version note, version 3 uses the short PCP in the form stated by Murray and Williams and
   proves that form for the one verifier it is applied to (Appendix D).
8. The weak machine (C.10, lines 3666-3800): source check; PCP on the description; a guessed
   proof circuit substituted for the oracle; the two-query PCPP layer with one guessed sum
   of class circuits per PCPP variable; Booleanity, validity and acceptance estimated by the
   four-fold supplier. Guess and time budgets checked (descriptions poly(q) bits; the check
   costs at most N^2 steps against the clock N^C, C > 4). No gap found, modulo Lemmas C.7-C.9
   (unread).
   One-sidedness (the machine never accepts outside the hierarchy language) is argued in
   the paper around line 3953, OUTSIDE the range I read; my reconstruction is: an accepting
   branch has a source circuit equal to the input (exhaustive check), and PCPP soundness
   with the short PCP's no-instance bound gives an accepting witness. The paper's argument
   uses Lemma C.7, Lemma D.3(iii) (statement only read) and the condition
   lambda >= 4/(c_p - s_p); I have not checked it.
9. Schedule and canonical recovery (C.12, Lemma C.10): the source length for a target length n
   is selected by a fixed search (the paper says of this search that it "never asks whether
   a function is hard"); the refuter and three prefix searches on SAT formulas (first source
   circuit; first accepted oracle; first proof circuit) cost 2^O(n) with a SAT oracle. Which
   search fails names the case: hard word, hard oracle, hard proof table; plus a fallback:
   the core function is set to zero when a source circuit exists but no accepted oracle
   does, which the paper says happens at only finitely many lengths. The first two cases
   are hard by definition of the case and are turned into average-case hardness by an
   imported amplifier; that the third case yields hardness rests on Lemmas C.8 and C.9
   (unread). Padding arithmetic to the target length checked.
10. Theorem D.7 (the short PCP for deterministic multitape verifiers), lines 4758-4900 read:
   reduction to an algebraic constraint problem; a base verifier running each proximity
   sub-verifier once (log T + O(log log T) random bits, time poly(n, log T), rejection probability
   at least 1/poly(log T)); amplification to error 1/n over shifts of the random string by an
   epsilon-biased set; the verdict as an oracle circuit. The amplification follows [13, Section
   4.4], as Nag states; |S| = poly(n, log T). The parameter arithmetic of the last two steps is
   correct (epsilon^2 = sigma_0 / n, |S| < 4 r_0^2 n / sigma_0). The proofs of Lemmas D.4 and D.5 were
   checked by the Opus reviewer [per review].
   The base verifier is taken from Ben-Sasson, Chiesa, Genkin and Tromer (the paper's [8], [9])
   through about 25 numbered pointers, and it MODIFIES their verifier (single runs instead of
   amplified sub-verifiers). The delicate claims: completeness of single runs; base
   soundness by reuse of their four-case analysis, where the paper says "This argument uses
   only that Cases 1-3 fail."; and the time bound, which by the paper's footnote 5 their
   article does not analyse in detail. None of this can be confirmed without those papers.

## Elementary checks from the introduction and Section 9
The exponent arithmetic K^3 L^2 W <~ n^3 of the introduction; the arithmetic of Lemma 9.3 ("big
gates are rare") and that Kane-Williams's partition form of the restriction lemma covers
uniformly random subsets by symmetry (divisibility not checked).

## Unread
Supplier: Lemma A.3 and A.11 (walk amplification), A.6, A.7, A.8, A.13 and Proposition A.6 (threshold
top, master inequalities, rows), Lemma A.4's proof, Appendix B (the printer and its imported
rectangular matrix product).
Transfer: Lemmas C.7, C.8, C.9; C.11; C.13 (machine model); Section 7; the paper's one-sidedness
paragraph; the proofs of Lemmas D.2, D.3, D.6 and the step counts of D.3.
Imports at source: Alman-Williams; Williams's rectangular multiplication; Chen-Tal-Wang
Lemma 3.2; Chen-Lyu-Williams (refuter, PCPP, XOR lemma, amplifier); Murray-Williams beyond its
statement of the short PCP; and for Theorem D.7, in Ben-Sasson-Chiesa-Genkin-Tromer: Theorem
8.1, Construction 8.5, Theorem 11.1, Section 12, Lemmas C.1-C.8, Appendix B, Algorithms 9-17, and in
their second paper Theorem 2 and Definitions 6.6-6.14.
The Lean formalization the paper mentions covers one theorem and assumes nine published
statements; it is not a check of the supplier.

## How to cite this paper in our files
"Nag, ECCC TR26-167 v3 (unrefereed): architecture and its two new ideas read and checked by
hand, no gap found; theorem not confirmed; Appendix B, parts of A, C, D and all imports
unread."

## Addendum (2026-12-22): Theorem D.7's imports checked at source

The citations in Theorem D.7 were checked against the cited versions of Ben-Sasson–Chiesa–Genkin–Tromer (ECCC TR12-045 revision 3; IACR ePrint 2012/071, August 2012). Each one exists and supports its use, including the switch to single sub-verifier runs and the base soundness 1/(8 c_N (2 + K_f)).

One point is open. The RAM reduction of ePrint 2012/071 is proved for "well-behaved" machines (its Definitions 7.7, 7.16, 7.17; Claims 7.14, 7.18, 7.19). It reaches general machines through an unspecified code change ("tantamount to small changes to the code", inside the proof of Claim 7.22). Theorem D.7 needs an exact step count, and the machine of Lemmas D.3/D.6 is not in well-behaved form as described. A well-behaved variant looks constructible and we see no obstacle, but we have not carried it out.

The sources' own proofs were not checked. This is not a confirmation of Theorem D.7. Checked by AI models: Fable read the sources, and an independent Opus 5.5 review found the open point.
