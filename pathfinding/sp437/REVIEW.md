# SP437: adversarial review of PROOF.md (planner's review, Fable)

2026-12-22 20:14:01 UTC. Read: Section 0, Section 3 in full (Lemmas W, T, S with proofs and the check summaries), Section 4
in full (E1, E2, the per-offset polynomial, the algorithm, the accounting). Section 6 (the transfer)
judged from Section 0 and the coordinator's description: it is sp429's Section 6 with the class
replaced; I did not re-read it line by line. Sections 1, 2, 5, 7 not read beyond what is quoted to
me. By hand; I did not run the check scripts. I planned this project: an independent review is
still needed.

## Verdict
No error found in T1w's proof. The new lemma is correct as far as I can check and is BETTER than
the one I planned. One observation changes how the result should be described (item 4): the
"sparse input" aspect is not what makes it work.

## 1. Lemma W, Lemma T: correct
W: the matrix of binomials on a window factors into two unitriangular matrices (Vandermonde), so
any function on a window of Lw + 1 consecutive weights is a combination of e_0..e_Lw over F_2.
T: the count of tuples (C(m, j) j^kk q^j, j <= kk/2 distinct indices), the two regimes of
rr = 2 e mu / kk, Markov at delta^2 >= 16 (e mu kk/2 + kk^2/4), and (5 sqrt(kk mubar) + 2kk)^2 >= that
because 25 >= 8e. I rechecked each inequality. Monotone in mu, as needed.

## 2. Lemma S: correct; two claims the coordinator flagged
- "The same failure set for every target function": true. Bad_x is the event that some level
  weight w_j deviates from its mean by delta_j or more; it is defined from x and the seed
  only. On its complement the recursion returns the EXACT one-hot vector of w_j at every level
  (induction: exactly one u has E_(j+1)(u) = 1, namely u = w_(j+1); the window I_j(w_(j+1))
  contains w_j because |w_j - lambda_j w_(j+1)| < delta_j + lambda_j delta_(j+1)), and the output is
  phi(w_0) through one window polynomial for phi. So every phi is right off the same Bad_x.
- "Degrees add": true. E_j(v) is a sum of products E_(j+1)(u) times one window polynomial, so
  deg E_j <= deg E_(j+1) + (window length at level j); no doubling as in sp429's Lemma 4.2, because
  the lower level is consulted once (one-hot) rather than at theta + delta and theta - delta.
- The sample: U_j = positions with hash value below n_j, nested in j; for a fixed x the
  indicators over its support are kk-wise independent Bernoulli(n_j / p). Correct (needs kk <= p).
- The degree bound: V_J <= 8 kk; lambda_j < 16 kk/(kk - 1); the sum of the deltas; kk J <= kk + 0.3753
  sqrt(kk R) (I rechecked 0.2654 sqrt(2) = 0.3753). Correct.

## 3. E1, E2, the per-offset polynomial, the algorithm: correct
E1: conditional expectations with the exact conditional probability. E2: C_i(w) = [B_i(w) >=
theta_i - min_v A_i(v)]; (a)-(d) hold; the top count is F_j(w) + (residual count over touched gates).
Per offset vector one polynomial and one batch evaluation; the offset actually used is
computed exactly for each column from ALL bottom gates and selects the table afterwards. The
bucketed atoms (X_i per live assignment, C_i independent of it) are exact off the dirty pairs,
whose fraction is at most 2/n + n^2/N. Error total 3/n. Accounting: degree, amplifier, inner
dimension below N^0.172 for L >= 2^46, at most (n^3 + 1)^3 offset vectors (a polynomial factor
against a saving of n^(log n)). No error found.

## 4. Observation: sparsity is moot here; what matters is the reduction to touched gates
In the algorithm the variables of the polynomial for circuit j are the residuals of its
TOUCHED gates only, R_j of them, padded to a prime p_j <= 2 max(R_j, kk). So the input has about R_j
variables in all, and "weight at most R" holds trivially. sp429's Lemma 4.2 on these variables
would already give degree O(sqrt(kk R_j)). The wire bound therefore comes from E1 + E2 (few gates
are touched; untouched gates contribute an exact offset), not from a sparse-input polynomial.
Lemma S still earns its place: it handles every offset function with ONE failure set and has
additive degree, which simplifies the error analysis. But the write-up and any public wording
should not present "a sparse-input lemma" as the key new ingredient; my plan was wrong to
expect that it was needed. (In Nag's paper sparsity matters because his lists run over a
common pool of all gates; here the pool is cut down first.)

## 5. Transfer and statement
T2w as stated (one of two fixed languages in E^NP has no simple-edge SYM-of-THR circuits with
m^3 / log^11 m wires for infinitely many m) is what sp429's Section 6 gives with the wire count as
the syntactic test: fixing inputs does not add wires; a parity circuit has 2N wires; the
length shift costs one log factor. Not re-read line by line by me.
Sanity [by hand]: n^2 / polylog gates of full fan-in are n^3 / polylog wires, so T2w contains a
gate statement of Tamaki's shape and extends it to more gates of smaller fan-in; it does not
exceed the unrefereed n^(2.5 - eps) gates of Chen-Tal-Wang (W wires give at most W/(n+1) gates only
when fan-ins are full) and contradicts no upper bound I know.

## 6. On G1 and sources
The literature gate was not triggered per the executor: Tamaki's theorem is about gates (and is
itself an unrefereed report), Chen-Tal-Wang about gates; the refereed markers are Kane-Williams
(n^2.5 / log^3.5 wires, a function in P) and Alman-Chan-Williams Corollary 1.1. I did not check these
readings. The executor read Tamaki from a Wayback copy while ECCC is down; the coordinator is
telling the user; that is a different situation from a site refusing the request, and I
make no use of it for the papers that remain blocked.
Unverified remarks in the proof about later claims by Nag and about a comment on ECCC should
stay marked "unverified search summaries" or be dropped.

## 7. Before publication
(a) Independent adversarial review of Lemma S and of Sections 4.3-4.5. (b) State the result as:
worst case, infinitely often, E^NP, simple-edge model, wires; weaker than Nag's unrefereed
claim; proved and reviewed by AI models, not refereed. (c) Reword per item 4.

## Addendum 2026-12-22 20:22 UTC: the independent review's verdict [per coordinator], and what I got wrong
No blocking error in T1w or T2w; script reruns matched; my reframing (item 4) confirmed: Lemma S is
not needed, sp429's Lemma 4.2 on the R residuals suffices. Two points I had missed:
1. Nisan 1994: inner product mod 2 needs size 2^Omega(n) against MAJ of LTF. So for a MAJORITY top an
   exponential, refereed bound for a function in P already exists, and T2w is informative only
   for symmetric tops that are not majority-like (parity over the gates [x_i + y_i >= 2] computes
   inner product with 3n wires, so such tops are genuinely different). My plan's literature gate
   and my sanity section should have had this; they compared only with Kane-Williams and Tamaki.
2. Every algorithmic idea in the proof is Nag's, including the per-offset tables with a column
   scan; the proof is independent in its text and its transfer only, and Nag's claim implies T2w.
Public wording agreed with the coordinator: "re-derives the weakest form of Nag's unrefereed
claim via a standard transfer; not a new lower bound".
My own assessment, revised: when I proposed this project I described milestone 1 as "an
independent, reviewed confirmation of the core of an unrefereed claim". That stands, but it is a
modest confirmation for the record, not a result; I ranked it too generously. What remains
potentially new in the long project is milestone 2 (three layers, wire-sensitive), which Nag's
depth-two paper does not cover; it should be re-ranked with point 1 in mind (which top gates
are covered by Nisan-type bounds at three layers is the first thing to check).
