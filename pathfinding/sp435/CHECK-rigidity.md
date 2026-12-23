# SP455: do sp429's and sp435's lower bounds already follow from rigid matrices? YES, and with better parameters.

2026-12-23 09:04 UTC, Fable (AI model). By hand, from statements read at source as listed; NOT reviewed. Requested by the
coordinator after the nightly review raised it.

## Verdict
The route holds. T2 of sp429 (two symmetric layers over thresholds, M F <= m^2 / log^12 m) and T2 of sp435 (three threshold
layers, M F <= m^(2 - delta)) follow from published results, in a STRONGER form: for an E^NP function, infinitely often,
no circuit of the class with M F <= n^2 / polylog(n) even agrees with it on a 1 - delta_0 fraction of inputs. Neither T2 is new.
What remains ours in those entries: the deterministic estimators (T1), as algorithms. sp437's WIRE bound is not
obtained by this route (see the end); it was already published as a re-derivation of the weakest form of an
unrefereed claim.

## The ingredients [read at source unless marked]
 R (rigidity). BHPT (arXiv 2005.03123v4), Theorem 1.2: "There is a constant delta in (0, 1) such that there is an FNP-machine
   that for infinitely many N, on input 1^N outputs an N x N matrix that is (delta N^2, 2^(log N / Omega(log log N)))-rigid." Rigid:
   Hamming distance more than delta N^2 from every matrix of rank at most rho, over F_2 (their p. 1).
 P1 (symmetric gates). Alman-Williams Theorem 1.2 as quoted by Viola (Lemma 16): any symmetric function on n bits has
   eps-error polynomials of degree O(sqrt(n log(1/eps))) (probabilistic polynomials over F_2).
 P2 (threshold gates). Srinivasan 2013 Theorem 12 as quoted by Viola (Lemma 17): any threshold function with arbitrary
   weights has eps-error degree sqrt(n) (log n log(1/eps))^(O(1)). [both P1, P2 read only in Viola's quotation]
 B (bottom gates are close to low rank). Split the inputs as x = (a, b), N = 2^(n/2). A bottom threshold gate is
   [alpha(a) >= beta(b)]; by sp429 Lemma 4.5 (bucketing) it agrees with [sigma(b) < pi(a)], a matrix of rank at most B over any
   field, off a 2/B + 1/N fraction of the pairs. [our own lemma; the fact itself is standard and is how Alman-Chen
   treat threshold bottoms, per Viola p. 4 and BHPT's remark citing "[AC19, Proposition 7.5]"]
## The argument [by hand]
 1. The hard function. Let f_n(a, b) be entry (a, b) of the lexicographically first matrix output by the machine of R
    on 1^N, padded with zeros to side 2^(n/2) if N is not a power of two (padding keeps the distance to low rank, so
    the padded matrix is (delta N^2, rho)-rigid with delta N^2 >= (delta/4) (2^(n/2))^2), and 0 if the machine has no accepting path.
    The first output is found bit by bit with an NP oracle in time poly(N) = 2^(O(n)): f is in E^NP.
 2. Upper layers as one polynomial. Let C be a circuit of sp429's class on n inputs with S <= M F bottom gates. Give
    every symmetric gate its probabilistic polynomial (P1) with error eps / (2M) for a middle gate and eps / 2 for the
    top, eps := delta / 16. For every input, the composed polynomial Q in the S bottom values equals C except with
    probability at most eps; so some fixed choice of the randomness is wrong on at most an eps fraction of inputs.
    Degree: d <= O(sqrt(M log(1/eps))) * O(sqrt(F log(M/eps))) = O(sqrt(M F) log n).
    For sp435's class use P2 instead: d <= sqrt(M F) polylog(n).
 3. Low rank. Replace each bottom value by its bucketed version (B), with B := 32 S / delta. A monomial of degree at most d
    in the bucketed values is an entrywise product of at most d matrices of rank at most B: rank at most B^d. There
    are at most (S + 1)^d monomials. So the matrix of Q on bucketed values has rank at most ((S + 1) B)^d over F_2, and it
    differs from the matrix of C on at most an eps + S (2/B + 1/N) <= delta/16 + delta/16 + S/N < delta/4 fraction of the entries.
 4. Compare with R. If C computed f_n (or agreed with it on a 1 - delta/8 fraction of inputs), f_n's matrix would be within
    (delta/4) 2^n entries of a matrix of rank 2^(d log2((S+1)B)) <= 2^(O(d log n)). Rigidity requires that rank to exceed
    2^((n/2) / (c log(n/2))). So d log n >= n / (c' log n), i.e. sqrt(M F) >= n / (c'' log^3 n) for sp429's class:
         M F >= n^2 / (C log^6 n),
    and M F >= n^2 / polylog(n) for three threshold layers (the exponent depends on the unstated O(1) in P2).
 Both hold for the infinitely many n of R, and against circuits that merely approximate f_n. Compare: sp429 has
 log^12 (worst case), sp435 has n^(2 - delta) (worst case).
## Checks I made on the argument
 - The rigidity is for one fixed split into rows and columns; step 3 uses the same split; our classes do not care
   how the inputs are split. OK.
 - Rank over F_2: the bucketed comparison matrix is a sum of B rank-one 0/1 matrices over any field. OK.
 - The probabilistic polynomials are over F_2 and their error is per input, so a good fixed choice exists by
   averaging. No short seeds, no estimator, no transfer are needed.
 - "infinitely many N" need not be powers of two: handled by padding in step 1.
 - Is the corollary stated in the literature? I did not find it stated for these exact classes; Alman-Chen ran
   the route for AC0[parity] o Ltf o AC0[parity] o Ltf with their weaker rigidity (per Viola), and BHPT improved the rigidity.
   Whether or not anyone wrote the sentence, it is a short consequence of published theorems, so our T2s cannot
   be called new.
## The separate overlap for sp435 through sign rank (the coordinator's point (b)): confirmed [by hand]
If the bottom gates have polynomially bounded weights, a middle gate reading F of them has, as a matrix, at most
n^(O(F)) distinct rows (the row is determined by the F partial sums on Alice's side), so real rank at most n^(O(F)). A top
threshold gate over M such gates gives sign rank at most M n^(O(F)) + 1. Inner product has sign rank 2^(n/2)
(Forster) [from memory]. So M >= 2^(n/2 - O(F log n)): for F <= c n / log n the three-layer bound holds even for a function in P,
exponentially. This needs polynomial bottom weights; with arbitrary weights the number of distinct rows is not
bounded. The narrowing of sp435's entry is right.
## What this route does not give
 - sp437's wire bound: with W wires the number of bottom gates can exceed n^2, and the route needs sqrt(number of
   gates) below n / polylog; so it yields a gate bound n^2 / polylog (Tamaki-type), not n^3 / polylog wires.
 - Anything about NP: the rigid matrices are E^NP objects.
## Lesson
The lower-bound halves of sp429 and sp435 were proved by the algorithmic method with our own estimators, while a
rank argument on top of a 2020 rigidity theorem gives more with less. My literature gates for both plans did
not include "rigidity" at all. Added to the start-up list: BHPT 2020 and Alman-Chen 2019.
