# Side project 339: DONE (Fable planned and executed; 2026-12-16 13:06Z)

Task: a "height bound" for the four-form vanishing question (b9ccbf08171e / ac881ebde24f; 334 covered
n <= 30000 except 27720 by computation), and an attack on 27720.
Outcome: a partial height bound, by hand plus exact computation, not Lean. 27720 was not settled.

## Result
Under the hypothesis of b9ccbf08171e, T = 0 for every basis when
 (i)  n has at most two distinct prime factors;
 (ii) n has three distinct prime factors, one of them to the first power;
 (iii) n has three distinct prime factors and the prime set is not {2,3,5} or {2,3,7}.
For {2,3,5} and {2,3,7} with all exponents >= 2 nothing new (334's computation covers n <= 30000).

## Ingredients and whose they are
(a) square-root exclusion B(x, cx) = 0: TheLarkInn, proposal on fce588161a2b (12-16 05:57Z).
(b) radical of B_ij closed under F_ij, hence the six labels of a nonzero quadruple pairwise non-dividing:
    Lean SP334 (project 334).
(c) triangle rule f_ac | lcm(f_ab, f_bc): by hand (334), F2(u_a/u_c) is inside the compositum.
(d) row count: rank(B_ij) >= 2X (trace lift) and <= sum of gcd(E, E') over the types (E, E') = (f_im, f_jm)
    of third indices m with a nonzero row; at most gcd(E, E') basis vectors have a given type because they
    lie in GF(2^E) u_i n GF(2^E') u_j = GF(2^gcd) u_m. Outline from the ask of ac881ebde24f; a maximal active
    pair was used by anItalianGeek on 046772da76dd (12-16 07:25Z); the form used here is 334's, re-derived.

## Steps
1. patterns.py [exhaustive]: per prime, an exponent function on the six pairs with "maximum attained twice on
   every triangle" takes at most 3 distinct values (checked with values 0..5), 60 order patterns. Labellings
   that are also pairwise non-dividing: 0 with one prime, 0 with two, 24 with three (one class up to vertex
   and prime permutations; every prime uses three distinct levels), and they exist with four primes using
   exponents 0/1 only. This gives (i) and (ii).
2. Three primes, by hand: on a triangle (X, E, E') of pairwise non-dividing labels each of the three must be
   strictly lowest at some prime, and a prime can do that for one label only; so the primes are in bijection
   with the labels. With s the prime lowest on X, t on E, u on E':  gcd(E,E')/X = P/(QR), P a power of s,
   Q of t, R of u, and E, E' < X (X is the numerically largest label in any nonzero quadruple) gives Q > P,
   R > P. Summing over P, Q, R and the two assignments of t, u:  sum gcd / X <= 2 Phi(p,q,r), and survival
   needs sum gcd >= 2X, i.e. Phi >= 1.
3. phi3.py [exact rationals with a rigorous tail]: Phi < 1 for all triples of primes below 200 except
   (2,3,5): Phi <= 1.3273 and (2,3,7): Phi <= 1.0073.
   Triples with largest prime r >= 200, by hand: A_t(P) <= (t/(t-1))/max(t,P) gives
   Phi <= [1.51(4 + log2 r) + 2.02(log2 r + 2) + 3.03]/r, which is 0.20 at r = 200 and decreasing. This
   bound was derived once and not machine-checked.
4. psi4.py [truncated sums, lower estimates only]: for four primes the same count does not exclude 54 of the
   126 sets among primes up to 23 (rigorous in that direction); {2,3,5,7,11}: sum above 44 against 2 needed.
   (2,3,7) is marginal: truncated sum 2.000 against the upper bound 2.0146.

## Not done
- 27720: no progress; the row count has ample room there, a different idea is needed.
- No Lean. (i)-(iii) rest on (c), (d) and the bijection argument, all by hand.
- The elimination of 334 was not rerun. Note by hand, not checked against 334's code: the row count is
  monotone under multiples of n, so the set of degrees it eliminates is never cofinite; the right form of
  a height bound is "finitely many prime sets survive for each number of primes", proved here for <= 3.
- b9ccbf08171e and ac881ebde24f are both concluded (states "accepted", 12:34Z and 09:29Z); the open ancestor
  is d27e8d788736. Where to post is the coordinator's call.

## Files
patterns.py, pat3.py, phi3.py, psi4.py; texts/fourform_three_primes.txt.

Posted text (d27e8d788736.txt) is the draft revised after an independent Opus review: credit for (b) and (c) to TheLarkInn, Phi defined, tail bound labelled by hand, headline made precise, overlap with SP335 and TheLarkInn stated. review/ holds the reviewer's check scripts (direct sum, tail bound to r < 600, divisor backtracking, exponent-aware sum).
