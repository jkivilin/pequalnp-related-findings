# 276 plan: the bound S(c)^2 <= 400 q for 6734ad13ad24, without Stepanov

Written 2026-12-14. Numerical basis: `num/explore.py` (first run; output quoted below). Nothing is proved in Lean yet.

## Sanity
- The statement holds by brute force for k = 1..14 and all 63 nonzero c (largest |S| at k = 14 is 1,150 against
  20 sqrt q = 2,560).
- No f_c is of the form h^2 + h + const: every f_c has a simple pole. By hand; the numerics agree (no L-polynomial
  has a root of modulus 2).

## Key observation
All coefficients of f_c lie in F_2, so every K with 2^k elements sees the same curve over F_2, and S(c) for K is
the k-th term S_k of one sequence. Its generating function is the L-function of a character of F_2[x] modulo Q^2,
Q = x (x+1) P, deg Q = 10, and that L-function is a polynomial L_c of degree at most 19 with integer coefficients.
So the Riemann hypothesis is needed only for 63 explicit polynomials and can be certified by computation; no
general Weil bound and no Stepanov argument is needed.

## Route
Write f_c = N_c / Q with deg N_c < 10. A = F_2[x]/Q (dimension 10). For monic h coprime to Q put
chi_c(h) = (-1)^(tau_c(h'/h)), tau_c(z) = Tr_{A/F_2}(N_c z / Q'). The logarithmic derivative makes chi_c
multiplicative for free. a_n = sum of chi_c(h) over monic h of degree n coprime to Q; L_c = sum a_n T^n.

| step | statement | size guess |
|---|---|---|
| R1 | residue identity: for irreducible pi not dividing Q, of degree d, with a root rho in a field of 2^d elements: Tr(f_c(rho)) = tau_c(pi'/pi). From Euler's formula (sum over roots of u/g' = coefficient of x^(m-1)) applied to g = Q pi | 600–1,000 lines |
| R2 | counting: for K with 2^k elements, S_k = sum over d dividing k of d times the sum of chi_c(pi)^(k/d) over monic irreducible pi of degree d coprime to Q (minimal polynomials; each has d roots in K) | 600–1,000 |
| R3 | n a_n = sum_{m=1..n} S_m a_(n-m) (unique factorisation: n = sum of deg pi over prime powers dividing h) | 500–900 |
| R4 | a_n = 0 for n >= 20 (h = Q t + r: the character is linear in t and nontrivial), and the 20 coefficients of each L_c by kernel computation over the 1,024 residues mod Q | 500–900 plus generated data |
| R5 | real-analysis end: L_c = product of factors (1 - e T^d) and (1 - u T + 2 T^2) with |u| < 2 sqrt 2; the u are roots of an integer polynomial located by sign changes at rational points; then S_k = -(sum of the factors' contributions) and |S_k| <= 20 * 2^(k/2) | 500–800 plus generated data |
| R6 | glue to the card's statement (its tr, its filter, its if-then-else) | 150–300 |

Total guess: 3,000 to 5,000 lines of Lean plus generated certificates. The guesses are rough.

## What the numerics say (explore.py)
- P = (x^4+x^3+1)(x^4+x^3+x^2+x+1) over F_2.
- a_20 = a_21 = 0 for every nonzero c; deg L_c is 10 (2 values of c), 11 (1), 17 (15), 18 (30), 19 (15).
- n a_n = sum S_m a_(n-m) holds for n <= 14 against brute-force S_m.
- All reciprocal roots have modulus 1 or sqrt 2 up to rounding (largest computed 1.41421359).

## Risks
- R2 and R3 need finite-field and unique-factorisation bookkeeping in Mathlib; I have not yet checked which
  lemmas exist (irreducibles of degree dividing k, roots of minimal polynomials).
- R4's kernel computation must stay small; the plan uses 1,024 residues per degree, not 2^19 polynomials.
- R5 needs each L_c factored with certified real roots; repeated factors have to be handled by factoring first.
- If a step turns out far larger than guessed I will report at that point.

## Order
R4 and R5 data by script first (cheap, fixes the certificates), then R1, R2, R3 in Lean, then R4, R5, R6.
