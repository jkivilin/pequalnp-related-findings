# 320: toward the tail bound of e1e5d782adbc

Setting. K = GF(2^n), V = K^3 = F2^(3n), G = {(x, y, x&y)}, S = D(G) for D in GL(V) (F2-linear).
N_S(s) = #{a in K, a != 0 : a s in S}; a = 1 always counts. The card says (T_m): fewer than 4^n/32 nonzero
s in S have N_S(s) + 1 > m, with m = n^C. Status: NOT proved for all S; the results below are partial.

## R1. Random images satisfy the bound with any threshold (rigorous; core in Lean)
Claim. For D uniform in GL(V): E_D [ sum over s in S, s != 0, of (N_S(s) - 1) ] <= (2^n - 2) 16^n / (8^n - 2) <= 4^n.
Hence for every m >= 1 the fraction of D for which at least 4^n/32 points s have N_S(s) - 1 >= m is at most
32/m. In particular (T_m) with m = n^C fails for at most a 32/(n^C - 2) fraction of all images, for every C > 0.
Proof. The sum counts triples (a, g, g') with a not in {0, 1}, g != g' nonzero points of G and D g' = a D g.
Fix them. g and g' are linearly independent over F2. For each w != 0 the number of D with D g = w and
D g' = a w is at most |GL|/((8^n - 1)(8^n - 2)) (the stabiliser count; Lean: Sp277.card_fiber_mul_le with
k = 2). Summing over the 8^n - 1 values of w: at most |GL|/(8^n - 2) maps D. There are at most
(2^n - 2) 16^n triples. Markov gives the second statement.
Remarks. Nothing about G is used except |G| = 4^n, and nothing about K except that there are 2^n - 2
multipliers: the statement is "a random image of any set of density 2^-n against any 2^n maps". So R1 says that
a counterexample to (T_m) must be special; it gives no information about special images.

## R2. Random bases in the aligned case (rigorous, by hand)
Aligned case: S = G written in an F2-basis B of K (card 27718ce34332). Call (x, y) independent if
x, y, x&y are linearly independent over F2 (all but 3*3^n + 3*2^n pairs).
Claim. For n >= 7 and B uniform among the bases of K:
E_B [ average over independent (x, y) of (N(x, y) - 1) ] <= 50.
Hence for every t >= 1 all but a 1/t fraction of bases have
P_(x,y) [ N - 1 > m ] <= 3 (3/4)^n + 3/2^n + 50 t/m for every m; so 27718 holds for these bases with any C > 0.
Proof. Fix independent (x, y), z = x&y, and a not in {0, 1}. A uniform basis is a uniform F2-isomorphism
beta : F2^n -> K; (X, Y, Z) = beta(x, y, z) is a uniform independent triple. Let W = span(X, Y, Z).
(i) If aW meets W only in 0, then given (X, Y, Z) the triple beta^-1(aX, aY, aZ) is uniform among the
triples that are independent together with x, y, z, and at most 4^n of them satisfy z' = x'&y'. So the
probability is at most 4^n/((2^n - 8)(2^n - 16)(2^n - 32)).
(ii) Otherwise a = w'/w for nonzero w, w' in W: at most 48 values of a other than 1.
Summing over a: at most 48 + 2^n 4^n/((2^n - 8)(2^n - 16)(2^n - 32)) <= 50 for n >= 7.
Numerics agree: mean N - 1 on independent pairs is 0.65 to 0.95 for random bases, n = 8..18 (319).

## R3. Exact formula in the aligned case (rigorous; checked by num/formula.py for n = 3..7)
Let M be the matrix of multiplication by a in the basis B, D_v the diagonal matrix of v. Then
(F1)  #{(x, y) : M(x&y) = Mx & My} = 2^n * sum over mu in F2^n of 2^(-rank(D_(M^T mu) + M^T D_mu M)),
(F2)  #{(x, y) : x&y = 0 and Mx&My = 0} = sum over (nu, mu) of 2^(-rank(D_nu + M^T D_mu M)).
Proof of (F1): [u = v&w] = 2^-n sum_mu (-1)^(mu.u + v^T D_mu w) for u, v, w in F2^n. With u = M(x&y),
v = Mx, w = My the exponent is x^T (D_(M^T mu) + M^T D_mu M) y, and the sum over (x, y) of (-1)^(x^T A y) is
4^n 2^(-rank A). (F2) is the same with two independent indicator expansions.
Reading. R(nu, mu) = rank(D_nu + M^T D_mu M) is subadditive in (nu, mu). For a = 1 it is the weight of
nu + mu. For a generic a it behaves like min(n, wt nu + wt mu), and then (F1) is about 2^n (9/8)^n, the
dependent pairs, not the about 4^n triples (a, x, y) with independent (x, y). So (F1) alone cannot see the
independent pairs; one would need (F1) minus the three class sums of type (F2) to within a factor poly(n),
for every a.

## R4. Why a per-multiplier threshold cannot work, and what would
N(s) = sum over a of [a works for s]. There are 2^n generic multipliers, each working on about a 2^-n
fraction of the independent points (R1, R2), and together they contribute about 1 to N. So any argument of
the form "all but few multipliers work rarely" needs "rarely" to mean at most poly(n) 2^-n, on independent
points, for EVERY non-special a. Equivalent target, by Markov:
(M1) the average of N over independent points of S is at most poly(n), for every image S.
(M1) implies (T_C) for some C. It holds for random S (R1) and random bases (R2); for the structured bases
of 319 the average is about n/4. I do not have a proof of (M1) and no counterexample.

## R5. The known mechanism for many multipliers, and a bound on it (rigorous counting)
A multiplier a works for a 2^-rho-ish fraction of points if its matrix in the letter basis is a partial
permutation plus a matrix of rank at most rho: a b_k = b_(sigma k) + r_k with all r_k in a subspace W_a of
dimension <= rho (aligned case; sigma injective). Example: the type-I normal basis, rho = 1, n multipliers.
Claim. For n > 2^rho the number of such a is at most C(n,2)^2 / C(c,2) with c = ceil(n/2^rho); about
n^2 4^rho / 2.
Proof. Some coset of W_a contains r_k for at least c indices k. For two such indices,
a (b_k + b_l) = b_(sigma k) + b_(sigma l). So a maps at least C(c,2) elements of B2 = {b_i + b_j : i < j}
into B2. Each ordered pair of elements of B2 has exactly one ratio, so the sum over a of |a B2 meet B2| is
C(n,2)^2.
So this mechanism gives at most about n^2 2^rho multipliers per point: polynomial for rho = O(log n).
Whether n^2 can be approached is open (the normal basis gives n); a family with n^(2 - o(1)) such multipliers
for rho = O(1) would show C >= 2 is needed, and one with rho ~ C log n and n^2 4^rho multipliers would refute
e1e5 for every C. I found neither.

## R6. Reformulation used in searches
In the aligned case, for X != 0 put rho = Y/X, tau = Z/X. Then N + 1 is the number of subsets U of [n] with
pi_U(rho e_U) = tau e_U, where e_U = sum of b_k over k in U and pi_U is the coordinate projection onto U.
(Substitute u = coordinates of aX; the condition is M_tau u = u & M_rho u.)

## R7. Planes and lines: an exact identity (elementary; equivalent dual formula checked by num/rotate.py)
Let S* be the nonzero points of S. Two different points of S* lie in 2^n + 1 common K-planes if they are on one
K-line and in exactly one otherwise. Double counting:
(P)  sum over s in S* of N(s) = 2^-n ( sum over K-planes Pi of |S* meet Pi|^2 - |S*|^2 ).
A K-plane holds 2^n points of S on average. So the mean of N is 1 + (variance of the plane counts)/..., and
"average N <= poly(n)" says: sum over planes of (|S meet Pi| - 2^n)^2 <= poly(n) 8^n.
Fourier form (letter coordinates; Xi = {000, 100, 010, 001, 111}^n in the dual, nu = number of nonzero
blocks, t = number of 111 blocks): |S meet Pi| = 2^n (1 + W), W = sum over nonzero xi in Xi on the dual K-line
of Pi of (-1)^t(xi) 2^(-nu(xi)).
Aligned case: the three planes Z = 0, Z = X, Z = Y hold 3^n points each; they alone give mean N >= 3 (9/8)^n.

## R8. F2-independence is the wrong exclusion for general images (rigorous; numbers from num/rotate.py)
Let S0 = G in a basis of K and S1 = phi(S0) with phi in GL_3(K) (K-linear, hence an invertible F2-linear map,
so S1 is again an image of G). Then N_S1(phi s) = N_S0(s), because phi commutes with multiplication by a. But
phi moves the three heavy planes of S0 to planes that are not F2-rational, so their 3*3^n points are
F2-independent triples in S1 (for generic phi). Hence the average of N over F2-independent points of S1 is
at least about 3 (9/8)^n (measured: 7.03, 8.70, 11.05 at n = 5, 6, 7).
Consequences. (a) (M1) of R4 is false as stated; "remove the F2-dependent triples, then average" works in the
aligned case only. (b) The lemma "at most 7*3^n F2-dependent points in every image" (proposal on fc419f72a9b6)
is true but does not remove the rich points of a general image. (c) The correct exclusion is by heavy
K-planes: points of S in planes Pi with |S meet Pi| far above 2^n. A plane holds at most 3^n points of S
(slice bound, rank n), so e1e5 at the 1/32 threshold is still consistent as long as an image cannot have
exponentially many heavy planes. Open: bound the number of K-planes with |S meet Pi| >= n^c 2^n.
(d) The search of num/general.py found exactly this at n = 5: all letters on three K-lines, so two of the
lines span a plane with 3^n points.

## R9. Corrected target
(M1') For every image S: (i) the planes with |S meet Pi| > n^c 2^n contain fewer than 4^n/64 points of S,
and (ii) the average of N over the remaining points is at most poly(n).
(M1') implies e1e5. By (P), (ii) is a bound on the plane variance restricted to light planes. Neither part is
proved. For random images both hold (R1).
