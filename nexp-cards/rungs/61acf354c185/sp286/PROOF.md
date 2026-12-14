# 286: no fixed closure degree works (card 61acf354c185)

Written 2026-12-14. The argument is by hand. It rests on one published theorem, which I read in the source
named below. Numerical checks are listed at the end. Nothing here is in Lean.

## 1. Setting and a reformulation
Blocks b = 1..B with variables x_b, y_b, z_b over F_2; d_b = z_b + x_b y_b; V_b = span(d_b, d_b x_b, d_b y_b),
V = sum of the V_b; G = {d_b = 0 for all b}. Write t_b = d_b, u_b = d_b x_b, v_b = d_b y_b (as functions).
At a point, block b is good (t = u = v = 0) or bad (t = 1 and (u, v) = (x_b, y_b) arbitrary). So the possible
values of (t_b, u_b, v_b) are exactly the triples with u_b <= t_b and v_b <= t_b.
An element of V is a linear form in the 3B quantities (t_b, u_b, v_b). Hence a subspace W of V is a homogeneous
linear system over F_2, and:

  the common zero set of W is exactly G  iff  the only solution of the system with u_b <= t_b and
  v_b <= t_b for all b is the zero solution.

cl_D(W): the span of all m g with g in W and m a monomial of degree at most D - 2 (products reduced by
x^2 = x), intersected with the polynomials of degree at most 2, iterated to a fixed point. This is the convention
of the 277 checker. Every element of cl_D(W) is a quadric vanishing on G, so it lies in V (277, T3).

## 2. The family W_n
Quantities: A and x_ij for i in [n+1] (pigeons), j in [n] (holes). Let S be the space of assignments of
F_2-values to these quantities with A + sum_j x_ij = 0 for every i.
Blocks, each with three linear forms (T_b, U_b, V_b) in the quantities:
- cover blocks: T = A, U and V two of the x_ij (each x_ij in one cover block; V = 0 if one is left over);
- hole blocks: for a hole j and pigeons i < i': T = A + x_i'j, U = x_ij; two pairs with the same (i', j) may
  share a block (V = x_i''j).
U_n = image of S under xi -> (T_b(xi), U_b(xi), V_b(xi))_b, a subspace of F_2^(3B); W_n = the elements of V
whose coefficient vector annihilates U_n. The number of blocks is O(n^3).

**Claim 1. The common zero set of W_n is exactly G.**
A point lies in the zero set iff its vector (t_b, u_b, v_b)_b lies in U_n (double annihilator), that is, iff
it equals the image of some xi in S; then U_b(xi) <= T_b(xi) and V_b(xi) <= T_b(xi) for all b.
If A(xi) = 0: the cover blocks give x_ij <= A = 0 for all i, j, so every form vanishes and the point is in G.
If A(xi) = 1: each pigeon equation says pigeon i has an odd number, so at least one, of the x_ij equal to 1;
a hole block says x_ij <= 1 + x_i'j, so no hole has two pigeons; n + 1 pigeons, n holes: impossible.

## 3. The reduction
Let R be the ring of polynomials in the block variables and R' the ring of polynomials in A and the x_ij, both
modulo the Boolean identities (so: multilinear polynomials, functions on the cube). Define the ring
homomorphism rho : R -> R' by
  x_b -> U_b,  y_b -> V_b,  z_b -> T_b + U_b V_b.
Then rho(d_b) = T_b, rho(d_b x_b) = T_b U_b, rho(d_b y_b) = T_b V_b, and rho of a variable has degree <= 2.

**Claim 2.** If cl_D(W_n) = V, the polynomials Q_i = 1 + sum_j x_ij (i in [n+1]) and x_ij x_i'j (i != i')
have a polynomial calculus refutation over F_2 of degree at most 2D - 2.
Proof. Let Ax be the set: A + sum_j x_ij (all i); x_ij (1 + A) (all i, j); x_ij (1 + A + x_i'j) (i != i').
(a) For g in W_n with coefficients (c_b, a_b, e_b):
  rho(g) = sum_b (c_b T_b + a_b T_b U_b + e_b T_b V_b)
         = L + sum_b a_b U_b (1 + T_b) + sum_b e_b V_b (1 + T_b),   L = sum_b (c_b T_b + a_b U_b + e_b V_b).
L is a linear form vanishing on S, so it is a sum of the forms A + sum_j x_ij. Each U_b (1 + T_b) and
V_b (1 + T_b) is 0 or an element of Ax. So rho(g) is a linear combination of elements of Ax; degree <= 2.
(b) By induction on the rounds of the closure, rho(q) is derivable from Ax in degree <= 2D - 2 for every
q in cl_D(W_n): q is a sum of m_k g_k with g_k from the previous round (in V, so rho(g_k) has degree <= 2 by the
formula in (a)) and deg m_k <= D - 2; rho(m_k) has degree <= 2(D - 2); multiplying the derived polynomial
rho(g_k) by the monomials of rho(m_k), one variable at a time, stays within degree 2(D - 2) + 2 = 2D - 2, and
rho(q) = sum_k rho(m_k) rho(g_k) in R'.
(c) If cl_D(W_n) = V, then d_b is in it for a cover block b, so rho(d_b) = A is derivable from Ax in degree
<= 2D - 2. Substituting A = 1 in the whole derivation gives a derivation of 1, of no larger degree, from
Ax at A = 1, which consists of the Q_i, of 0, and of the x_ij x_i'j. QED

## 4. The theorem used
Impagliazzo, Pudlak, Sgall, "Lower bounds for the polynomial calculus and the Groebner basis algorithm",
ECCC TR97-042 (1997); I read pages 1 to 6 of the ECCC PDF.
- Definition 1.1: a polynomial calculus refutation over a field K is a sequence of polynomials ending in 1,
  each an axiom or derived by a linear combination or by multiplying a line by a variable; its degree is the
  largest degree of a line; the polynomials x^2 - x are included in the axioms.
- Definition 1.2: not-PHP^m_n is the set Q_i = 1 - sum_j x_ij (i in [m]), x_ij x_ij' (j != j'),
  x_ij x_i'j (i != i').
- Theorem 2.9 (for fixed m, n and an arbitrary field K): "PHP^m_n has no polynomial calculus refutation of
  degree d <= ceil(n/2)." The abstract attributes the bound to Razborov and states it as degree at least
  ceil(n/2) + 1 over any field.
Our axiom set in Claim 2 is a subset of not-PHP^(n+1)_n over F_2 (no x_ij x_ij' axioms), so the theorem applies.

## 5. Result
**Theorem.** For every D, with n = 4D - 4 (D >= 2), the space W_n has common zero set exactly G and
cl_D(W_n) != V. So no fixed D works; in particular D = 5 fails at n = 16 holes (1288 blocks, 3864 variables).
Proof: otherwise Claim 2 gives a refutation of degree <= 2D - 2 = ceil(n/2), against Theorem 2.9.
More precisely, cl_D(W_n) = V requires D > ceil(n/2)/2 + 1.

Other degree convention. If instead "the reduced product m g has degree at most D" is required, then m itself
has degree at most D (every monomial of m g contains the variables of m), and the same argument gives a
refutation of degree <= 2D + 2; so n = 4D + 4 works for that convention.

What this does not give. No lower bound matching an upper bound: I do not know the least D for W_n (it is
at most polynomial in n by brute force, presumably linear). And it does not answer option (C) of the card in
the positive sense: a different polynomial-time procedure for these W is not excluded; W_n in hidden
coordinates is one specific family.

## 6. Numerical checks (num/php.py, own code; multiplier convention)
- Zero set exactly G: n = 2 (7 blocks) and n = 3 (18 blocks), by enumerating U_n.
- n = 2: cl_3(W_2) = W_2 (dimension 17 of 21), cl_4(W_2) = V.
- n = 3: cl_3(W_3) = cl_4(W_3) = W_3 (dimension 45 of 54). Degree 5 and above not computed (too large for the
  plain method).
So the least degree is 4 at n = 2 and at least 5 at n = 3; the theorem's bound is weaker than this at small n.
