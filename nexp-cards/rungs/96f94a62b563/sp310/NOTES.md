# 310: feedback leaves no linear graph coordinates, for every n (proof)

Written 2026-12-14. Hand proof, validated numerically (num/proof_check.py); not formalised.

## Statement
n >= 2. I a nonempty subset of {1..n}, c : I -> {1..n} with c(i) != i. Put r_j(z) = z_j z_c(j) for j in I and
r_j = 0 otherwise, and
    S = {(x, y, z) in F_2^(3n) : z_j = (x_j + r_j(z)) y_j for all j}
(the product graph z = x' y after the bijection x' = x + r(z); |S| = 4^n).
Theorem. No n-dimensional subspace Zs of F_2^(3n) is free of differences of S: there are always two different
points of S whose sum lies in Zs. Equivalently, S is not the graph of a function over any 2n linear
coordinates, so no rewrite "linear L, then b -> b + Phi(a), accept iff b = 0" exists, for any Phi.
This covers the cyclic family r_i = z_i z_(i+1), every table of the TWO-LAYER-DUEL card, and a single feedback
gate next to plain gates.

## Proof
Step 0. (x, 0, 0) and (0, y, 0) are in S for all x, y (with y = 0 or x = 0 the solution z = 0 works, r(0) = 0).
So every (x, y, 0) is a sum of two points of S. If Zs is difference-free it meets {z = 0} only in 0; having
dimension n it is the graph of two linear maps: Zs = {(alpha c, beta c, c) : c in F_2^n}.

Step 1 (coordinate lemma). Fix c != 0 and z; put a = alpha c, b = beta c, z' = z + c, D = r(z) + r(z').
There are s = (x, y, z) and s' = s + (a, b, c), both in S, iff for every j
    c_j = 0, z_j = 0: no condition;
    c_j = 0, z_j = 1: b_j = 0 and a_j = D_j;
    c_j = 1:          b_j = 1 or a_j + D_j = 1.
Reason: membership in S is one equation per coordinate in (x_j, y_j) once z is fixed, so the two memberships
decouple over j; the three cases are the 2-variable systems z_j = (x_j + r_j(z)) y_j,
z_j + c_j = (x_j + a_j + r_j(z'))(y_j + b_j) solved by hand (all 64 cases are also checked by the script).
For j in I: D_j = z_j c_c(j) + c_j z_c(j) + c_j c_c(j); for j not in I: D_j = 0.

Step 2. Assume Zs is difference-free: no pair of Step 1 exists for any c != 0 and z. Fix i in I, k = c(i), and
let e = 1 if k is in I and c(k) = i, else e = 0. Write a_jl, b_jl for the entries of alpha, beta.
(a) c = e_i, z = 0: D = 0; the only condition is "b_ii = 1 or a_ii = 1". It must fail: a_ii = b_ii = 0.
    The same with k (if k is not in I, D = 0 as well): a_kk = b_kk = 0.
(b) c = e_i, z = e_k: D_i = 1 and D_k = e. Conditions: at i, "b_ii = 1 or a_ii + 1 = 1", true by (a); at k,
    "b_ki = 0 and a_ki = e". So the pair exists iff b_ki = 0 and a_ki = e. Hence b_ki = 1 or a_ki != e.
(c) c = e_i + e_k, z = 0 or z = e_i. Then a_i = a_ik, a_k = a_ki, b_i = b_ik, b_k = b_ki (by (a)),
    D_i = z_i + 1, D_k = e D_i, and the conditions are
        [b_ik = 1 or a_ik + D_i = 1]  and  [b_ki = 1 or a_ki + e D_i = 1].
    D_i takes both values (1 at z = 0, 0 at z = e_i). The first bracket holds for at least one of the two z.
    - If b_ki = 1 the second bracket always holds, so a pair exists. Hence b_ki = 0, and by (b) a_ki = 1 + e.
    - Now the second bracket reads e (1 + D_i) = 0. If e = 0 it always holds, so again a pair exists.
      Hence e = 1, and the second bracket holds exactly at z = 0 (D_i = 1). There the first bracket must fail:
      b_ik = 0 and a_ik = 1.
    - e = 1 means k is in I and c(k) = i, so (b) applies with i and k exchanged: b_ik = 1 or a_ik != 1.
      This contradicts b_ik = 0, a_ik = 1.
So no difference-free n-dimensional subspace exists. QED

## Checks (num/proof_check.py, output num/proof_check.out)
- the coordinate lemma against brute force: all 64 cases agree;
- for random alpha, beta and random tables (I, c), n = 2..7, 3,000 trials each: a pair of points of S with
  difference (alpha c, beta c, c), c in {e_i, e_k, e_i + e_k}, is found and verified directly in all 18,000;
- n = 2: all 768 combinations of table and (alpha, beta).
Consistent with the exhaustive subspace searches of 309 (n = 2, 3, and one n = 4 instance).

## What it says and does not say
- It turns the motivation of the two-layer card into a theorem: with self-feedback of this quadratic form,
  for every n, the one-layer normal form is unavailable whatever the degree of Phi and whatever the linear map.
- Feedback WITHOUT the factor z_i (r_1 = z_2 z_3 at n = 3) is not covered and behaves differently: there the
  309 search found linear graph coordinates. The proof uses r_j(e_j) = 0 and the term z_j in r_j.
- It is a statement about one normal form. These circuits accept exactly 2^-n and are undone by two opposite
  triangular maps; nothing is claimed about classification or about other rewrite systems.
