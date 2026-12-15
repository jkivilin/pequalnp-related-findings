# 319: the cluster on linear images of G = {z = x*y} (bitwise) under 68e508f7b504

Notation. V = F2^(3n), G = {(x, y, x&y)} (4^n points), S = D(G) for D in GL(V). K = GF(2^n); V = K^3 after a
choice of F2-basis; a K-line is K v (2^n points). For a point s of S, c_S(s) = #{a in K, a != 0 : a s in S}
(so a = 1 counts; the number of points of S on K s is c_S(s) + 1, counting 0).

## 1. Map

Core A, explicit hitting sets. 3e7ee2311bf0 (any explicit set of 2^((2-delta)n) points meeting every S off 0),
ea3b285a9878 (poly(n) explicit n-spaces meeting every S outside every quadric), parents 5071687c2449 and
78bdd03348b7. Known: a (2n+1)-dimensional subspace works (Chevalley-Warning), 2^(2n+1) points; no subspace of
dimension <= 2n works, no union of two such (TheLarkInn on 5071), no Hamming ball of radius 0.22 n
(f071dc907e70, proved), and a set must meet (4/3)^n cosets of any n-space (4c5f32690cb4). Random sets of
n^2 2^n points work (union bound over < 2^(9n^2) maps), as do 220 n^2 random n-spaces (djeidy on ea3b).
Lower bound: 2^n points (density of S is 2^-n). Nothing explicit below 2^(2n) is known; 3e7ee is open.

Core B, K-lines. e1e5d782adbc: (T_C) for all large n and every S, fewer than 4^n/32 nonzero s in S have
c_S(s) + 1 > n^C.
- 27718ce34332 is the same count for S = G written in a basis B of K: (M_a D_x + D_(M_a x) M_a) y = 0 says
  exactly a (x, y, x&y) in G. It asks for probability 0.99 instead of 31/32, so (T_C) for S = G gives
  27718 only with 0.968; the two are the same phenomenon, not literally one statement.
- (T_C) => 51755c10abec with bound 4^n/(32 n^C): if S' = S ∩ {q = 1} is nonempty then |S'| >= 4^n/16
  (q o D on the graph is a nonzero polynomial of degree <= 4 in 2n variables); at least 4^n/32 points of S'
  have at most n^C points of S on their line, so they lie on at least 4^n/(32 n^C) distinct lines.
  Contrapositive: an S and q with S' nonempty meeting fewer lines refutes (T_C).
- (T_C) => 6fa0865c5ace: B_0 is the identity, so a = 0 is a valid choice. (T_C) => fc419f72a9b6 with the
  one-element list {identity}. So both only matter if (T_C) fails; neither implies (T_C).
- If (T_C) holds, S meets at least 4^n/(32 n^C) of the about 4^n K-lines, so 300 n^(C+2) random K-lines meet
  every S (union bound over 2^(9n^2) maps): the K-line version of djeidy's random n-spaces, with 3n bits per
  space instead of 3n^2. With 51755 the same holds outside each quadric. Still not explicit.

Core C, transfer by fixed maps. 88c2aef73587 (n^k arbitrary functions) is refuted at k = 4 by djeidy; its two
deterministic lemmas are card aa688c14e8c0, proved here in Lean (handin/aa688c14e8c0.lean). 30f03563d321 is the
same with LINEAR automorphisms, where routing is impossible; TheLarkInn proposes YES. dfe12d35a34a (verified)
is the linear case without the size bound on H. 449b1f127c4d (open) is the version with d tests.

## 2. Results on core B (aligned case S = G in a basis B of K)

(a) Dependent triples carry exponentially many multipliers, in every basis. Let P0 = {(x, y) : x&y = 0}
(3^n points). The points (X, Y) with (x, y) in P0 lie in K^2, which has 2^n + 1 lines through 0, and
a (x, y, 0) in G iff a (X, Y) in P0. By Cauchy-Schwarz the number of ordered pairs of nonzero points of P0 on
a common line is at least (3^n - 1)^2/(2^n + 1), so the mean of c over P0 is at least (3^n - 1)/(2^n + 1),
about 1.5^n. The same holds for x&y = x and x&y = y (apply the letter symmetries). Hence the mean of c over
all points is at least about 3 (9/8)^n: NO first-moment (Markov) argument can prove (T_C); the F2-dependent
triples (X, Y, Z dependent; at most 7*3^n points of any S by TheLarkInn's lemma on fc419) must be removed
first. 7 (3/4)^n < 1/64 from n = 22 on.
Numerics (num/aligned2.out): mean c on this class 24.4-25.6 at n = 8 (1.5^8 = 25.6), 1475-1518 at n = 18
(1.5^18 = 1478), for polynomial, random and normal bases.

(b) The exponent C cannot be below 1 (for infinitely many n under Artin's conjecture for 2). Let n + 1 = p be
prime with 2 a primitive root mod p (n = 2, 4, 10, 12, 18, 28, 36, 52, 58, 60, ...). Let g in K have order p
and B = {g, g^2, ..., g^n} (a basis: the minimal polynomial of g is 1 + t + ... + t^n; this is the type-I
optimal normal basis). For 1 <= j <= n: g^j g^k = g^(k+j) for k != -j mod p, and g^j g^(-j) = 1 = sum of B.
So in coordinates (g^j x)_i = x_(i-j) + x_(-j) for i != j, and (g^j x)_j = x_(-j). If x_(-j) = y_(-j) = 0
then g^j acts on x, y and x&y by the same partial permutation, so g^j (x, y, x&y) is in G. Hence
c(x, y) >= 1 + #{k : x_k = y_k = 0}; the number of such k is binomial(n, 1/4), at least n/8 except with
probability exp(-n/32). (Conversely, if (x_(-j), y_(-j)) != (0, 0), then g^j works only if y = 0, x = 0 or
x = y.) So for these n, all but a 2^(-n/50) fraction of the points have more than n/8 points of G on their
line: (T_C) and 27718 fail for every C < 1 along this sequence.
Checked: the inequality on all 4^4 points (n = 4) and on 4000 sampled points each for n = 10, 12
(num/aligned.py); equality on 57-64 percent of points with x, y, x+y nonzero.

(c) Independent triples, numerics (num/aligned2.out, 500-3000 sampled points per row):
mean c = 1.65-1.95 for random bases (n = 8..18), 3.2-5.6 for the polynomial basis, 4.4 / 5.3 / 7.0 for the
normal basis at n = 10 / 12 / 18 (n/4 + 1 = 3.5 / 4 / 5.5); the largest c seen is 53; no point with c > n^2.

(d) Why linear growth looks like the truth (heuristic, not a proof). A multiplier works for a constant or
1/poly fraction of points when its matrix in the basis B is a partial permutation plus a matrix of rank
O(log n) (it then works whenever the few "pivot" letters are 00). For a multiplier that sends all but d
basis elements into B: sum over a != 0 of |aB ∩ B| = n^2 exactly (each ordered pair of basis elements has one
ratio), so at most n^2/(n - d) multipliers do this. So the mechanism of (b) gives at most about n multipliers.
A proof of (T_C) for C > 1 needs the converse: a multiplier that works on a 1/poly fraction of independent
triples is of this form ("overlap rigidity", as in tommaso-cesari's proposal on 30f03563d321).

## 3. Files
handin/aa688c14e8c0.lean (+ check file), lean/SP319/Route.lean, num/aligned.py, num/aligned2.py,
num/aligned2.out, texts/*.txt.
