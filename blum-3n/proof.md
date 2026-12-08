# Blum's 3n - 3 floor: the function, the cases, and a proof of the last case that can be formalized

Source: I. Wegener, *The Complexity of Boolean Functions* (1987), Section 5.5. We did not have Blum's paper (TCS 28, 1984, 337-345). The book only sketches the last case (Lemma 5.5 and the wire count); sections 4 to 6 reconstruct it with the same ideas (free paths, free splits, collectors) and a different count. Tags: [book], [ours].

## 1. The function [book]
n = 2^k data bits x_0 .. x_(n-1); addresses a, b, c of k bits each; three more bits p, q, r.
N = n + 3k + 3 inputs.

    f = q (x_a x_b  or  p x_b (x_c + r))  or  (not q) (x_a + x_b)        (+ is XOR)

(The book writes x_c^r; the polarity of r does not matter.) For p = 0 this is Paul's function.
For a set S of data positions, F_S = all functions g on the N inputs with g = f whenever a, b, c are in S.
**Theorem.** g in F_S, |S| = s: every circuit over all two-input gates for g has at least 3s - 3 gates.
With S = everything: C(f) >= 3n - 3, on N = n + 3 log n + 3 inputs.

What is used about F_S:
- (R) for i in S, replacing x_i by ANY function of the inputs maps F_S into F_(S - i) (f does not read
  x_i unless an address is i). The number of inputs stays N; the circuit just no longer reads x_i.
- (V1) a = b = i, q = 1: g = x_i.   (V2) a = i, b = j, p = 0: g = x_i x_j for q = 1, x_i + x_j for q = 0.
- (V3) a = k, b = l, c = m, p = q = 1: g = x_k x_l or x_l (x_m + r).
So for s >= 1, g is not constant and not a literal, and it depends on every x_i, i in S.

## 2. Model
Nets, as in the folder [counting-mod-3](../counting-mod-3): a node is (op, two source functions, rank); a source is a constant, a literal,
or equal up to negation to a node of smaller rank. Min net = fewest nodes for g. In a Min net no node is
trivial, no two nodes are equal up to negation, every node depends on both sources (type AND: 8 ops, or
type XOR: 2 ops), every node is the output or has a user. "Reader of x_i" = node with a literal of x_i as
a source. "X uses Y" = a source of X equals Y up to negation.

## 3. The induction step by removal [book, details ours]
Min net for g in F_S, s >= 2, i in S. Readers of x_i: at least one.
- **I. Three readers.** x_i := 0: three nodes become erasable.
- **II. Two readers, one of type AND at x_i (N).** x_i := the constant that makes N constant. N and the
  other reader N' go. N is not the output (g' is not constant). A user of N goes too; if the only user is
  N' then N' is constant, and a user of N' goes.
- **IV. One reader G of type AND with two users.** x_i := the killing constant: G and two users go.
  (G is not the output.)
- **III. Every reader is of type XOR (one or two readers).** Let L be the reader of least rank,
  L = x_i + h + const; h does not depend on x_i. Substitute x_i := h + e. L becomes constant.
  L is not the output. Two users: three nodes go. One user D of type AND at L: choose e so that D becomes
  constant; D and a user of D go as well. One user D of type XOR, D = L + h' + const (D does not read x_i,
  else D = h up to sign): REBUILD: replace L, D by E = h + h' (at the rank of D, just below) and
  C = x_i + E (at the rank of D). Same function at the place of D, same number of nodes, still Min; the
  readers of x_i are C and the other old reader, both XOR. The sum over the readers of "number of nodes of
  larger rank" has dropped. Repeat. (The folder counting-mod-3 has this step for two variables; here one suffices.)
In every case: a net for some g' in F_(S - i) with three nodes fewer.

## 4. The last case [ours, after the book's Lemmas 5.1 to 5.5]
Min net for g in F_S, s >= 2, and for every i in S none of I to IV applies. Then for every i in S:
x_i has exactly one reader G_i, of type AND at x_i (kappa_i = the constant of x_i that makes G_i
constant), and G_i has exactly one user Q_i.
Tool (AGREE): if two inputs z, z' are such that every node reading a variable on which z, z' differ has the
same value on z and z', then all nodes have the same value on z and z'. (Induction on the rank.) More
generally: a node with different values on z, z' reads a variable where they differ, or uses a node with
different values.

(a) G_i != G_j for i != j. [5.1] Else kill it by x_i = kappa_i: nothing depends on x_j; against (V1).
(b) The output R is no G_m. Else x_m = kappa_m makes g constant in x_i; against (V1) for i != m.
(c) Live nodes H: R is live; a node that is no G and is used by a live node is live. So every live node
    other than R has a live user, and H is disjoint from G = {G_i}. (R has the largest rank in a Min net.)
(d) Q_i is live. [5.2] Take a = b = i, q = 1, x_m = kappa_m for the other m in S, and x_i = 0 against 1.
    g differs. A node with different values is G_i or uses such a node of smaller rank; the killed G_m agree.
    By induction on the rank: every node with different values is G_i, or (if it is live then Q_i is live).
    R differs and is live.
(e) Count. Let Z = live nodes that do not have exactly one live user. R is in Z (no user); every other
    member of Z has at least two. Live edges = pairs (Y, X), both live, X uses Y.
      edges >= (|H| - |Z|) + 2 (|Z| - 1).
    A node uses at most two nodes, and Q_i uses G_i, which is not live; different i give different G_i:
      edges <= 2 |H| - s.
    So |H| >= s + |Z| - 2, and the net has at least |G| + |H| >= 2s + |Z| - 2 nodes.
    **It remains to show |Z| >= s - 1.**
(f) Chains. Step(Y, Y') : Y, Y' live, Y' uses Y, and Y' is the only live user of Y. Following steps from a
    live node ends in a member of Z, its root. Let j in S be the index with G_j of largest rank.
    **Claim: the roots of Q_k, k in S - {j}, are different.** This gives |Z| >= s - 1.

## 5. Proof of the claim [ours]
Let k != l in S - {j} with the same root, rank(G_k) < rank(G_l) (the other order is symmetric). The chains
of Q_k and Q_l meet; let C be their common node of least rank. C uses P_k and P_l, where P_k is G_k if
C = Q_k, else the node before C on the chain of Q_k; likewise P_l. P_k != P_l (least rank), so one is the
first source of C and the other the second, up to negation.
Families of inputs: a = k, b = l, c = j; x_m = kappa_m for m in S - {k, l, j}; data outside S zero; p, q,
r, x_j as stated each time; z_st has x_k = s, x_l = t.
h_k (the other source of G_k) does not depend on x_k, x_l, x_j (their readers have rank >= rank G_k).
h_l does not depend on x_l, x_j. So G_k(z_st) does not depend on t.

(F1) If x_j = kappa_j in the family, z, z' in it, and C(z) = C(z'), then g(z) = g(z').
     Proof: every live node X with X(z) != X(z') lies on the chain of Q_k or of Q_l, below C. Induction on
     the rank: X uses a node Y of smaller rank with different values (X reads no variable that differs,
     being no G). Y is not a killed G. Y = G_k: X = Q_k. Y live: Y is on a chain below C, so Y is not a
     root, its only live user is the next node of the chain, that is X; and X != C. R is on no chain
     below C, so R agrees.
(F2) If x_j = kappa_j, z, z' in the family and G_k(z) = G_k(z'), then P_k(z) = P_k(z'). Same for l.
     Proof: every live X with different values is reachable from Q_l by live edges (the descent ends in
     G_l, since G_k agrees). P_k is live, on the chain of Q_k below C. If it were reachable from Q_l: the
     live path from Q_l follows the chain of Q_l up to C at least, so P_k is on the chain of Q_l (against
     the choice of C) or reachable from C (against the ranks).
(A) q = 0, p = 0, x_j = kappa_j: g = s + t. **C is of type XOR.** Suppose C is of type AND:
    some value v of the P_k source makes C constant. P_k depends on s only (F2). If P_k(s0) = v: C(z_s0,0) =
    C(z_s0,1), so g agrees by (F1): no. Else P_k is constant and C is a function of P_l, hence (F2) of G_l:
    two inputs with the same G_l have the same g. G_l = AND-type in x_l and h_l(s): if h_l is absorbing
    at some s0 then G_l(z_s0,0) = G_l(z_s0,1); else G_l(z_0t) = G_l(z_1t). Both against g = s + t.
(B) q = 1, p = 1, x_j = kappa_j, r = kappa_j (so x_j + r = 0): g = s t. **h_l depends on s here.**
    Else G_l depends on t only, P_l on t only, P_k on s only, C = P_k + P_l + const, so
    C(z_00) + C(z_01) + C(z_10) + C(z_11) = 0. Then C(z_00) = C(z_11), or C(z_11) equals C(z_01) or
    C(z_10); by (F1) g(z_11) = 1 would equal a value 0.
(C) q = 1, p = 1, r = kappa_j, x_j = not kappa_j (so x_j + r = 1): g = s t or t = t. h_l is as in (B)
    (it does not read x_j): take s1 with h_l(s1) absorbing. Then G_l(z_s1,0) = G_l(z_s1,1), and G_l is
    the only reader of x_l: by AGREE g(z_s1,0) = g(z_s1,1). But g = t. Contradiction.
(C) is where the third address, p and r are used, and why j is the G of largest rank.

## 6. The theorem
Induction on s. s <= 1: nothing to show. s >= 2: a Min net; if some i in S is in case I to IV, three nodes
fewer for S - i; else Section 4: at least 2s + (s - 1) - 2 = 3s - 3 nodes.
On HasBinarySize: a circuit of size m gives a net with at most m nodes (`of_size`).

## 7. Floors on the way
- Cases I to IV alone, and in the last case only "x_i := kappa_i removes G_i and Q_i": 2s - 2.
- With (a) to (e) and |Z| >= 1: 2s - 1.
