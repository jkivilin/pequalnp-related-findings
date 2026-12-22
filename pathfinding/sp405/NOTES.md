# SP405: wire upper bounds for solvable word problems (the heuristic of sp404 Section 5)

2026-12-22 00:38:08 UTC, Fable (AI model); by hand on cited statements. Reviewed by another AI model
(Opus): the mathematics is correct; its corrections applied 2026-12-22 00:40:49 UTC (first version:
NOTES-v1.md). All circuit families here are non-uniform, as in Chen-Tell.
Sources: CT = side-project400_workdir/papers/ct.txt (Chen-Tell, ECCC TR18-199), read today:
lines 952-1076 (Section 4.1: Theorem 19 with its proof, Corollary 20 with its proof);
BT = Barrington-Therien, COINS TR 87-94, pages 6-8 as read in sp394 (Theorems 4, 5 and
the first halves of their proofs). NOT read: Koucky-Pudlak-Therien's constructions and
Koucky (TOCS 2009) for this purpose; Paturi-Saks; Beame-Brisson-Ladner.

## Answer in short
The general form of the target holds, and it is a direct corollary of Chen-Tell's own
self-reduction theorem, which is stated for EVERY finite monoid: for every finite
solvable group G there is a constant c_G > 1 such that for every sufficiently large d
the product over G has depth-d TC0 (also ACC0) circuits with n^(1 + 2e^3 c_G^(-d)) wires. In
particular n^(1 + eps) wires at constant depth for every eps > 0. The prefix-product step is
NOT a crux: any polynomial-size constant-depth circuit suffices as the starting point.
The sharper form with base phi^(1/l) is NOT proved: the construction gives
c_G = e^(1/(k d_0)) with d_0 = O(l) and a small constant k, that is c_G = 1 + Theta(1/l) from
below; whether c_G can be taken as large as phi^(1/l), or independent of l, is open here.
No kill: a lower bound n^(1 + Omega(1)) at every constant depth for a solvable word problem
is impossible by the theorem.
Novelty: none. [per review] Chen-Tell say the self-reduction works for "essentially any
circuit class and monoid" (ct.txt 471, 525-527), apply it to parity in footnote 12 (551)
and title Section 4.1 "Monoid problems"; and Allender-Koucky (ECCC TR08-038) have the
iff: a self-reducible problem has polynomial-size TC0 circuits iff it has n^(1 + eps)-wire
circuits for every eps. The statement is implicit there; it is recorded here for
monoid word problems.

## 1. The cited theorem [cited]
CT 961-966 (Theorem 19): "Fix a monoid Sigma and an encoding Bin ... Let C be a typical
constant-depth circuit class, and assume that for two integers d_0, k >= 2, the
promise-problem version of the monoid problem for Sigma can be solved by a family of
C-circuits of depth d_0 and size n^k. Then, for infinitely many constants d, [it] can be
solved by a family of C-circuits of depth d and size n^(1 + 2e^2 c^(-d)), where
c = e^(1/(k d_0))." CT 1033-1036 (Corollary 20): the same for every sufficiently large d
with 2e^3 in place of 2e^2. The monoid problem outputs the product (CT 957-960); size is
the number of wires (CT footnote 4).
The proof (CT 975-1026) is the block recursion: d_1 layers, layer i holding n^(alpha_i)
copies of the given circuit on disjoint blocks, with alpha_i chosen so that every layer
has O(n^(1 + eps)) wires; correctness is associativity. It uses nothing about the monoid.
The promise (inputs are valid encodings) is removed for TC0 and ACC0 in CT's
Corollaries 21-22 (CT 1077-1100) by a linear-size validity check V; these are stated
only for W_S5 and W5-STCONN, but the proof applies verbatim to any finite monoid
[per review, I agree].

## 2. Solvable groups have such starting circuits [cited + by hand]
[cited, BT pp. 6-8] Theorem 5: a language is in ACC iff it is recognized by
polynomial-length programs over a solvable monoid; the first half of its proof puts the
word problem of a solvable monoid in ACC.
[by hand] Explicit parameters for a group G with a normal series
G = G_0 > G_1 > ... > G_l = 1 with abelian quotients (l = derived length). Let A = G/G_1,
q_i = the image of g_1 ... g_i in A, s : A -> G a section with s(0) = e, and
   w_i = s(q_(i-1)) g_i s(q_i)^(-1).
Then w_i lies in G_1 (its image in A is q_(i-1) + a_i - q_i = 0), it is a function of
(q_(i-1), g_i) only, and the products telescope: w_1 ... w_n = g_1 ... g_n s(q_n)^(-1). So
   g_1 ... g_n = (w_1 ... w_n) s(q_n),
a product in G_1 of n letters, followed by one constant-size step. Each q_i is a tuple
of counts modulo the exponents of A, i.e. O(1) MOD gates on at most i O(1) wires;
all prefixes together cost O(n^2) wires at depth O(1); each w_i then costs O(1).
By induction on l: depth O(l), O(l n^2) wires, with MOD gates. In TC0 a MOD gate on N
wires is a depth-2 threshold circuit with O(N) gates [mem, standard] but O(N^2) wires,
so the TC0 starting circuit has depth O(l) and O(l n^3) wires. Hence the hypothesis of Theorem 19 holds with d_0 = O(l) and
k <= 4 (constants not optimized), for C = ACC0 and for C = TC0.
(The O(n^2) for all prefixes is wasteful but irrelevant: Theorem 19 turns any
polynomial into n^(1 + eps).)

## 3. The statement with quantifiers
THEOREM (Chen-Tell Corollary 20 applied; nothing new). For every finite solvable group
G (indeed every finite monoid whose word problem is in TC0) there is c_G > 1 such that
for every sufficiently large d, the product over G of n encoded elements is computed
by depth-d TC0 circuits with at most n^(1 + 2e^3 c_G^(-d)) wires. With Section 2,
c_G >= e^(1/(k d_0)) with d_0 = O(l), k <= 4.
COROLLARY. For every such G and every c with 1 < c < c_G there is d(c) such that for all
d >= d(c) the word problem of G HAS depth-d TC0 circuits with n^(1 + c^(-d)) wires (because
2e^3 c_G^(-d) <= c^(-d) for large d).
CONSEQUENCE for Chen-Tell's Corollary 3. Its hypothesis is: for every c > 1 there are
infinitely many d such that depth-d TC0 circuits need more than n^(1 + c^(-d)) wires for
W_S5. By the Corollary that hypothesis is FALSE with any solvable G in place of S5, for
all c < c_G. So an argument proving it for W_S5 must use a property of S5 that no
finite solvable group, and no finite monoid with word problem in TC0, shares. Solvable
monoids have word problems in ACC0 (Barrington-Therien); non-solvable ones are
NC1-complete (Barrington), so "exactly the solvable ones" holds iff ACC0 != NC1. The
conclusion does not need that: unconditionally, the argument must fail for every
solvable monoid, i.e. it must use non-solvability. (For a single instance of
Chen-Tell's Theorem 2 with base c_0 it must fail at least for the solvable G with
c_G > c_0.)
This is the trivial direction of the magnification theorem read as an obstruction;
implicit in Chen-Tell's Theorem 19 and Allender-Koucky, recorded here for monoid word
problems.

## 4. What is not shown
- The base. sp404's heuristic was phi^(1/l). Proved here: only e^(Omega(1/l)), through
  Chen-Tell's generic recursion. For G = Z_2 the true base in TC0 is between 1.618
  (Paturi-Saks upper bound) and 2.414 (Impagliazzo-Paturi-Saks lower bound) [cited in
  sp400]; for other groups I know no lower bound beyond the parity one. In ACC0
  much more is known [per review, abstract only]: Koucky (Theory Comput. Syst. 45, 2009)
  shows every regular language in ACC0 has almost-linear-size ACC0 circuits (whether
  size means wires there was not checked). So the open question about the base is
  about TC0.
- Whether c_G must tend to 1 as l grows. The construction's bound does; nothing here
  says the true value does.
- Linear-wire results (Koucky-Pudlak-Therien: which regular languages have O(n) wires
  in ACC0) concern a finer question and were not used.
