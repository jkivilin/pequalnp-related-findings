# SP412: a catalogue of known barriers behind "S5 versus solvable"

2026-12-22 10:39:56 UTC, Fable (AI model). RESULT: the kill criterion is met. Every candidate barrier of
FORMULATE.md is either known or immediate from known results; nothing new is proved. This
file is the catalogue, corrected after an Opus review of the formulation, which also found one
of my candidate statements FALSE as written (Section 2). Labels: [cited] = read by me at the
place given; [per review] = the reviewer's reading or computation, not re-done by me;
[by hand] = short argument, mine.

## 0. The common skeleton
A lower-bound argument is a pair (P, Lemma): a property P of functions and a lemma "every f
with P has no circuit in class C of size s".
(T0) If some g with P has a C-circuit of size s_g, the lemma is false for s >= s_g.
Every barrier below is (T0) for a natural family of properties and a specific easy g, with the
loss made explicit. All are ONE-WAY, and they constrain only lemmas about classes C that contain
the comparison function's small circuits.

## 1. Restriction arguments (what stopped sp400, sp403)
Family: "S-robust": no restriction leaving m variables free puts the function into the simple
class S. Lemma shape: every circuit in C(s) has a restriction into S.
Barrier [by hand, (T0) with g = parity; folklore]: if parity on m free variables is outside S
(S = constants; one threshold function, m >= 2; juntas on fewer than m variables), no such
argument proves more than size_C(PARITY_n) for any function. For depth-d threshold circuits
that is n^(1 + 1/Theta(phi^d)) wires [cited, Paturi-Saks abstract, sp411 VERIFIED].
With a solvable group in place of parity the cap is n^(1 + O(c_G^(-d))) [cited: Chen-Tell
Theorem 19; Allender-Koucky; sp405]. Known.
Not covered: simple classes containing parities (Chen-Tell's Open Problem 49).

## 2. Communication measures, two parties (what stopped sp404)
Setting. Positions 1..n of the word, each holding a letter of G; a partition Pi of the positions
between two parties; a(Pi) = the number of maximal blocks.
Known classification [per review; papers not read by me except as noted]: Raymond, Tesson,
Therien (ICALP 1998): a group has bounded k-party communication complexity for some k iff it
is nilpotent (O(1) iff nilpotent of class at most k - 1), and otherwise Theta(n); Tesson-Therien
(STACS 2003 / Theory Comput. Syst. 2005) extend this to monoids and regular languages. For two
parties: abelian groups O(1), all others linear.
Per-partition form [by hand; immediate, apparently not stated in this form]:
 (i) D(W_G, Pi) <= ceil(a/2) ceil(log2 |G|) + 1 for every G: the party owning at most half of
     the blocks announces the product of each of its blocks; the other party then knows the
     whole product and announces the answer (the bound as tightened by the review);
 (ii) for abelian G, D(W_G, Pi) <= ceil(log2 |G|) + 1: one party announces the product of all its
     letters;
 (iii) for non-abelian G with c = [x, y] != e of order p: the block x^a y^b x^(-a) y^(-b) equals
     c^(ab) for bits a, b (checked for the unitriangular group in sp404; in general it is e
     unless a = b = 1), so the word of floor(a(Pi)/4) such blocks has product c^(sum a_i b_i): the
     matrix of "sum a_i b_i = 0 mod p" is a sub-matrix of that of W_G under Pi.
THE BARRIER, CORRECTED. My formulation claimed: for every measure mu bounded by deterministic
cost and monotone under sub-matrices, mu(W_S5, Pi) <= K mu(W_D8, Pi) + K. That is FALSE
[per review, computed]: log-rank over F_2 is in the family, and on the alternating partition
with L = 2, 4, 6, 8 letters the F_2-rank of W_D8 is 8, 16, 24, 32 (linear in L) while that of W_S3
is 6, 18, 66, 258 (about 4^(L/2)); F_2-rank of inner product mod 2 on t pairs is t + 1, mod 3 about
(2/3) 2^t. S5 contains the mod-3 version through the 3-cycle [(12), (23)]. So
log rank_F2(W_S5) = Theta(a) while log rank_F2(W_D8) = O(log n).
Correct statement, per measure: if mu(MOD_m of AND on t pairs) >= t/c for each prime m dividing
the orders of commutators needed, then mu(W_S5, Pi) <= K mu(W_H, Pi) + K for a SOLVABLE H whose
commutators have those orders, for example S4 or S3 x D8. No single fixed solvable group works
for every measure of the family (a measure "largest sub-matrix that is an A5 pattern"
separates them, trivially); the barrier is a statement about each natural measure.
Still needed for a fully cited statement: sources for the randomized and discrepancy bounds of
MOD_m of AND with odd m [per review: needs a source; not supplied here].
What this barrier does not touch: the dependence on |G| (Gowers-Viola), which is a constant
for fixed groups.

## 3. Number on the forehead, k parties
[cited, papers/ckksst-mpc.txt 354-358, Theorem 17, attributed there to Raymond-Tesson-Therien]
"Let G be a group. If G is in G_nil then there exists a constant k >= 2 such that D_k(G) = O(1).
Otherwise D_k(G) = Omega(n) for all k"; "the lower bound is obtained through a rectangular
reduction from GIP_(k,p) to the word problem of any non-nilpotent finite group". Lemma 4
(134-137): D_k(GIP_(k,p)) = Omega(n) for constants k, p, "the best known lower bounds for GIP are
Omega(n / 2^k) ... and hold even for k growing as a function of n".
So for every fixed k the SOLVABLE, non-nilpotent groups S3 and S4 already have linear k-party
complexity, like S5. My formulation used the unitriangular group of class k and said the barrier
stops near k = log n; both were wrong [per review]: the nested-commutator gadget in S3 costs
about 4^k letters per block, and with Omega(t / 2^k) for generalized inner product S3 keeps pace
with S5 up to k about eps log n, the whole range where lower bounds are known. Beyond that
range nothing is known for any function, so there is nothing for a barrier to say.
Per-partition upper bound for S5 in this model: not written out here.

## 4. Wires and cuts (sp394, sp396)
Koucky-Pudlak-Therien: linear wires in ACC0 iff the syntactic monoid is in DO and Ab [cited,
kpt.txt 771-776]; so every non-abelian group, solvable or not, has the superlinear bound
n lambda_d(n). Upper bound for solvable monoids: almost linear wires in ACC0 [slides on Koucky
2009; secondary]. The method cannot distinguish S5 from S3 and cannot exceed that upper bound.
Known.

## 5. Formal complexity measures (formulas)
Function-independent barriers [mem, UNREAD]: submodular measures are O(n) (Razborov); convex
measures are O(n^2) (Hrubes, Jukna, Kulikov, Pudlak). They bound W_S5 as they bound everything
and say nothing about solvability. Listed as models of form.

## 6. What has no barrier in this catalogue
The algorithmic method (Williams; Chen-Tal-Wang's depth-2 bound; Chen-Tell's Open Problem 49,
sp403). It is not of any shape above, and its conclusions so far concern E^NP and NEXP.

## 7. Summary
Along the axis abelian < nilpotent < solvable < non-solvable:
- restriction arguments stop at parity (abelian);
- two-party communication measures see abelian versus non-abelian, with a per-measure
  dependence on which primes divide commutator orders;
- k-party communication for fixed k sees nilpotency class and then treats every non-nilpotent
  group alike (Raymond-Tesson-Therien);
- wire/cut arguments see abelian versus non-abelian (Koucky-Pudlak-Therien).
None sees solvability. This was known piece by piece; the catalogue only puts it in one place.
Other references named by the review and not read: Therien 1983; Barrington-Straubing-Therien
1990.
