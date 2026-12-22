# SP412 step 1: formulating barrier statements for "S5 versus solvable"

2026-12-22 10:35:04 UTC, Fable (AI model). A FORMULATION for review; nothing here is proved yet beyond short
arguments marked [by hand]. Not reviewed.
Sources behind this note (own projects, with what they read): sp400 (Chen-Tell, Impagliazzo-
Paturi-Saks), sp404 (Kane-Williams, Gowers-Viola), sp405 (Chen-Tell Thm 19, Allender-Koucky,
slides on Koucky 2009), sp396 (Pudlak 2005 report, Koucky-Pudlak-Therien = KPT), sp411/VERIFIED
(Paturi-Saks abstract, Allender-Koucky abstract). UNREAD and named below from memory or from
citations: Tesson-Therien on the communication complexity of regular languages (KPT's
reference [13]); Razborov on submodular complexity measures; Hrubes-Jukna-Kulikov-Pudlak on
convex measures; Hrubes-Wigderson-Yehudayoff-type barriers for rank methods; Babai-Nisan-Szegedy;
Raz's bound for generalized inner product.

## 0. Notation
G a finite group; W_G^n : G^n -> {0,1}, 1 iff the product is the identity (letters encoded in
ceil(log |G|) bits). "Solvable side" = word problems of solvable groups: in ACC0 [cited,
Barrington-Therien], with n^(1 + eps)-wire constant-depth circuits [cited, Allender-Koucky; Koucky
via slides], hence useless for TC0 != NC1.
A LOWER-BOUND ARGUMENT, for this note, is a pair (P, Lemma): a property P of Boolean functions
and a lemma "every f with P has no circuit in the class C at size s". The trivial fact
   (T0) if some g with small C-circuits has P, the lemma is false at s >= size_C(g)
is the common skeleton of all barriers below. A barrier THEOREM needs more: a natural family of
properties (an "argument shape") and a proof that W_S5 has no property in that family which
some fixed easy function lacks, with explicit loss. The candidates differ in the family.

## 1. Shape X1: restrict, then land in a simple class
Family: P = "S-robust at m": for every restriction leaving at least m variables (or letters)
free, the restricted function is not in the class S. Lemma shape: every circuit in C(s) has
such a restriction into S. (Impagliazzo-Paturi-Saks: S = constants; Kane-Williams: S = few
bottom gates; Tell: S = one threshold function.)
CANDIDATE C1 (restriction cap). If PARITY restricted to any m free variables is not in S
(true for S = constants, S = single threshold functions with m >= 2, S = juntas on fewer
than m variables), then any lower bound proved in shape X1 for ANY function, in particular
W_S5, is below size_C(PARITY_n). For threshold circuits of depth d that is n^(1 + O(phi^(-d)))
wires [cited, Paturi-Saks abstract].
- One-way; proof is (T0) with g = parity [by hand, two lines].
- Covers: what stopped sp400 and the "collapse to one threshold function" of sp403.
- Does not cover: S containing parities (Chen-Tell's Open Problem 49 lives there); arguments
  that use the target function during the restriction.
- Known? In substance yes: sp400's review treated it as the standard observation, and
  Kane-Williams say the parity bounds cannot be extended "in the way we seek" [cited, sp404].
  I know no reference that states it as a theorem. Too easy to be a result.
CANDIDATE C1' (the same with solvable groups in place of parity). Replace parity by W_G for
a solvable G and the cap by size_C(W_G^n); with Chen-Tell's Theorem 19 the cap is
n^(1 + O(c_G^(-d))). This is sp405. Known (implicit in Chen-Tell / Allender-Koucky / Koucky).

## 2. Shape X2: measures that factor through communication
Family: P = "mu(f, Pi) >= l" where Pi is a partition of the input positions among k parties
and mu is any measure with (i) mu <= c * (deterministic k-party cost) and (ii) mu monotone
under restricting inputs to a subset (sub-matrices / sub-tensors). Examples: deterministic and
randomized communication, log(1/discrepancy), log rank, log sign-rank, corruption. Lemma shape:
circuits in C(s) have small mu. (Hajnal et al., Nisan, Forster et al. at depth 2 [cited via
Kane-Williams]; Gowers-Viola.)
For a two-party partition Pi of the n positions let a(Pi) = the number of maximal blocks
(alternations).
CANDIDATE C2 (communication dichotomy, two parties) [by hand; to be proved in step 2].
 (i) For every finite group G and every Pi: D(W_G^n, Pi) <= ceil(log2 |G|) a(Pi) + 1.
 (ii) If G is abelian: D(W_G^n, Pi) <= 2 ceil(log2 |G|) for every Pi.
 (iii) If G is non-abelian, fix x, y in G with c = [x, y] != e and p = ord(c). For every Pi, a
     sub-matrix of the communication matrix of W_G^n is the matrix of
     "sum_i a_i b_i = 0 mod p" on t = floor(a(Pi)/4) pairs of bits, through the block
     x^(a_i) y^(b_i) x^(-a_i) y^(-b_i) = c^(a_i b_i) (the sp404 gadget; it needs no centrality).
     Hence every measure of the family is at least its value on inner product mod p on
     floor(a(Pi)/4) bits: Omega(a(Pi)) for randomized cost, log(1/discrepancy), log rank and log
     sign-rank [the values for inner product mod p: cited from memory, to be pinned down].
 BARRIER FORM. For every measure mu of the family there is a constant K (depending on mu and
 on the two groups only) with mu(W_S5^n, Pi) <= K mu(W_D^n, Pi) + K for every n and every Pi, D
 the dihedral group of order 8. So an argument of shape X2 that gives the size bound s for W_S5
 gives it, with l replaced by l/K, for W_D; and W_D has ACC0 circuits and n^(1 + eps)-wire
 constant-depth circuits. One-way.
- Covers: sp404 (discrepancy, sign rank, Gowers-Viola-type mixing used through
  communication), and the depth-2 small-weight bounds.
- Does not cover: (1) bounds whose strength is in the DEPENDENCE ON |G| (Gowers-Viola's
  Omega(t log |G|) for growing groups): for fixed groups that is a constant; (2) more than a
  constant number of parties, see C3; (3) measures not bounded by deterministic cost.
- Known? Very likely in substance: Tesson-Therien classify the communication complexity of
  regular languages (UNREAD; KPT cite it), and Gowers-Viola remark that abelian groups cost
  O(1) and "certain other groups" inherit bounds from inner product [cited, sp404]. What may
  be new is only the per-partition form with an explicit constant and its use as a barrier
  statement. To be checked before any claim.
CANDIDATE C3 (number on the forehead, k parties, k constant) [by hand, sketch].
 Replace D by the group U_(k+1) of upper unitriangular (k+1) x (k+1) matrices over Z_2
 (nilpotent of class k). A depth-k commutator word in k letters, one per party, equals a
 central element raised to the product of the k bits, so generalized inner product on t blocks
 is a restriction of W_(U_(k+1)) on O(4^k t) letters. With the known Omega(t / 4^k) bound for
 generalized inner product [mem: Babai-Nisan-Szegedy] and the trivial upper bound for W_S5,
 the barrier form holds for every FIXED k with a constant depending on k.
- Does not cover: k growing with n. For k >= log n no lower bounds are known for any explicit
  function [mem], and a polylogarithmic bound there for W_S5 would separate ACC0 from NC1
  through the Yao / Beigel-Tarui representation [mem]. The nilpotent group used above grows
  with k, so the barrier says nothing in that regime. This is the place where a
  communication argument is NOT excluded by C2/C3.
- Known? I do not know a statement of this form. The ingredients are standard.

## 3. Shape X3: paths and cuts in the circuit graph (wires)
Family: the Pudlak / KPT property "disjoint paths between random position sets at every
scale", certified through communication across cuts. Lemma: n lambda_d(n) wires.
CANDIDATE C4. For every non-abelian G the property holds for W_G (with a neutral letter) as
it does for S5, because the certificate is two-party communication (C2); and solvable G have
ACC0 circuits with O(n g_d(n)^2) wires [slides on Koucky 2009; secondary]. So the method gives
the same n lambda_d(n) for S5 and for S3, and cannot exceed about n g_d(n)^2.
- Known: KPT's Theorem 14 already says that linear wires in ACC0 characterize a class of
  monoids that contains no non-abelian group [cited, sp394]; with Koucky's upper bound the cap
  is the literature's. Nothing new.

## 4. Shape X4: formal complexity measures (formulas)
Family: measures mu on functions with mu(literal) <= 1 and mu(f AND g), mu(f OR g) <=
mu(f) + mu(g); they lower-bound formula size. Known barriers [mem, UNREAD]: submodular
measures are O(n) (Razborov); convex measures are O(n^2) (Hrubes, Jukna, Kulikov, Pudlak);
rank-type measures have their own barriers (Hrubes-Wigderson-Yehudayoff-style).
CANDIDATE C5. Such barriers are function-independent (they bound mu for every function),
so they apply to W_S5 as they stand and say nothing specific about solvability. Recorded as
a model for the FORM of a barrier theorem, not as a candidate of ours.

## 5. Assessment against the kill criterion
- C1, C1', C4, C5: known or folklore, or immediate from (T0).
- C2: provable in a page; covers exactly what blocked sp404; probably known in substance
  (Tesson-Therien, unread). Its value would be the explicit per-partition constant and the
  barrier phrasing.
- C3: the only candidate I cannot place in the literature; provable with standard
  ingredients for fixed k; and it marks precisely where the barrier stops (k about log n).
Recommendation for step 2: prove C2 and C3 together as one theorem ("communication measures
with a bounded number of parties see abelian versus non-abelian and nilpotency class, never
solvability"), after reading Tesson-Therien to see how much is theirs (paper not on file; I
will look for a free copy and otherwise ask the user). If the review judges C2 + C3 known or
too weak, the kill criterion is met and the honest result of 412 is this catalogue.
Not attempted: a barrier for the algorithmic method (sp403, Chen-Tal-Wang), which is the one
technique in our notes with no shape here.
