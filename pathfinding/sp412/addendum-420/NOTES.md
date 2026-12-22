# SP420 (queue item 10): the two gaps left in the sp412 catalogue

2026-12-22 11:41:35 UTC, Fable (AI model); by hand; second version after an Opus review (first: NOTES-v1.md), which confirmed Lemma 1 for
all m >= 2, Corollary 3 and Proposition 4, and reran the rectangle check for m = 6, 8, 9. Lemma 1 is also checked numerically
[computed: tools/normcheck.py, out/normcheck.out, under fate]: the spectral norm bound for all
m = 2..9, t = 1..6, c != 0 (largest ratio norm/bound 1.0, attained at m = 2), and the rectangle
inequality over ALL rectangles for m = 2..5, t = 1..3 (largest ratio 1.0000 at m = 2, where the
bound is tight; at most 0.82 for m >= 3). Nothing here is new mathematics: both parts are
classical arguments written out because the catalogue lacked a checkable statement.

## Gap 1: randomized and discrepancy bounds for MOD_p of AND, p an odd prime
Function: IP_p(x, y) = 1 iff sum of x_i y_i = 0 mod p, for x, y in {0,1}^t (two parties, x with
one, y with the other). Put w = exp(2 pi i / p), gamma_p = cos(pi / (2p)) < 1.

LEMMA 1 [proved here; FOLKLORE: the Lindsey / spectral argument mod m; Chor-Goldreich for
m = 2, and Babai-Nisan-Szegedy and Grolmusz use the method; no specific source is cited for
general m]. For every rectangle A x B in {0,1}^t x {0,1}^t,
   | #{(x,y) in A x B : IP_p = 1} - |A||B|/p |  <=  (1 - 1/p) (2 gamma_p)^t sqrt(|A||B|)
                                                <=  (1 - 1/p) gamma_p^t 4^t.
Proof. [IP_p = 1] = (1/p) sum over c in Z_p of w^(c <x,y>). The c = 0 term gives |A||B|/p. For
c != 0 the 2^t x 2^t matrix M_c = (w^(c <x,y>)) is the t-th tensor power of N_c = [[1, 1], [1, w^c]].
N_c* N_c = [[2, 1 + w^c], [1 + w^(-c), 2]] has eigenvalues 2 +- |1 + w^c| and |1 + w^c| = 2 |cos(pi c / p)|
<= 2 cos(pi / p) (c != 0 mod p, p odd: the angle pi c / p closest to 0 or pi is at distance pi / p).
So ||N_c||^2 <= 2 + 2 cos(pi/p) = 4 cos^2(pi/(2p)), ||M_c|| <= (2 gamma_p)^t, and
|1_A^T M_c 1_B| <= ||M_c|| sqrt(|A||B|). Sum over the p - 1 non-zero c and divide by p. QED

COROLLARY 2 (density-deviation form) [proved here]. Under the uniform distribution every
rectangle R has | Pr[IP_p = 1 and R] - Pr[R] / p | <= gamma_p^t.
This is NOT the standard discrepancy for p >= 3 [per review]: the function is unbalanced, and
under the uniform distribution the rectangle of all inputs already has discrepancy about
1 - 2/p. The standard notion applies under the BALANCED distribution lambda (mass 1/2 spread
uniformly on the 1-inputs, 1/2 on the 0-inputs): with N_1 = 4^t/p + e_0 ones in total and
#ones(R) = |R|/p + e, |e|, |e_0| <= gamma_p^t 4^t, one gets
disc_lambda(R) = | #ones(R)/(2 N_1) - #zeros(R)/(2 N_0) | = O(p gamma_p^t) [by hand; stated by the review].

COROLLARY 3 (randomized) [proved here]. A public-coin protocol for IP_p on t pairs with error
eps < 1/(2p) on every input uses at least t log2(1/gamma_p) - log2(4p) - 1 bits once
gamma_p^t <= 1/(4p) [side condition as simplified by the review]. So the bound is Omega(t / p^2) at
error below 1/(2p); from error 1/3, amplification costs a factor O(log p), giving
R_(1/3)(IP_p) = Omega(t / (p^2 log p)), still Omega(t) for fixed p. Here
log2(1/gamma_p) = (pi^2 / (8 ln 2)) / p^2 (1 + o(1)).
Proof. Fix the coins so that the deterministic protocol errs on at most an eps fraction of
inputs (uniform distribution); it has at most 2^c rectangles; let out be its answer.
E[(f - 1/p) out] = sum over rectangles answering 1 of (Pr[f = 1 and R] - Pr[R]/p) <= 2^c gamma_p^t.
Also E[(f - 1/p) f] = Pr[f = 1] (1 - 1/p) >= (1/p - gamma_p^t)(1 - 1/p) (Corollary 2 with R = everything)
and |E[(f - 1/p)(out - f)]| <= eps (1 - 1/p) since |f - 1/p| <= 1 - 1/p. So
2^c gamma_p^t >= (1 - 1/p)(1/p - gamma_p^t - eps) >= (1/2)(1/(2p) - gamma_p^t) when eps < 1/(2p), which
gives the bound. QED

Use in the catalogue (sp412 Section 2). The per-measure condition "mu(MOD_m of AND on t pairs)
>= t/c for each prime m dividing the orders of the commutators needed" therefore holds, with
proofs, for mu = public-coin randomized complexity and mu = log(1/discrepancy) under the
balanced distribution lambda (NOT the uniform one, see Corollary 2), for every prime m (m = 2: gamma_2 = cos(pi/4), the classical 2^(-t/2)).
Composite m. The gadget of sp412 with a commutator c of order m gives "sum a_i b_i = 0 mod m",
so the statement wanted is for IP_m itself. The proof of Lemma 1 never used primality: for
any m >= 2 and c != 0 mod m, |1 + w^c| = 2 |cos(pi c / m)| <= 2 cos(pi / m) (for even m the term
c = m/2 gives 0).
So Lemma 1 and both corollaries hold for every modulus m >= 2 with gamma_m = cos(pi/(2m)).
[by hand; this extension is the part a reviewer should check first]

## Gap 2: a per-partition upper bound for the word problem in the number-on-forehead model
Setting: k >= 2 parties; the n positions are partitioned into P_1, ..., P_k, party j sees all
letters except those at positions in P_j. a_j = the number of maximal blocks (intervals) of P_j.
PROPOSITION 4 [proved here; a trivial protocol]. For every finite group G and every partition,
   D_k(W_G, P) <= (min over j of a_j) ceil(log2 |G|) + 1.
Protocol: let j minimize a_j and pick any other party j'. Party j' sees all of P_j and
announces the product of each of its a_j blocks. Party j sees every other letter, so it now
knows the whole product and announces the answer. QED
For k = 2 this is sp412's bound without the factor 1/2 (there the block counts of the two
sides differ by at most 1 and the smaller side is at most ceil(a/2)).
Remarks. (1) The bound uses nothing about G, so it is the same for S5 and for solvable groups:
consistent with Section 3 of the catalogue (S3 already has linear k-party complexity for fixed
k on the worst partition). (2) It is far from tight for nilpotent groups (O(1) for k above the
class). (3) A sharper per-partition bound would use the pattern of ALL parts (for instance the
number of positions seen by fewer than two parties' complements); not attempted.

## What this closes
Both items the sp412 review named: (1) a proved source for the randomized and discrepancy
bounds; (2) the per-partition number-on-forehead bound written out. The catalogue's
conclusions do not change.
