# SP381 stage 2: the threshold embedding, done exactly. It reaches depth C - 2 and stops

2026-12-20 12:29:51 UTC, Fable (AI model); reviewed twice by another AI model (Opus); all points applied (2026-12-20 12:37:40 UTC). First applied (2026-12-20 12:33:31 UTC). Derivations are [by hand] unless cited. T n = CHOPRS
text; P n = papers/hrst.txt (Hastad-Rossman-Servedio-Tan, arXiv 1504.03398, fetched
today, used only for its quotation of the classical parity bound).
Result: for k = (log n)^C the embedding gives a superpolynomial AC0 lower bound for
(n-k)-Clique at depths d <= C - 2 and nothing from depth C on. Proposition 31 needs
m^(1+eps) at EVERY depth with one eps. The expected failure occurred where expected.

## A. The embedding, with the direction checked
Vertices u_1, v_1, ..., u_h, v_h, h = n/2 (n even). For x in {0,1}^h let G_x be the graph in
which EVERY pair of vertices is adjacent except that u_i, v_i are adjacent iff x_i = 0.
So G_x is obtained from the (n-k)-Clique input by fixing all non-matching adjacency
bits to "edge" and setting the bit of the pair {u_i, v_i} to the NEGATED literal NOT x_i:
a projection. ("At most k ones" counts negated input literals of the clique instance:
at most k matching pairs are non-edges.) Requires k < n/2.
Claim: the largest clique of G_x has n - |x| vertices. Proof: the complement of G_x is the
matching {u_i v_i : x_i = 1}; a clique of G_x is an independent set of that matching, so
it omits at least one endpoint of each of the |x| matching edges, and taking all other
vertices and one endpoint per edge gives n - |x|.
Hence G_x has a clique on n - k vertices iff |x| <= k:
    (n-k)-Clique(G_x) = NOT Th_(k+1)(x),   Th_j(x) = [|x| >= j] on h = n/2 bits.
(Check through vertex cover: the complement has a vertex cover of size <= k iff the
matching has at most k edges. Same thing.)
So a depth-d circuit of size S for (n-k)-Clique gives a depth-d circuit of size S for
Th_(k+1) on n/2 bits (negations at the inputs and the output cost nothing in AC0 after
pushing them down).

## B. From the threshold to parity, and the cited bound
Fix all but 2t of the h bits to 0, t = k + 1 (possible as 2k + 2 <= n/2 for large n):
Th_t on 2t bits, "at least half". For 0 <= j <= t fix t - j of these bits to 1 and j to 0:
the remaining t bits y satisfy [ |y| + t - j >= t ] = Th_j(y). So every Th_j on t bits is
a restriction of the same circuit. Parity of t bits is the OR over odd j of
Th_j(y) AND NOT Th_(j+1)(y). This is a circuit of depth at most d + 2 and size at most
2 t S + t + 1 from a depth-d circuit of size S.
Cited bound [P 353-355]: "Hastad proved the optimal lower bound of exp(Omega(n^(1/(d-1))))
via his influential Switching Lemma" for parity at depth d. At depth d + 2 on t bits:
    2 t S + t + 1 >= exp(c t^(1/(d+1)))   for a constant c > 0 (depending on d).
So    S >= exp(c (k+1)^(1/(d+1))) / (3 (k+1)).
[mem, not fetched] A direct bound for majority/thresholds with exponent 1/(d-1) is
classical (Hastad; Hastad-Wegener-Wurm-Yi); with it the range below shifts by two.

## C. The explicit d0(C)
With k = (log n)^C:  S >= exp(c (log n)^(C/(d+1))) / (3 (log n)^C).
Needed at depth d for Proposition 31: S > m^(1+eps) = Theta(n^(2+2 eps)), i.e. more than
m by a polynomial factor, not merely superlinear and not merely for small depths.
 - If C/(d+1) > 1, i.e. d <= C - 2: the bound is n^(omega(1)), superpolynomial; the
   inequality of Proposition 31 holds at these depths with room.
 - If d = C - 1: the bound is n^c / polylog with the unknown constant c of the switching
   lemma bound; it exceeds n^(2+2 eps) only if c > 2 + 2 eps, which I cannot assert. Void.
 - If d >= C: the bound is exp((log n)^(<1)) = n^o(1). Void.
So d0(C) = C - 2 by this chain, which is the proven one here (fetched bound plus my
reduction). With the direct threshold bound 2^Omega(k^(1/(d-1))) [mem, and per review]
d0(C) = C: superpolynomial for d <= C, only n^Omega(1) at C + 1, below n^2.02. And no
parity- or threshold-type embedding passes depth C + 2 (a heuristic cap, not a theorem
about every embedding), because k-Vertex-Cover has a depth-2 DNF
of size n^O(k) = 2^O(k log n), so the usable input length is O(k log n) [per review].
Range: d0 in {C - 2 (proven chain), C ([mem] direct)}, cap C + 2.
This is not a weakness of the chain only [mem]: thresholds up to polylog(n) have
polynomial-size constant-depth circuits at depth O(C) (Newman-Ragde-Wigderson 1990 as
cited by Bannach-Tantau, B 386-388), so NO argument that goes through the threshold restriction can pass depth O(C).

## D. What a proof at every depth would need [by hand]
After the near-linear kernelization the remaining function is the oracle language of
Proposition 50 on strings of length l = O((log n)^4C) (T 1898-1904): vertex cover on the
kernel, an NP problem. (Its l bits are an encoding length, not usable input length for
embeddings; see C.) To be outside AC0_d[m^(1+eps)] at every d, that NP problem must need
depth-d size n^(Omega(1)) >= 2^(l^delta) for some delta > 0 independent of the depth
(Section E makes this exact). The best known bounds for
explicit functions at depth d are exp(O(l^(1/(d-1)))) in form, and improving on that is "a
well-known and major open problem" (P 274-276: "achieving a exp(omega(n^(1/(d-1)))) lower
bound against depth-d circuits for an explicit function ... is a well-known and major
open problem"). A depth-independent exponent would in particular beat that barrier at large depth. So the hypothesis of Proposition 31 at large depth is at least as hard as
this open problem for the kernel function. [by hand; the kernel function is vertex cover
on O(k^2) vertices, an NP problem, which is why the conclusion is about NP.]

## Not done
The second variant in the plan (an arbitrary function of t bits through an NP-hardness
gadget on the kernel) was not carried out: by Section D it cannot reach large depth
either, and it needs a gadget check that would add nothing to the conclusion.

## Limits
One AI reader; reviewed by another AI model. The parity bound is cited through a 2015
paper's introduction, not from Hastad's text; its constant c is not explicit. Polylog
thresholds in AC0: Newman-Ragde-Wigderson 1990 as cited by Bannach-Tantau; the direct
threshold lower bound is [mem]. The reviewer's literature search found no polynomial-size
AC0 algorithm for polylog vertex cover at any depth, so the framing stands.

## E. Stage 2(a): the large-depth hypothesis implies a depth-independent bound for the
## kernel problem, which implies NP not in NC1 (both one-way; not new)
Notation. O = the oracle language of Proposition 50 (pairs (H, k_H), "H has a vertex
cover of size at most k_H"); O is in NP. For a language L and delta > 0 let
  H(L, delta): for every depth d there are infinitely many lengths l such that L on
  inputs of length l has no depth-d unbounded-fan-in AND/OR/NOT circuit of size 2^(l^delta).
NC1 here means: fan-in-2 circuits of depth c log l at every length l, for some constant c
(for polynomial-size formulas this is the same class by balancing [mem, Spira/Brent]).

Lemma E1 (depth reduction, standard: [AHM+08, Lemma 8.1] as cited by CHOPRS at T 742-753;
proof written out here). If L is in NC1 with constant c, then for every integer q >= 1
and all large l, L at length l has a circuit of depth 2q and size 2^(O(l^(c/q))), the
constant in O() depending on c and q only.
Proof. Take the fan-in-2 circuit of depth D = ceil(c log2 l), unfold it into a tree (at
most 2^(D+1) nodes), and cut the tree into q slabs of depth at most ceil(D/q). Every gate
g on the top boundary of a slab is a function of the at most 2^ceil(D/q) gates (or
inputs) on the bottom boundary below it; compute both g and NOT g from those gates and
their negations by DNFs with at most 2^(2^ceil(D/q)) terms each. There are at most 2^(D+1)
boundary gates. This gives depth 2q and size at most 2 * 2^(D+1) * (2^(2^ceil(D/q)) + 1).
Since 2^ceil(D/q) <= 4 l^(c/q) and 2^(D+1) <= 4 l^c <= 2^(l^(c/q)) for large l, the size is
2^(O(l^(c/q))). QED.

Proposition E2. If H(L, delta) holds for some L in NP and some delta > 0, then NP is not
in NC1. (One-way.)
Proof. Suppose L is in NC1 with constant c. Choose q > c/delta, so c/q < delta. By Lemma
E1, for all large l, L at length l has depth-2q circuits of size 2^(O(l^(c/q))) <
2^(l^delta). This contradicts H(L, delta) at depth d = 2q, which asserts infinitely many
lengths without such circuits. So L is not in NC1, and L is in NP. QED.

Proposition E3 (the hypothesis of Proposition 31 implies H for the kernel problem).
Assume, for k = (log n)^C, that there is eps > 0 such that for every depth d,
(n-k)-Clique is not in AC0_d[m^(1+eps)] (in the sense: for infinitely many n). Then
H(O, delta') holds for every delta' < 1/(4C).
Proof [by hand, from E1_O as printed, T 1889-1893, 1898-1904]. Fix delta' < 1/(4C) and a
depth d'. By E1_O choose a depth d0 with eps_(d0) < eps/2, so that for all large n the
problem has a depth-d0 oracle circuit of size m^(1+eps/2) with one oracle gate on
l(n) = O((log n)^4C) bits. Suppose H(O, delta') failed at depth d': for all large l, O at
length l has depth-d' circuits of size 2^(l^delta'). Substitute (with a dual copy of the
substituted circuit where negated oracle-input wires are needed, a factor 2): for all
large n, (n-k)-Clique has a plain circuit of depth d0 + d' and size m^(1+eps/2) +
2 * 2^(l(n)^delta').
Since l(n)^delta' = O((log n)^(4C delta')) with 4C delta' < 1, the second term is n^o(1). So
the size is below m^(1+eps) for all large n, contradicting the assumption at depth
d0 + d'. QED. (Used: the oracle circuit is correct when the oracle gate is replaced by
any circuit for O at the right length. No padding is needed because the NEGATION of H
is a statement about all large l, so it supplies circuits at every kernel length l(n).
"Not in AC0_d[s]" is plain non-membership; CHOPRS write "infinitely many input lengths"
explicitly where they mean that, T 1323, 1331 [per review].)

Reading. E3 then E2 are a re-derivation of Proposition 31 by the paper's own template:
CHOPRS's proof of their Theorem 14 (T 742-753) substitutes depth-d0 AC0 circuits of size
2^(N^O(1/d0)) for the oracle, citing [AHM+08, Lemma 8.1]; here the same is applied to
E1_O, which is the construction of Oliveira-Santhanam. NOT new. What it shows:
    hypothesis of Proposition 31  ==>  H(O, delta')  ==>  NP not in NC1,
both arrows one-way. H(O, delta') is, as far as is known, STRONGER than NP not in NC1, and
no converse is shown. So at large depth frontier E asks for a depth-independent
2^(l^delta) lower bound for an NP problem on polylog-many bits, which implies the
conclusion directly; it offers no extra leverage, but I do not claim it is equivalent to
the conclusion. [The observation is the reviewer's; the write-up is mine.]
Sanity check on H(O, delta) [corrected per review]: for general inputs (H, k_H) of
length l the language O has depth-2 circuits of size 2^(O(sqrt(l))), so H(O, delta) can
hold only for delta <= 1/2 + o(1); restricted to kernel-format inputs (O(k^2) vertices,
parameter at most k, l about k^4) the DNF over k-subsets gives 2^(O(l^(1/4) log l)).
Either way this is consistent with the range delta' < 1/(4C), C >= 1.
