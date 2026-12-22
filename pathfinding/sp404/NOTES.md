# SP404 (scouting): is there a tool that tells non-solvable from solvable inside a
# threshold class?

2026-12-22 00:29:06 UTC, Fable (AI model); a scouting read with by-hand arguments. Reviewed by
another AI model (Opus): the kill holds for the communication / discrepancy family; its
corrections applied 2026-12-22 00:33:48 UTC (first version: NOTES-v1.md). No new result.
Framing [per review]: a solvable / non-solvable separator bears on Chen-Tell's Theorem 2
and Corollary 3 (wire bounds for W_S5), not on their Open Problem 49, which asks for a
bias-estimation pair for arbitrary circuits with no target function (sp403).
Sources (papers/, SOURCE.md): KW = 1511.07860.txt (Kane-Williams), lines cited; GV =
1804.09787.txt (Gowers-Viola, "Interleaved group products"), lines cited; abstracts only:
Sherstov (pattern matrix, arXiv 0906.4291), Bun-Thaler (arXiv 1703.05784), Sherstov-Wu
(arXiv 1901.00988). NOT read: Razborov-Sherstov; the proofs of anything; Hajnal et al.,
Nisan, Forster et al. (known here through KW 355-365). CT and IPS as in sp400.

## Answer in short
KILL, by the plan's second clause: the three tool families certify a hardness that is
already present far below non-solvable groups, so they cannot tell solvable from
non-solvable.
- Discrepancy / communication (Gowers-Viola included): they separate ABELIAN from
  NON-ABELIAN. Inner product is a projection of the word problem of the dihedral group
  of order 8 (nilpotent; its word problem is a quadratic form mod 2).
- Sign rank and discrepancy: inner product is near-maximal for both (Forster, [mem] via
  KW's history), and by the same projection so is that nilpotent word problem.
- Kane-Williams restrictions: the hardness comes from Andreev-type counting, not from
  the group; for parity the same paper shows the method cannot go further.
What survives as an observation, not a tool: the property special to quasirandom or
perfect groups is that NO non-constant function of the product is cheap (Section 4).

## 1. (a) A class K containing parity that sparse depth-2 threshold circuits restrict into
[cited] KW Lemma 1.1 (KW 163-170): under a random restriction that fixes all but one
variable in each part of a partition P, a linear threshold function is not forced to a
constant with probability O(|P| / sqrt n). So a depth-2 circuit, restricted to k live
variables, keeps on average a O(k / sqrt n) fraction of its bottom gates: K = a threshold
of FEW thresholds on the live variables (plus direct wires).
[cited] KW 130-135 (Theorem 1.4): parity is approximated on 99% of inputs by MAJ of MAJ
with Theta(sqrt n) gates and Theta(n^(3/2)) wires, tight even for LTF of LTF; KW 379-382:
parity has MAJ of MAJ circuits with O(n) gates, "so it is impossible to extend the lower
bounds ... for PARITY in the way we seek".
So at depth 2: yes, K = LTF of s LTFs contains parity on m variables once s is about
sqrt m (approximately) or m (exactly). [by hand] Note depth 2 is not typical for the
Chen-Tell range: n^(1 + c^(-2)) wires with c > 1.414 is below n^(3/2), where parity is
impossible at depth 2; the base 1.618 is an asymptotic statement in the depth.

## 2. (b) Is W_G hard for K while parity is easy?
Known theorems at depth 2 [cited, KW 355-365, the history paragraph]:
- inner product mod 2 needs 2^Omega(n) size for LTF of LTF with small weights (Hajnal
  et al.), for MAJ of LTF (Nisan), and for LTF of MAJ (Forster et al.);
- for general LTF of LTF only Omega(n / log n) gates were known for inner product, and
  KW's own n^(3/2) gates / n^(5/2) wires are for Andreev's function;
- "IP2 has MAJ of MAJ of MAJ circuits with O(n) gates" (KW 359).
[by hand] These transfer to word problems, and show where the line really is:
 (i) Let D be the group of upper unitriangular 3 x 3 matrices over Z_2 (order 8, dihedral,
     nilpotent of class 2), elements (x, y, z) with
     (x, y, z)(x', y', z') = (x + x', y + y', z + z' + x y'). With a = (x, 0, 0), b = (0, y, 0):
     a b = (x, y, xy); a b a = (0, y, xy); a b a b = (0, 0, xy). So the word
     a_1 b_1 a_1 b_1 ... a_t b_t a_t b_t of length 4t has product (0, 0, <x, y>): inner
     product on t bits is a PROJECTION of the word problem of D (each letter depends on
     one input bit). [the gadget is the reviewer's; the three products checked by me]
     (My first version used the plain interleaved product with a prefix-sum change of
     variables; that is a linear map, not a projection, and leaks the parities of x and
     y: fine for communication, not for circuits.) The same commutator gadget gives
     inner product mod |c| whenever G has an abelian normal subgroup containing a
     non-central element [per review].
 (ii) Hence W_D, and W_G for every G containing D (S_4, S_5, ...), needs exponential size
     for MAJ of MAJ, MAJ of LTF and LTF of MAJ, while parity (the word problem of Z_2) has
     O(n) gates there. That is a precise known theorem of the kind asked for in (b),
     at depth 2 with one small-weight layer.
 (iii) But the projected inner-product instances have MAJ of MAJ of MAJ circuits with
     O(n) gates (KW 359) and depth-d circuits with n^(1 + O(phi^(-(d-1)))) wires (Section 5);
     general W_D is in ACC0 (a quadratic form mod 2), and its wire bound falls under the
     Section 5 heuristic. So the same theorem holds for a nilpotent group: the tool
     separates abelian from non-abelian, not solvable from non-solvable.
[cited] GV 264-268 says the same from its side: "If the group is abelian the problem can
be solved with communication O(1) ... Over certain other groups a communication lower
bound of t / 2^O(k) follows via [Bar89] from the lower bound ... for generalized inner
product". GV's own theorems (1.11, GV 284-288) add the dependence on the size of the
group (Omega(t log |G|) for SL(2, q), even at t = 2 for two parties), and weaker versions
for all non-abelian simple groups (GV 209-216, by Shalev).

## 3. The pattern-matrix line [abstracts only]
Sherstov: the pattern matrix of f has communication complexity Omega(approximate degree
of f), with characterizations of discrepancy and approximate rank. Bun-Thaler: AC0
functions of approximate degree Omega(n^(1 - delta)). Sherstov-Wu: an AC0 circuit with
threshold degree Omega(n^(1 - eps)) and sign-rank exp(Omega(n^(1 - eps))), and "near-optimal
bounds on the discrepancy, threshold weight, and threshold density of AC0".
[by hand, corrected per review] That these measures are near-maximal on AC0 does not by
itself show they fail on solvable word problems. The argument that does: inner product
has near-maximal sign rank and discrepancy (Forster et al. [mem, via KW 355-365]) and is
a projection of W_D by Section 2(i). So a nilpotent word problem is already maximally
hard for these measures.

## 4. What is special to non-solvable groups in Gowers-Viola [by hand, from GV 284-288]
GV Theorem 1.11 bounds |p_g - p_h| for EVERY pair g, h: a protocol cannot tell any two
values of the product apart. It is proved for SL(2, q), and in weaker forms for
non-abelian simple groups (Shalev, GV 209-216); what follows for other groups is an
extrapolation, not a theorem [per review].
The right group-theoretic line [per review]: G is non-solvable iff its solvable residual
G^(infinity) is a non-trivial PERFECT group; in a solvable group every non-trivial subgroup
has a non-trivial abelian quotient. S_5 itself is not perfect: the sign of the product
is a cheap parity. So the property is
   "inside G there is a perfect subgroup on which no non-constant function of the
    product is cheap"
against "every piece of the product leaks an abelian quotient cheaply" (solvable). The
single Boolean function "product = identity" is hard for both. I do not see how to turn
this into a lower bound for one Boolean function against a class containing parity.

## 5. What a base case for the Chen-Tell frontier would have to avoid [by hand, heuristic]
sp400: a proof must fail for every function with small sparse TC0 circuits. Inner
product has depth-d circuits with about n + (n/2)^(1 + O(phi^(-(d-1)))) wires (ANDs, then
parity), so it is as cheap as parity up to one level. For a solvable group of derived
length l, computing level by level suggests n^(1 + O(phi^(-d/l))) wires, an effective base
phi^(1/l) tending to 1 (HEURISTIC, no construction checked). If so, an instance of
Chen-Tell's Theorem 2 with base c_0 needs a tool that fails for all solvable groups of
derived length up to about log phi / log c_0 (about 3 for c_0 = 1.18), and Corollary 3
needs one that fails for all of them: exactly "solvable versus non-solvable", which
none of the tools above measures.
Related, found by the reviewer and not read for this point: Koucky-Pudlak-Therien
(STOC 2005) and Koucky (Theory Comput. Syst. 2009) characterize regular languages with
linear-wire ACC0 circuits; no TC0 wire bound for solvable word problems was found.

## 6. (c) Do these methods localize? [by hand; not classified in our sources]
[per review] Nisan-style discrepancy arguments tolerate any number of oracle gates, each
of fan-in up to about n (a gate is charged through its communication cost, not
counted); either way they localize in the sense of sp391's table (as noted for the
Koucky-Pudlak-Therien method in sp394). Kane-Williams restrictions are of the
restriction family (sp391 rows 1-6 localize); KW's own bound was not checked against
oracles. Sign rank and threshold degree: not checked.
