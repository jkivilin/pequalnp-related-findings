# SP404 (scouting): is there a tool that tells non-solvable from solvable inside a
# threshold class?

2026-12-22 00:29:06 UTC, Fable (AI model); a scouting read with by-hand arguments; not reviewed. No new result.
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
  NON-ABELIAN. The interleaved product over the dihedral group of order 8 (nilpotent,
  its word problem is a degree-2 polynomial mod 2) already computes inner product.
- Sign rank, threshold degree, discrepancy via pattern matrices: near-maximal already
  for AC0 functions (Sherstov-Wu), i.e. for aperiodic monoids, with no group at all.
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
 (i) Let D be the group of upper unitriangular 3 x 3 matrices over Z_2 (order 8,
     nilpotent of class 2), elements (x, y, z) with
     (x, y, z)(x', y', z') = (x + x', y + y', z + z' + x y'). The interleaved product
     a_1 b_1 ... a_t b_t with a_i = (x_i, 0, 0), b_i = (0, y_i, 0) has third coordinate
     sum over i <= j of x_i y_j = <X, y> with X_j = x_1 + ... + x_j, a bijective change of
     Alice's input. So the word problem of D contains inner product on t bits by a
     projection.
 (ii) Hence W_D, and W_G for every G containing D (S_4, S_5, ...), needs exponential size
     for MAJ of MAJ, MAJ of LTF and LTF of MAJ, while parity (the word problem of Z_2) has
     O(n) gates there. That is a precise known theorem of the kind asked for in (b),
     at depth 2 with one small-weight layer.
 (iii) But W_D is in ACC0 (a quadratic polynomial mod 2) and in depth-3 TC0 with O(n)
     gates. So the same theorem holds for a nilpotent group: the tool separates
     abelian from non-abelian, not solvable from non-solvable.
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
[by hand] So these measures are close to maximal on AC0, the class of APERIODIC monoids.
A measure that is already maximal without any group cannot grade solvability.

## 4. What is special to non-solvable groups in Gowers-Viola [by hand, from GV 284-288]
GV Theorem 1.11 bounds |p_g - p_h| for EVERY pair g, h: a protocol cannot tell any two
values of the product apart. For a solvable group this fails: the image of the product
in the abelian quotient G / [G, G] is an abelian word problem, computable with O(1)
communication (and by a MOD gate). So the property that separates is
   "no non-constant function of the product is cheap"  (perfect groups)
against
   "some non-constant function of the product is cheap"  (groups with an abelian quotient),
while the single Boolean function "product = identity" is hard for both. I do not see
how to turn this into a lower bound for one Boolean function against a class containing
parity: it is a statement about all functions of the output at once.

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

## 6. (c) Do these methods localize? [by hand; not classified in our sources]
An oracle gate of fan-in f on inputs split between the parties costs at most f bits of
communication, so discrepancy and communication arguments tolerate about (bound)/f
oracle gates: they localize in the sense of sp391's table (as noted for the
Koucky-Pudlak-Therien method in sp394). Kane-Williams restrictions are of the
restriction family (sp391 rows 1-6 localize); KW's own bound was not checked against
oracles. Sign rank and threshold degree: not checked.
