# SP385 literature: Korten's Problem 2 for AC0

2026-12-21 09:17:37 UTC, Fable (AI model); not reviewed. Statements and overview passages only; no proof checked.
Short names: S = Korten's survey (../side-project384_workdir/papers/user-supplied/
825-3315-1-PB.txt); RSW = rsw22-focs.txt there; LZ = papers/tr25-049.txt here. "NAME line".

## 1. The question, in Korten's words [cited]
S 1469-1470, Problem 2: "Can we reduce C-Avoid to constructing C-hard truth tables for any
class C smaller than P/poly?" S 1471-1474: the reduction "fails for depth-restricted circuit
classes ... precisely because of the depth cost inherent in the repeated composition of the
avoid instance". S 1477-1485: the reduction gives hardness amplification for E^NP (2^Omega(n)
to 2^n/n; likewise EXP^NP from 2^(n^Omega(1))); "If such an amplification result could be
shown for the case C = AC0 using a superior stretching reduction, and we could boost the
known 2^(n^Omega(1)) AC0 lower bounds for parity to 2^Omega(n) lower bounds for a function in
EXP^NP, this would imply the breakthrough EXP^NP not in NC1 (this observation was made in
[Ren-Santhanam-Wang])." S 1486-1494: a negative answer cannot be shown unconditionally
without P != NP; a black-box negative result "would be interesting"; the analogous question
for PRG stretching "remains almost completely unsolved".

## 2a. CORRECTION after review (2026-12-21 09:25:06 UTC): cite the later version
Section 2 below quotes version 1 of ECCC TR25-049 (Li, Zhong, April 2025). The published
form is Huang, Li, Zhong, ITCS 2026 (LIPIcs 362, article 79) [per review]; the latest
preprint is revision 5 (papers/review-fetched/r5.txt, three authors, read by me at the
lines cited here). Differences that matter:
- v1 Theorems 1.5/1.7 are Theorems 1.6/1.7 in revision 5, restricted to "any constant depth
  unbounded fan-in circuit class C such that AC0 is inside C (e.g., AC0, ACC0, TC0)"
  (r5 289-298); NC1 is no longer in the list. Formal version: Theorem 3.4 (r5 1122-1125).
- v1 Theorems 1.1-1.2 on NC^i are WITHDRAWN: revision 5 says "exponential-size NC1 circuits
  actually do not make sense" (r5 318). The NC^i bullet below is therefore void.
- v1 Open Problems 3/4 are Open Problems 2/3 (r5 1812-1838); wording as quoted below, with
  "Jerabek-Korten's reduction" and "one seems to need the depth of the tree to be
  super-constant".
- v1 Theorem 3.2 is Theorem 3.1 (r5 988-993): range complexity "at most O(s_C k)" with s_C
  the SIZE OF C, not the per-output-bit complexity; the explicit depth (2 + d)k + 2 is
  only in v1 (lines 1148, 1160).
- The survey's reference [9] for its Theorem 9 is Chen-Huang-Li-Ren (STOC 2023) [per review].
- RSW's formal statement is Corollary 5.4 of the full version (quoted in LEMMA.md).

## 2. It HAS been partly answered: Li and Zhong, ECCC TR25-049 version 1 (April 2025) [cited]
They name the problem themselves: "Open Problem 1.1 (Open problem 2 in [Kor25]). Can we
reduce C-Avoid to circuit lower bounds for C for any circuit class C inside P/poly?"
(LZ 327-328) and say: "Theorem 1.5 and Theorem 1.7 address Open Problem 1.1 in the stretch
regime n -> n^(1+eps), for any constant eps > 0, and any circuit classes containing AC0"
(LZ 334-335).
- Theorem 1.5 (LZ 303-305): "For any circuit class C such that AC0 is inside C (e.g., AC0,
  ACC0, TC0, NC1), E^NP requires 2^Omega(n) size C circuits if and only if there is an FP^NP
  algorithm for C-Avoid[n, n^(1+eps)] for any constant eps > 0."
- Theorem 1.7 (LZ 313-314): the same with EXP^NP and quasi-polynomial-time (FQP^NP)
  algorithms.
- [WITHDRAWN in later versions, see 2a] Theorems 1.1-1.2 (LZ 274-275, 283-284): if E^NP requires Omega(2^n/n)-size NC^(i+1)
  circuits then NC^i-Avoid[n, 2n] is in FP^NP; conversely NC^i-Avoid[n, n + n^delta] in
  FP^NP gives E^NP not in i.o.-NC^(i+1)-SIZE[o(2^n/n)]. Note the loss of one level i.
- Method (LZ 943-975): a generalized GGM tree, q-ary of height k, for C : n -> nq bits;
  Theorem 3.2: stretch l = m^k / n^(k-1), and "the circuit complexity of C*(x) is at most
  O(s_C k)"; multiplexers as DNFs. With polynomial stretch per level, constant height
  suffices, so constant depth is kept.
- What they leave open, in their words:
  Open Problem 3 (LZ 1606-1617): "we only prove equivalence results for polynomial stretch.
  Can we extend such equivalence to quasipolynomial stretch?" with Conjecture 1 (E^NP
  requires 2^(n^delta) size ACC0 circuits iff FP^NP algorithm for AC0-Avoid[n, qpoly(n)]
  with qpoly-size ACC0 output bits); and "the technique in this paper seems to fall short
  of achieving this, as to condense a hard function of large quasi-polynomial stretch using
  Korten's reduction, one would need the depth of the tree to be super-constant."
  Open Problem 4 (LZ 1623-1627): Korten's second equivalence "is a hardness amplification
  result. Is there such a similar amplification result for restricted circuit classes?
  Given Theorem 1.5 and that AC0-Avoid algorithm for smaller stretch implies stronger lower
  bounds according to Theorem 2.7, the answer could be negative."
So: Problem 2 for AC0 is SOLVED in the polynomial-stretch regime (hardness 2^Omega(n) versus
Avoid at stretch n^(1+eps)), and OPEN exactly where Korten's remark needs it: from hardness
2^(n^delta) with delta < 1 (quasi-polynomial stretch), i.e. the amplification step.
Status: see 2a (published as Huang-Li-Zhong, ITCS 2026).

## 3. Earlier statements this builds on [cited]
- S 509-512, Theorem 5 (from RSW): for C with the universal property (AC0, ACC0, TC0, NC1),
  producing f requiring C-circuits of size s(n) reduces to a C-Avoid instance with stretch
  poly(s(n)) -> 2^n. So an FP^NP algorithm for C-Avoid gives E^NP hard for C: the direction
  from algorithms to lower bounds was known.
- RSW 603-605, Theorem II.10 (informal): "Suppose that for a small enough quasi-polynomial
  l, AC0-Avoid with stretch l is solvable in FP^NP. Then E^NP is not in NC1"; proved "by the
  subexponential-size simulation of NC1 circuits by AC0 circuits" (RSW 610-612).
  Theorem II.11: NC0_4-Avoid with stretch n + n^o(1) in FP^NP gives E^NP without
  subexponential-size formulas. RSW 614-618: "if Korten's result can be generalised to
  formula complexity ... then formula lower bounds imply parity branching program lower
  bounds! ... Is there any fundamental reason that Korten's techniques do not work for
  formula complexity?"
- S 736-738, Lemma 6 (stretching): if Delta_d(n1 | n) >= n2 then Avoid with stretch n -> n1
  reduces to stretch n -> n2 "in poly(n2) time and depth complexity d with an NP-oracle";
  Delta_d(n' | n) is "a kind of integral approximation to (n'/n)^d n". Table (S 761-768):
  n+1 -> 2n costs depth n; 2n -> n^2 costs log n; 1.01n -> 100n and n^1.01 -> n^100 cost O(1).
  Problem 1 (S 1466-1468): "Is there an FP^NP reduction from stretch n -> alpha n to m ->
  beta m with depth complexity significantly better than log_alpha beta?"
- S 797-799, Theorem 6 (RSW): NC1-Avoid reduces to NC0_4-Avoid, so all of NC0_4, AC0, ACC0,
  TC0, NC1 Avoid are polynomial-time equivalent; S 800-809: but the reduction "completely
  destroys the stretch", which "cannot be boosted ... without incurring an n^Omega(1) blowup
  in depth if we rely on Lemma 6".
- S 1084: ACC0-Avoid with quasi-polynomial stretch is in FP^NP unconditionally (their [9]).
- Other arXiv work on low-depth Avoid (abstracts): Gajulapalli-Golovnev-Nagargoje-Saraogi
  2303.05044 (NC0_3 hardness, NC0_k algorithms at large stretch); Kuntewar-Sarma 2503.17114
  (NC0_3 via Turan-type bounds); Li-Yang 2612.15900 (collision avoidance, reductions).
  None addresses Problem 2. Searches: arXiv API for "range avoidance" with AC0 / NC0 /
  constant depth / low depth, and for the title; ECCC itself was not searchable (down).

## 4. Not found / not read
No paper found that proves or refutes amplification for AC0, or a black-box lower bound on
the depth of stretching reductions. Not read: LZ's proofs; Guruswami-Lyu-Wang; the PRG
stretching reference [36] of the survey. An ECCC search could not be run.
