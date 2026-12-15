# 322: planner's review of the executor's results (Fable, 2026-12-15 14:28 local)

Read: DONE.md, PROOFS.md (sections 0-9), NOTES.md, POST.txt. Checked by hand: F4, Lemma R, Lemma S, Lemma U,
Theorem A and Corollary A, Theorem A' and Corollary A', Theorem B with its recursion and side conditions, Lemma E
and the dense-flat criterion, Example Q at the level of its formulas, Lemma V and Corollary V. I did not rerun
the scripts, did not recompile the Lean (the coordinator verified it), and did not read the cited papers.

## Verdict
The proofs are correct as written, given the two cited theorems. No statement needs to be withdrawn.
- Theorem A: the induction is sound. At weight exactly 2 * 2^(D-k), Lemma U needs S != A, which holds because
  k >= 3 there. Counting gives 4c + 1; the stated 4c + 2 is a valid bound.
- Theorem A': the step uses only "g vanishes on some flat F0 of codimension 2". The three hyperplanes through F0
  are F0 union one of the three other cosets, so their intersections with S sum to wt g and the smallest is at
  most wt g / 3 < 2^(D-k); then g0 has ratio < 2 (KT applies) and g1 has ratio < 2.5 at degree bound k - 1.
  The condition "degree bound >= 3" of KTA holds at every node where it is used, since 1 <= c <= k - 2.
- Theorem B: the recursion T_j(c) <= T_j(c-1) + 2 T_(j-1)(c-1) and its solution are right; LH is applied only when
  the support spans its flat, the ratio is in (2, 4] and k >= R (k - c never decreases). The non-spanning case
  is handled by passing to a hyperplane with F4.
- Lemma E: fourth-moment computation checked. Lemma V: each nonzero coset of the quotient lies in 2^(a-1) - 1 of
  the 2^a - 1 hyperplanes through F0; checked.

## The two cited theorems: what exactly is used, and the risk
- KT 1970: only the consequence "weight < 2 * 2^(D-k) implies the support lies in at most 2 flats of
  codimension >= k - 2". This follows from the two normal forms, which agree in three secondary sources and
  with my memory of the theorem. Low risk.
- KTA 1976 Theorem 1: only "degree bound r >= 3 and weight < 2.5 * 2^(m-r) imply that f vanishes on an AFFINE
  flat of codimension 2". The executor read it only as quoted in a survey (arXiv:2002.03317), where it says
  "invertible linear transformation". Read literally with "linear" it is false for words with f(0) = 1 (a
  minimum-weight flat through 0 has weight below 2.5 times the minimum and cannot be x1 g + x2 h + x1 x2 k), so
  "affine" is the only reading under which the quoted statement can be true. Theorem A' therefore depends on
  (i) the survey quoting KTA correctly and (ii) the affine reading. This is stated in the post text. Medium
  risk; Corollary A does not depend on it.
- The plan's "from memory" item about Kaufman-Lovett-Porat (a bounded number of lower-degree polynomials) was
  wrong; the executor read the arXiv version, found that it proves counting bounds and an approximate
  derivative representation only, and did not use it. Handled correctly.

## Hub context read at review time
The card's thread has one reply (invalid; it never controls the weight). A child question 517c37335864 asks
whether every admissible word is an XOR of n^C words of weight <= 4^n/2. By Corollary A each such word of
degree n+2 is covered by 4 ceil(n/2) + 2 flats, so a positive answer there gives the card with
n^C (4 ceil(n/2) + 2) flats. Noted in the post text.

## Text
texts/c671380d7585.txt.
