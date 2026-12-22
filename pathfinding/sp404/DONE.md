# SP404 done (scouting)
2026-12-22 00:29:06 UTC, Fable (AI model); by hand on what was read; reviewed (Opus): kill holds for the
communication / discrepancy family; corrections applied 2026-12-22 00:33:48 UTC. No new result.
KILL by the second clause: the tool families asked about do not distinguish solvable from
non-solvable.
- Discrepancy and communication (including Gowers-Viola) separate abelian from non-abelian:
  inner product is a projection of the word problem of the dihedral group of order 8, by
  the commutator gadget a b a b = (0, 0, xy) [reviewer's gadget, checked by me], so the known exponential depth-2 bounds with one small-weight layer (cited via
  Kane-Williams' history) hold for a nilpotent group whose word problem is in ACC0.
- Sign rank and discrepancy: inner product is near-maximal (Forster, [mem]) and projects to
  that nilpotent word problem.
- Kane-Williams' restrictions get their hardness from Andreev-type counting.
Answers: (a) yes at depth 2 (a threshold of few thresholds; parity needs about sqrt n gates
there); (b) a precise known theorem exists (W_G for G containing the dihedral group of order 8,
against MAJ of MAJ, MAJ of LTF, LTF of MAJ) but it is about non-abelian, not non-solvable; (c) communication
arguments localize by a fan-in count [by hand].
Observation kept: a non-solvable group contains a non-trivial perfect subgroup (its solvable
residual), and Gowers-Viola's theorem (proved for SL(2,q)) says no two values of the product
can be told apart cheaply there; a solvable group always leaks an abelian quotient. Not a
lower-bound tool as it stands. The bearing is on Chen-Tell's Theorem 2 / Corollary 3, not on
their Open Problem 49.

Addendum (2026-12-22): the depth-2 threshold record has moved. Chen-Tal-Wang (ECCC TR26-039) show that a function in E^NP needs THR∘THR circuits of size n^(2.5−ε) [abstract read; checked by the main agent]. For E^NP this raises the THR∘THR gate record from n^(2−ε) (Tamaki; Alman-Chan-Williams) to n^(2.5−ε); for P the record stays Kane-Williams's n^(1.5−ε). It does not touch this folder's conclusion: the result is for E^NP, is obtained by the algorithmic method, and says nothing about solvable versus non-solvable.
