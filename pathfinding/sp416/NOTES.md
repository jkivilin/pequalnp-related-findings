# SP416 (queue item 4): the clique-colouring instances sp398 left undecided

2026-12-22 11:27:17 UTC, Fable (AI model); second version after an Opus review (first: NOTES-v1.md, whose degree
headline was wrong: it required |a| + |b| <= D where |a|, |b|, |a xor b| <= D suffices).
Setting and notation as in side-project398_workdir/NOTES.md (q = 2; F a CNF; S_F its clause-wise
parity system; R its row space; shift-type local evaluations through degree D; U; class basis
vectors v[c]). Labels: [proved here], [computed] = tools/chartest.py under fate, out/chartest.out,
[per review].

## Answer in short
For the four instances (5,3,2), (5,4,3), (7,4,3), (7,5,4), class basis vectors are excluded by
the argument below at D >= |Z| = 30, 44, 56, 49 (of 35, 45, 70, 84 variables); below that they
are not decided. Proposition 2 turns a class vector in U into a "local character" of the row
space; a set of clauses whose conditions no character meets excludes class vectors once D is
at least the number |Z| of variables involved. The smallest such sets found by a greedy
search have 88, 69, 147, 171 clauses; no small one was found, and the minimum is not known.
For the instances sp398 settled by its Proposition 1 the same computation returns the
three-clause triangle, which needs only D >= 2.
In general every unsatisfiable F is excluded at D >= the number of variables (take all
clauses); so the content is only in how small Z can be.

## Proposition 2 (general form of sp398 Proposition 1) [proved here; (b) as corrected per review]
Let a shift-type local evaluation of F through degree D be given and v[c] in U.
(a) On U, X-words of length at most D behave as commuting involutions: an X-word is a
    polynomial in the T_e, the value of a T-word on u in U depends only on its letter set, so
    the order of an X-word of length at most D is irrelevant on U.
(b) For a in R (the row space) with |a| <= D the class of c + a is the class of c, so
    X^a v[c] = chi(a) v[c] with chi(a) = +1 or -1. chi(a xor b) = chi(a) chi(b) whenever |a|, |b| and
    |a xor b| are all at most D: write a = a' + m, b = m + b' with m the common part; the words
    W_a' W_m and W_m^rev W_b' are orderings of a and b, and their product is W_a' W_b' as operators
    because X_e^2 = I cancels the middle (the argument of sp398 Proposition 1(ii)). Each of the
    three words has length at most D; no bound on |a| + |b| is needed.
    Hence if Z is a set of variables with |Z| <= D, chi is a character of R_Z = the vectors of R
    supported inside Z.
(c) For a clause C of width at most D with variable set S and falsifying assignment alpha,
    let R_S = the vectors of R supported inside S. By (b) chi is a character of R_S (|S| <= D).
    Expanding f_C(T) v[c] as in sp398 and grouping the subsets A of S by the class of c + 1_A,
    each group is a coset of R_S and its sum is a non-zero scalar times the sum over B in
    R_S of sigma_B chi(B), sigma_B = (-1)^(alpha . B); by orthogonality of characters this is |R_S| if
    chi = sigma on R_S and 0 otherwise. Therefore f_C(T) v[c] = 0 iff
        chi differs from (-1)^(alpha . B) for some B in R_S.                         (*)
    For an irreducible equation R_S = {0, 1_S} and (*) is Proposition 1(i). If all unit vectors
    of S lie in R, (*) says the assignment behind chi satisfies C: this is the class-vector
    form of sp368's obstruction, and it coincides with sp368's statement only where dim V = 1
    (the A-type rows below).
(d) Consequence. Let K be a set of clauses, Z the union of the supports of their R_S. If no
    character of R_Z satisfies (*) for all C in K, then for D >= |Z| (which covers the widths)
    U contains no class basis vector. |Z| is a sufficient degree, not the least: for the
    triangle of sp398, |Z| = 3 while D >= 2 suffices, since only a, b, a xor b of weight 2 occur.
    A character of all of R satisfying (*) for every clause would be a satisfying assignment
    of F, so for unsatisfiable F, K = all clauses always works, at D >= the number of variables.

## Computation [computed]
tools/chartest.py: R_S by exact elimination; the system (*) as a SAT instance with one selector
per clause; an unsatisfiable core, minimized greedily from 40 random orders (cores re-checked
UNSAT). It reports the core size, |Z|, and Dneed (the sum of weights of the R_S basis vectors,
the quantity of the first version; always >= |Z| and no longer the relevant one).
  instance            | vars | clauses | core | |Z| | sufficient D | settled in sp398 by
  PHP(m,n), 5 sizes   | 6-42 | 9-133   | 3    | 3   | 2            | B
  FPHP(5,4), (7,6)    | 20,42| 75, 238 | 3    | 3   | 2            | B
  FPHP(4,3), (6,5)    | 12,30| 34, 141 | 22,81| 12,30 | (2, by sp368) | A
  onto-PHP(4,3),(6,5) | 12,30| 25, 86  | 3    | 3   | 2            | B
  onto-PHP(5,4)       | 20   | 49      | 45   | 20  | (2, by sp368) | A
  bitPHP(3,1),(5,2),(9,3) | 3-27 | 6-288 | 3  | 3, 6, 9 | 2, 4, 6 (the width) | B
  cliquecol(4,3,2), (6,4,3), (8,5,4) | 26-100 | 85-905 | 3 | 3 | 2 | B
  cliquecol(5,3,2)    | 35   | 133     | 88   | 30  | 30           | undecided there
  cliquecol(5,4,3)    | 45   | 229     | 69   | 44  | 44           | undecided there
  cliquecol(7,4,3)    | 70   | 452     | 147  | 56  | 56           | undecided there
  cliquecol(7,5,4)    | 84   | 691     | 171  | 49  | 49           | undecided there
The search minimizes the number of clauses, not |Z|; smaller Z may exist. [per review] the
reviewer reproduced the cores and |Z| for (5,3,2) and (5,4,3).

## What this means
- The four instances: excluded by this argument at D >= |Z| as tabulated; not decided below.
  No small core was found by the greedy search; that is not a proof that none exists.
- Speculation, not a result: the odd-vertex clique-colouring instances look like the A-type
  pigeonhole instances (most variables in W, large R_S, (*) close to "the assignment satisfies
  the clause"), which would make a small contradictory set unlikely.
- The shift construction is not shown to work for them either: no local evaluation was
  constructed.
- Corrections of my own work: the first script asked for a character on all of R (vacuous for
  an unsatisfiable formula); the first NOTES measured the degree by Dneed and claimed the
  instances need degree above the number of variables, which was wrong.
