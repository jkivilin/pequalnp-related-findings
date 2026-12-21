# Check of the formula-to-program translation used in sp392 (Corollary 2)

2026-12-21 21:25:35 UTC, Fable (AI model); not reviewed. Question: does a depth-d formula with AND, OR and MOD_q
gates and L leaves become a program of length O(L) over a finite monoid that depends only
on d and q?
Source read, as page images: D. A. Mix Barrington, D. Therien, "Finite Monoids and the
Fine Structure of NC1", COINS Technical Report 87-94 (July 31, 1987), the report version
of the J. ACM 35 (1988) paper = reference [5] of Barrington-Straubing; file
papers/UM-CS-1987-094.pdf, supplied by the user. "BT p. n" = the page number PRINTED on
the page (the PDF has one extra front page). Pages read: 1-9. NOT read: the J. ACM
version; Straubing-Therien-Thomas (reference [15], on file).

## What the paper proves [cited]
- BT p. 3: a program ("NUDFA program") of length p(n) over a monoid M is "a sequence of
  instructions in [n] x (A -> M)"; the same notion as in Barrington-Straubing and sp392.
- BT p. 6, Theorem 4 and Theorem 5: a language is in AC0 (resp. ACC) iff it is recognized
  by polynomial-length programs over some aperiodic (resp. solvable) monoid.
- BT p. 6-8, second half of the proof of Theorem 4, the direction we need: "For each
  k >= 1 we will define an aperiodic monoid M_k: to any circuit C of depth k and any input
  string x we then associate a string C^_x of elements of M_k (roughly preserving circuit
  size as string length) such that the product of the string in the monoid tells whether
  the circuit accepts the input." The alphabet is {0, 1, <_and, >_and, <_or, >_or}; "Without
  loss of generality we assume that our circuit is a tree and that all inputs to a gate at
  level i come from gates at level i - 1"; a level-1 gate is encoded by "the concatenation
  of the 0-1 values entering the gate", a gate of level i > 1 by the concatenation of its
  inputs' encodings, each wrapped in a pair of parentheses of its type; M_k is "the direct
  product of the syntactic monoids of OR_k and AND_k" (regular languages defined on p. 7),
  and "The NUDFA program to simulate C is constructed in such a way that it produces on
  input x the value in M_k of the string C^_x."
- BT p. 8, proof of Theorem 5 (MOD_q gates): "similar to the proof of Theorem 4, with the
  addition of modulo counters and MOD-q gates ... we must add new symbols <_(+q) and >_(+q)
  to our alphabet A to represent a MOD-q gate ... define languages (MOD-q)_i
  simultaneously with AND_i and OR_i ... We omit any further details."

## Answer
YES for AND/OR formulas, by the construction as printed; for MOD_q the paper states the
same construction and omits the details.
- The monoid: M_k depends only on the depth k (and, with MOD gates, on q and k): it is the
  product of the syntactic monoids of fixed regular languages. [cited]
- The length [by hand, from the encoding as quoted]: the string C^_x has one letter per
  leaf (each depending on ONE input bit, possibly through a negation) and two constant
  letters (a pair of parentheses) per gate below the output. In a levelled tree of depth
  k with L leaves in which every gate has a leaf below it, there are at most k L gates. So
  the program has length at most L + 2 k L = O(L) for fixed depth; and since constant
  letters can be multiplied into a neighbouring instruction (f'(a) = c f(a)), length at
  most L. The paper itself says only "roughly preserving circuit size as string length".
- Size measure: the encoding is of a TREE; shared gates are unfolded first. This matches
  sp392's reading (size counted in leaves) and Barrington-Straubing's definition of an ACC0
  formula (a tree, size = number of nodes; the string has at most three letters per node).
- Levelling ("all inputs to a gate at level i come from level i - 1") is assumed without
  loss of generality; making an unlevelled formula levelled adds unary gates but no
  leaves, so the bound O(L) for fixed depth is unaffected. [by hand]
- "Solvable group" in Barrington-Straubing's proof of 1.5 is, in this source, a solvable
  MONOID (Theorem 5). For sp392 this does not matter: its theorem holds for every finite
  monoid.
Remaining hedge, honestly: (1) the MOD_q case rests on a proof sketch whose details the
report omits; (2) I read the technical report, not the journal version; (3) the length
count is mine, derived from the quoted encoding, not a statement of the paper. With these
three noted, sp392's Corollary 2 can cite Barrington-Therien, Theorems 4 and 5 (proof,
report pp. 6-8) for the translation, in place of "not checked".
