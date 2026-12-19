# Project 368 plan (Fable, 2026-12-19 12:09 EET): can the shift construction reach a random CNF?

Planner and executor: Fable (rule: all = 51, fable = 56 at 10:05Z; I execute). Review: one Opus
reader after, run by the coordinator.

## Question
366 and 367 leave the decoder line needing a Frege-hard formula with a local evaluation. The
coordinator asks: pigeonhole variants, clique, or a random CNF? I take the random CNF, because
it is the one case with a standard bridge to linear systems, and I expect a clean negative
answer for the construction we have. The project ends with a verdict on the whole line.

## The bridge [by hand; standard for polynomial calculus, to be quoted]
A clause C on variables x, y, z is one of the clauses of the CNF of the parity equation
x + y + z = b_C (b_C fixed by the signs of C). So a 3-CNF F is a sub-formula of CNF(S_F), S_F
the 3-XOR system with one equation per clause. A refutation of F is a refutation of CNF(S_F);
a local evaluation of CNF(S_F) is one of F. Direction: lower bound for CNF(S_F) ==> lower
bound for F. Not conversely, and NOT for sub-systems of S_F (a sub-formula is harder, so a
bound for a sub-system says nothing about F; I made this mistake while planning and record it).
So a local evaluation for random 3-XOR above the threshold, in characteristic p odd, would give
AC0[p]-Frege lower bounds for random 3-CNF at every depth: open, and a Frege-hard candidate.

## Claims to establish
C1 [by hand, written out]. Xiao's Lemma 4.2 for an arbitrary system B f = beta over Z/q
   (B any integer matrix, rows = equations, columns = variables; one-hot encoding): the space
   is V = K[(Z/q)^E / im B^T]; potentials live in (Z/q)^R / ker B^T; the proof uses the graph
   only through ker B^T = <1> and "two representatives of support < n/2 coincide", which
   become ker B^T and the minimum weight d of a nonzero element of ker B^T. State the general
   (4.1), (4.2) and the lemma, and mark each step of the paper's proof as unchanged or changed.
   Test: the Tseitin case is recovered literally.
C2 [Lean, small]. A local evaluation on a one-dimensional space is a satisfying assignment:
   for a CNF F, LocalEval K V F D with finrank V = 1, U != bot, D >= 2 ==> F is satisfiable.
   (The T_i are scalars; words [i] and [i, i] have the same letter set, so t_i^2 = t_i; the
   clause polynomials vanish at t.) Hence no unsatisfiable CNF has one. On the SP362/SP363
   types, in a standalone file with the needed definitions copied verbatim.
C3 [by hand + C2]. dim V = q^(|E| - rank B). If B has full column rank over Z/q (q prime), the
   shift construction lives on a one-dimensional space and gives nothing, whatever the decoder.
   More generally, directions of (Z/q)^E / im B^T coming from variables that occur in no
   equation, or that are removed by peeling (variables of degree 1 with their equation), carry
   no constraint: state exactly what survives after peeling.
C4 [computed, exact GF(2) rank; own code, single self-contained file, python3 -I]. For random
   3-XOR with m = Delta n equations, n up to a few thousand, Delta from 0.5 to 5: n - rank,
   and the same after peeling to the 2-core. Expectation: above the satisfiability threshold
   (about 0.918 for k = 3 [mem: Dubois-Mandler; to be quoted]) the core system has full column
   rank or a deficiency of O(1), so C3 applies; below it the system is satisfiable and there is
   nothing to refute. Controls: Tseitin on a cubic graph must give n/2 + 1 (edges minus
   vertices plus one); an empty system must give n.
C5 [by hand]. Consequence: the shift construction cannot give a local evaluation of
   CNF(S_F) for a random 3-CNF above the threshold; what it needs is an underdetermined system
   with few dependencies among the equations, which is Tseitin-like. This excludes one
   construction, not local evaluations in general; say so.
C6 [by hand, short]. Pigeonhole and clique: what can be said with sources (onto-functional
   pigeonhole follows from counting [mem, to be quoted or left as mem]; clause width is not
   constant, so prop32_rho_width needs D above the width or an extension encoding). No
   construction is attempted.
C7. Verdict on the decoder line for pathfinding, and a recommendation for the next route with
   reasons. My present view, to be confirmed or revised by C1-C5: the line has run its course
   as a route toward NP; its products (363-367) stand as formal results about AC0[p]-Frege.

## Sources to read (papers only)
- A source for the clause-to-parity bridge in polynomial calculus (Ben-Sasson-Impagliazzo or
  Alekhnovich-Razborov): quote the sentence.
- A source for the k-XORSAT threshold and the rank or number of solutions above it
  (Dubois-Mandler; Pittel-Sorkin): quote, or keep [mem] and rely on C4 for the finite range.
- Xiao's paper, Section 4 (have it).

## Steps and tests
1. C1 written out; test as above.
2. C2 in Lean; tests: exit 0, standard axioms, no sorry; statement read back against
   LocalEval; verbatim block cmp-identical to its source.
3. C4 script and output; controls pass; numbers in NOTES.md.
4. C3, C5, C6 by hand with every claim labelled; sources quoted with file lines.
5. C7; DONE.md with measured times; hub text <= 2000 bytes (wc -c); PATHFINDING paragraph.
fate run --mem 10G --name sp368 for the Lean compile; the rank computation is small (bitset
Gaussian elimination, n <= 4000), run under nice.

## Risks and stop conditions
- C3 may be too quick: the quotient by im B^T may not be forced (another choice of space could
  avoid it). I checked one alternative by hand (no quotient: the vertex identity (4.5) then maps
  a basis vector to a different one, so clause polynomials do not vanish); the notes must state
  exactly which construction is excluded.
- C4 may show a large deficiency in the core above the threshold. Then C5 is false as stated
  and the project turns into describing the surviving space; that would be the more
  interesting outcome.
- If a source shows the bridge fails for our one-hot encoding at q = 2, C1 gets a translation
  step (T_x := T_{e,1}); by hand.

## Not in scope
A decoder for hypergraph systems (the open problem recorded in 351, section 6); any new lower
bound; ETH, SETH or k-Clique as premises.
