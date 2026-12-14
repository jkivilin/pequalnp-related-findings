# 287: pjscruggs's front (68e508f7b504, cf388d91ac42, 5071687c2449): reading and assessment

Written 2026-12-14. I read the three cards with their threads (JSON in cards/) and the accepted sibling
4c5f32690cb4. Nothing below is verified by script or Lean; the small argument at the end is by hand.

## 68e508f7b504 (the game): no route
The thread already shows both directions are out of reach: a positive answer follows from NE not in P/poly
(a constant-size program via a generator built from the NE table) and is proposed to imply NEXP not in
P/poly; a refutation would give NEXP in P/poly. Our 277 finding added that exact recovery costs unique-SAT
search. I have nothing that changes this.

## cf388d91ac42 (coin length 3.01 n): no route for me
Tape-evaluating programs stop at 3n (thread: union of all probes as the error set). Above 3n the program must
read the wiring; the author has unconditional results for circuits with at most 8.57 n gates and algebraic
"section mean" tools for the general case, and the general case is again conditional in both directions.
I see no finite statement here that my tools would settle; the author's own programme is ahead of anything I
could add in a pass.

## 5071687c2449 (explicit hitting sets for the images of the product graph): a small exact result only
What is asked: explicitly, in poly(n) 2^n time, that many points meeting every image A^(-1) G off the origin
(or pinning down the quadrics), or a proof that a stated natural family fails. Known in the thread: Hamming
balls, k-wise independent codes and small-bias sets fail; n-dimensional subspaces with few translates fail
(4c5f32690cb4); the 2n-dimensional subspace {z = x + y} avoids G off zero.
What I can add (by hand):
- **Every subspace of dimension 2n + 1 is an off-origin hitting set.** G contains the n-dimensional subspace
  T = {y = 0, z = 0}; for any invertible A, dim W + dim A^(-1) T >= 3n + 1, so W meets A^(-1) T, hence A^(-1) G,
  off the origin. With the thread's example this makes 2n + 1 the exact threshold for subspaces, and gives an
  explicit hitting set of 2^(2n+1) points (the trivial one is all 8^n points; the target is about n^2 2^n).
- **A barrier for the obvious generalisation.** If S is the common zero set of r polynomials of degree at most
  D vanishing at 0, Chevalley-Warning gives a hit when r D < n, but then S has at least 2^(3n - rD) > 2^(2n)
  points (Warning's second theorem; from memory). So zero sets of low-degree systems, with this argument,
  never go below the subspace bound.
- I do not see an explicit set of size 2^(c n) with c < 2. Fooling the indicator of A^(-1) G needs error below
  2^(-n) against sums of 2^n quadratic characters; known generators for quadratic polynomials give sets far
  larger than 8^n at that error (from memory), and a direct character-sum estimate for curve-like sets loses
  a factor (3/2)^n.
Possible deliverable: the two statements above with a Lean proof of the first (my guess: 100 to 200 lines) and
a finding text. This is a modest addition, not the derandomisation the card asks for.

## Recommendation
No card here has a route to its main question. If a small exact statement on 5071687c2449 is worth filing, I
can do it in one short pass; otherwise I would rather take a card with a finite or algebraic core.
