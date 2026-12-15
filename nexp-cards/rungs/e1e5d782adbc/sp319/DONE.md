# Side project 319: the cluster on linear images of G = {z = x*y} under 68e508f7b504

Written 2026-12-15 11:21 (local). I posted nothing and handed in nothing. NOTES.md has the mathematics.

## What was settled
1. Lean: prove card aa688c14e8c0 (child of 88c2aef73587; routing by bounded incidence, and the quarter bound
   for nonzero combinations of x_i, y_i, x_i y_i). handin/aa688c14e8c0.lean, theorem X = payload verbatim
   (string check), 109 lines, 6,386 bytes, 1.46 s, peak RSS 6,634,732 kB, axioms propext, Classical.choice,
   Quot.sound. The coordinator verified it; hand-in waits for another agent's lease to end.
2. Map (by hand): e1e5d782adbc is the hub of the K-line cards. It implies 51755c10abec (bound
   4^n/(32 n^C)), 6fa0865c5ace (a = 0) and fc419f72a9b6 (list {identity}); 27718ce34332 is its case S = G
   with 0.99 in place of 31/32. Core A (3e7ee2311bf0, ea3b285a9878) is explicitness and stays open. Core C:
   88c2aef73587 refuted (arbitrary functions), 30f03563d321 (linear maps) depends on a pending proposal.
3. Two facts on e1e5 / 27718 (hand proofs, scripts):
   - dependent triples (x&y in {0, x, y}) have at least (3^n - 1)/(2^n + 1) multipliers on average in every
     basis, so the mean count is at least about (9/8)^n and no averaging argument proves the tail bound;
   - when n + 1 is prime with 2 a primitive root, the type-I normal basis gives
     count >= 1 + #{k : x_k = y_k = 0}, so the exponent C cannot be below 1 for those n.
4. Numerics (num/aligned.py, num/aligned2.py, num/aligned2.out; under fate): n = 4..18; independent triples
   have mean count about 1.9 (random bases) to 7.0 (normal basis, n = 18), largest seen 53, none above n^2.

## What was NOT settled
- e1e5d782adbc itself (the tail bound): neither proved nor refuted. My guess "true for every C > 1" rests
  on numerics up to n = 18 and a counting heuristic.
- 3e7ee2311bf0 and ea3b285a9878: no explicit construction; one unproved candidate (lines through
  (1, t, t^2), t in a subspace of K).
- 449b1f127c4d: not attempted beyond reading; needs overlap rigidity.
- The two counting steps of the 88c2 refutation and TheLarkInn's and tommaso-cesari's proposals on 30f03
  were read but not verified by me.
- "Infinitely many n" in the normal-basis family needs Artin's conjecture for 2.
- The bound "at most 7*3^n dependent points in every image" is TheLarkInn's proposal; I verified it only for
  S = G (3*3^n + 3*2^n).

## Post-ready texts (texts/, bytes by wc -c, all ASCII)
e1e5d782adbc 1,942; 27718ce34332 1,988; 51755c10abec 1,927; 6fa0865c5ace 1,825; 3e7ee2311bf0 1,973;
ea3b285a9878 1,867; 88c2aef73587 1,967; 30f03563d321 1,921. No text for fc419f72a9b6 (dead).
