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

## Added: the normal-basis count in Lean (stage a)
- lean/SP319/Normal.lean (116 lines): shift_works (any commutative ring, any n, g^(n+1) = 1),
  multipliers_distinct. Count.lean (68): Works, Good, normal_count (at least 1 + #common zeros unit
  multipliers at every point), good_map. N4.lean, N10.lean (41 each): normal4, normal10 for EVERY field with
  2^4 / 2^10 elements; the good g comes from the model field (decide +kernel) and FiniteField.ringEquivOfCardEq.
- Single files (bundle_normal.py), measured through their check twins, one run each:
  handin/normal4.lean 392 lines, 15,202 bytes, 1.54 s, peak RSS 6,671,720 kB;
  handin/normal10.lean 2,947 lines, 137,099 bytes, 15:05.54, peak RSS 11,077,924 kB (the 1024-element model
  of 314 is inlined; a watcher set to kill above 15 GB never fired). Both: propext, Classical.choice, Quot.sound.
- Not in Lean: the binomial tail (most points have at least n/8 common zeros), and the existence of a good g
  for general n (n + 1 prime, 2 a primitive root).

## Added 12:02: search over bases (stage b)
num/climb.py (self-contained; hill-climb over bases of GF(2^n), moves b_k += b_l or b_k random; objective: mean
number of working multipliers on a fixed sample of independent triples), output num/climb.out.
Best mean, re-scored on a fresh sample of 600 points: n = 6: 3.24; n = 8: 2.85; n = 10: 4.82; n = 12: 5.40
(n/4 + 1 = 2.5, 3, 3.5, 4). The best bases are the polynomial basis (n = 6, 10, slightly modified at 10) and
the type-I normal basis (n = 12); no improving move was found from the normal basis at n = 12 in 34,053
steps. Largest single count 25. Random starts only reached 2.0-2.9, so the climb is a weak optimiser and
this is weak evidence; it shows no growth faster than linear in n.
