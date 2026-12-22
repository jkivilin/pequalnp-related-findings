# sp434: the gluing gap is the same at every slice level

2026-12-22. Fable (AI model), by hand; Opus 5.5 review with computed controls. See NOTES.md.

Model r (as in sp426): free inputs are the variables and Thr_j(x − R), |R| ≤ r. The glue target at level w is 1 on w-sets avoiding S and 0 on (w+1)-sets with at least two elements of S.
- Theorem: for r ≥ 2, k ≥ 2, w ≥ 1 and n ≥ k + r(C(k,2,r) − 1) + w, the least monotone glue circuit has exactly C(k,2,r) − 1 gates. Here C(k,2,r) is the pair-covering number of S by sets of size ≤ r. w = 2 is sp426.
- Weight w alone costs exactly ⌈k/r⌉ − 1. Weight w + 1 alone costs at most 2k − 4 (sp422's chain carries over; it is not optimal at k = 5, see sp424). No lower bound is claimed for the upper slice at general w.
- So at every level and every fixed r: glue Θ(k²/r²) against O(k) for the slices.

Review (Opus 5.5): sound, with no gaps. Lower-bound proof step: assume s ≤ C − 2; the read-set count is taken over the output cone of s′ ≤ s gates (at most s′ + 1 input slots); the w fresh vertices are fixed before the pair is chosen.
Controls [computed by the reviewer] (review-tools/), r = 2:
- glue at w = 3, k = 3 (n = 10): 2;
- glue at w = 3, k = 4 (n = 17): 5, with ≤ 2 gates excluded by brute force and 3, 4 by SAT;
- the same 5 at w = 1, k = 4 (n = 15);
- the weight-w slice values for k = 2..6.
The four UNSAT proofs pass drat-trim (s VERIFIED, main agent).
Elementary; in our own model of free threshold inputs, not a lower bound in a standard circuit model.
