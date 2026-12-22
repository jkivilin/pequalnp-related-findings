# SP426: the gluing gap of sp406 for thresholds with r removed variables

2026-12-22 18:19 UTC, Fable (AI model); second version after an Opus review :
the theorem was found CORRECT, with computer controls [per review]; NOT in Lean. A generalization of
sp406 Theorem 1 (Lean: sp409) from 2 to r removed variables. Label: [proved here, by hand].

## Setting
n vertices, S a set of k >= 2 of them. Target h (as in sp401/sp406): on a pair q, h = 1 iff q
avoids S; on a triple t, h = 1 iff t has at most one element of S. That is, on weights 2 and 3,
h = Thr_2 of x with the variables of S removed.
MODEL r (my definition, extending sp371's model 2): monotone circuits (AND, OR, fan-in 2) whose
free inputs are all Thr_j(x - R) = [at least j ones outside R], for j >= 1 and R a set of at most
r variables (R empty allowed), and the variables x_i. B_r(k) = least number of gates of a
circuit correct on all pairs and triples; La_r, Lb_r the same for pairs only, triples only.
C(k, 2, r) = the covering number: the least number of subsets of S of size at most r such that
every pair of S lies in one of them (C(k,2,2) = C(k,2); C(k,2,r) = 1 for r >= k).

## Theorem
For 2 <= r, k >= 2 and n >= k + r (C(k,2,r) - 1) + 2:    B_r(k) = C(k, 2, r) - 1.
For r = 2 the hypothesis reads n >= k + 2 (C(k,2) - 1) + 2 = k^2 and this is sp406 Theorem 1.
Some bound on n is needed [per review]: at k = 4, r = 3 a one-gate circuit exists at n = 6, while
n = 7 and n = 8 need two gates.

Upper bound. Take a cover R_1, ..., R_m of the pairs of S by sets of size at most r,
m = C(k,2,r), and the AND of the inputs Thr_2(x - R_a): m - 1 gates.
 On a triple t: Thr_2(x - R_a)(t) = 1 iff at most one element of t lies in R_a. If t has two
 elements of S they share some R_a, so the AND is 0; if t has at most one element of S,
 every R_a (a subset of S) contains at most one element of t, so the AND is 1.
 On a pair q: Thr_2(x - R_a)(q) = 1 iff q avoids R_a. Every vertex of S lies in some R_a (k >= 2:
 it is in a covered pair), so the AND is 1 iff q avoids S.
Lower bound. Let a circuit with s gates be correct; it reads a set D of at most s + 1 inputs
and is monotone in them (the read-set lemma of sp409). Suppose s + 1 < C(k,2,r), that is
s + 1 <= C(k,2,r) - 1. The inputs of D mention at most r(s + 1) <= r (C(k,2,r) - 1) vertices, so by
the hypothesis on n two vertices w, w' outside S are not mentioned.
Fix a pair {i, l} of S. The pair g = {w, w'} is good (h = 1) and the triple b = {i, l, w} is bad
(h = 0). By monotonicity some input of D is 1 on g and 0 on b. Which inputs can that be?
 - x_j: 1 on g only for j in g, but w, w' are not mentioned. No.
 - Thr_j(x - R) with R avoiding w, w': on g it is [2 >= j], so j <= 2. On b the number of ones
   outside R is 1 + |{i, l} minus R| >= 1, so the value is 0 only if j = 2 and {i, l} is inside R.
So D contains Thr_2(x - R) with {i, l} inside R, for every pair {i, l} of S: the sets R meet S
in a cover of the pairs of S by sets of size at most r. Hence |D| >= C(k,2,r), a
contradiction. So s >= C(k,2,r) - 1. QED

## Corollaries [by hand]
1. Lower bound on the cover: every block covers at most C(r,2) pairs, so
   C(k,2,r) >= C(k,2)/C(r,2) = k(k-1)/(r(r-1)) [by hand]; Schoenheim's bound
   ceil((k/r) ceil((k-1)/(r-1))) is slightly better [cited from memory; NOT looked up].
   Upper bound on the cover [per review; checked by me]: split S into g = ceil(k / floor(r/2)) groups
   of size at most floor(r/2) and take all unions of two groups: C(g,2) blocks of size at most r,
   about 2k^2/r^2 for even r, covering every pair (g >= 2). Hence C(k,2,r) = Theta(k^2/r^2) and
   B_r(k) = Theta(k^2/r^2) for 2 <= r <= k.
2. The slices stay cheap: every input of model 2 is an input of model r, so
   La_r <= La_2 = ceil(k/2) - 1 and Lb_r <= Lb_2 <= 2k - 4 (sp422). (Sharper: La_r = ceil(k/r) - 1 by the
   same two arguments with vertex covers in place of pair covers; not written out.)
3. So for every FIXED r the glued circuit needs Theta(k^2 / r^2) gates while the two slices need
   O(k): the answer of sp406 ("glue <= slice sum + O(1)" is false, and so is "glue = O(slice sum)")
   holds in every model r with r = o(sqrt k). With r fixed and k the largest value allowed by
   the hypothesis n >= k + r (C(k,2,r) - 1) + 2 (for r = 2: k = floor(sqrt n); in general k of order
   sqrt(r n)): Theta(n/r) gates for the glue against O(sqrt(r n)) for the slices.
4. At r ≥ k the gap closes (C = 1, B = 0); for √k ≲ r < k it is open.

## Small cases checked by hand
r = 2: C(k,2,2) = C(k,2), the known theorem. k = 3, r = 3: C = 1, B = 0, the single input Thr_2(x - S).
k = 4, r = 3: the six pairs of four points need three triples (two triples share at least two
points and cover at most 5 pairs), so B = 2; Schoenheim: ceil((4/3) ceil(3/2)) = 3. Consistent.
Computer controls [per review; not run by me]: sp402's tool adapted to all Thr_j(x - R) with
|R| <= 3, and an independent brute force over all circuits with at most 2 gates:
k = 4, n = 12, r = 3: size 1 UNSAT, size 2 SAT (B = 2); k = 5, n = 16, r = 3: sizes 1, 2 UNSAT, size 3 SAT
(B = 3 = C(5,2,3) - 1); the k = 5, size 2 proof is drat-trim VERIFIED; both circuits found were
re-checked from the input definitions. The reviewer's tools (gluer.py, check.py) are in its
own scratch directory; copied to review-tools/.

## What this does and does not say
It extends a statement about one family of free inputs; it is not a lower bound in any
standard circuit model, where these thresholds are not free. Its use is for the
negation-limited / slice route (sp369, sp371, sp401): making the free inputs richer by a
constant number of removed variables does not remove the gluing obstruction.

## Framing [per review]
A new but elementary observation (a monotone separating input plus a covering number); a
brief literature search by the reviewer found no prior statement of the link. "New" here
means "not found", in a model of our own definition.

## Files in this folder
Paths such as out/... above refer to the working directory where the runs were made; this folder holds the notes, the tools and cert/ (CNFs, SHA256SUMS including the proofs, drat-trim logs) where present. Large proof files and logs are not included.
