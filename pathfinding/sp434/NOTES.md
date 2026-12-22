# SP434 (queue item U): the gluing gap at every slice level

2026-12-22 19:38 UTC, Fable (AI model); by hand; NOT reviewed, NOT computed. An immediate extension of sp426
(published) from the slices at weights 2, 3 to the slices at weights w, w + 1. Label [proved here].
Answer to the item's question: the glue size is the SAME pair-covering number at every level w;
it does not become a covering of w-subsets.

## Setting
n vertices, S a set of k >= 2 of them, w >= 1. Target on the two slices of weights w and w + 1:
h = Thr_w of x with the variables of S removed, that is
  on a w-set q:      h(q) = 1 iff q avoids S;
  on a (w+1)-set t:  h(t) = 1 iff t has at most one element of S.
(w = 2 is the target of sp401 / sp406 / sp426.) Model r (r >= 2), as in sp426: monotone circuits over the
free inputs Thr_j(x - R), j >= 1, |R| <= r, and the variables. B_r^w(k) = least number of gates of a
circuit correct on both slices. C(k,2,r) = least number of subsets of S of size at most r covering
all pairs of S.

## Theorem [proved here]
For r >= 2, k >= 2, w >= 1 and n >= k + r (C(k,2,r) - 1) + w:    B_r^w(k) = C(k,2,r) - 1.
Upper bound. AND of Thr_w(x - R_a) over a pair cover R_1, ..., R_m (subsets of S). On a (w+1)-set t:
Thr_w(x - R_a)(t) = 1 iff at most one element of t lies in R_a; so the AND is 1 iff no two elements
of t ∩ S share a block iff |t ∩ S| <= 1. On a w-set q: Thr_w(x - R_a)(q) = 1 iff q avoids R_a; every
vertex of S is in some block (k >= 2), so the AND is 1 iff q avoids S.
Lower bound. Let a correct circuit have s gates, s + 1 <= C(k,2,r) - 1; it reads at most s + 1 inputs
(read-set lemma of sp409), mentioning at most r (C(k,2,r) - 1) vertices, so w vertices f_1, ..., f_w
outside S are unmentioned. Fix a pair {i, l} of S. Good point g = {f_1, ..., f_w} (a w-set avoiding
S: h = 1); bad point b = {i, l, f_1, ..., f_(w-1)} (a (w+1)-set with two elements of S: h = 0). Some read
input is 1 on g and 0 on b:
 - a variable x_j is 0 on g (the f's are unmentioned);
 - Thr_j(x - R), R avoiding the f's: on g its value is [w >= j], so j <= w; on b the number of ones
   outside R is (w - 1) + |{i, l} minus R| >= w - 1, so the value is 0 only if j = w and {i, l} is inside R.
So for every pair of S some read input Thr_w(x - R) has R containing the pair: the sets R ∩ S form
a pair cover by sets of size at most r, hence at least C(k,2,r) inputs are read: contradiction.
So s >= C(k,2,r) - 1. QED
For w = 2 this is sp426's theorem with the same hypothesis on n.

## The slices [proved here for La; upper bound only for Lb]
- Weight w only ("q avoids S"): exactly ceil(k/r) - 1 gates for n >= k + r (ceil(k/r) - 1) + w. Upper: AND of
  Thr_w(x - R_a) over a partition of S into ceil(k/r) blocks. Lower: good {f_1..f_w} against bad
  {i, f_1, ..., f_(w-1)} (a w-set meeting S): the separating input is Thr_w(x - R) with i in R (same
  computation), so the read inputs cover S by sets of size at most r.
- Weight w + 1 only ("at most one element of S"): at most 2k - 4 gates for k >= 3, by sp422's chain with
  Q_v := Thr_(w+1)(x - x_v) = [v not in t], R_uv := Thr_w(x - x_u - x_v) = [not both in t],
  V_uv := Thr_(w+1)(x - x_u - x_v) = [neither in t]; the chain's correctness proof uses only these three
  identities. Lower bounds for this slice at general w are NOT claimed here (the server
  analysis of sp406 / sp431 would have to be redone with all Thr_j; I expect it to carry over,
  not checked).
So at every level w and for every fixed r: glue Theta(k^2 / r^2), slices O(k).

## Small cases by hand
w = 2: sp426. w = 1, r = 2, k = 2: target on singletons "not in S", on pairs "not both in S"... (a pair
with one element of S is good); C(2,2,2) = 1, B = 0: the single input Thr_1(x - x_i - x_l); on a singleton
it is 1 iff the vertex is outside {i, l}; on a pair it is 1 iff some vertex is outside {i, l}, i.e.
unless the pair is S itself. Correct.
NOT checked by computer. Natural control: sp402's tool at w = 3 (4-sets and 3-sets), k = 3, 4, r = 2.

## What this adds
Only that weight 2 was not special: the obstruction to gluing two adjacent slices in the
model with free r-removed thresholds is the pair-covering number at every level. Same scope
as sp426: a statement about a family of free inputs of our own definition.
