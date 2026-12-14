# 299 plan and result: card fa8a8a61cf52 (parities of affine MOD 3 tests, low rank plus sparse edits)

Written 2026-12-14. Read: the card, its note and thread, our earlier finding (rungs/fa8a8a61cf52).

## Feasibility view
Low for a full answer. An obstruction cannot be proved by counting (a random list works, as the thread
notes), so "no" would be an unconditional statement about 2^O(n)-time constructions. A full "yes" needs the
case the card's author left open. What I can give is a reduction that removes the row space from the
problem, and a precise statement of what is then left.

## Lemma A (reduction; hand proof, identity checked by num/decomp_check.py on 5 random cases)
Notation: x in {0,1}^N, tests t_i(x) = [<U_i, Vx> + <E_i, x> + b_i in A_i] over F_3, i <= m, V of r rows,
rows of E of weight <= w, f = XOR of the t_i. For z in F_3^r let G_z(x) = XOR_i [<U_i, z> + <E_i, x> + b_i
in A_i]: the same tests with the low-rank part replaced by the constant z. Each test of G_z reads <= w bits.
With om a primitive cube root of unity and H_g(x) = 3^(-r) sum_z om^(-<g,z>) (-1)^(G_z(x)):
   (-1)^(f(x)) = sum_{g in F_3^r} H_g(x) om^(<gV, x>),      sum_g |H_g(x)|^2 = 1.
Proof: Fourier inversion on F_3^r of z -> (-1)^(G_z(x)), evaluated at z = Vx; Parseval.
Consequence: let a list D satisfy, for every v in F_3^N and every XOR G of <= m affine MOD 3 tests of
width <= w (no low-rank part),
   | E_D om^(<v,x>) (-1)^(G(x)) - E_U om^(<v,x>) (-1)^(G(x)) | <= eps.
Then D fools every f of the card with rank <= r within 3^r eps (in the +-1 scale). So eps = 3^(-r) / 4
gives error 1/8. No condition on the row space of the low-rank part: short and intermediate-weight vectors
are just some of the v.

## What is left (the open core in this form)
(Q) A list from parameters alone, of size 2^((w + r) n^o(1)), that fools "one MOD 3 phase of arbitrary
    support times an XOR of <= n^c width-w MOD 3 tests" within 3^(-r)/4.
    I.e. a generator for the rank-free class with seed (w + log(1/eps)) n^o(1): additive in log(1/eps).
- The bucket method of the card (w 2^s buckets, degree O(s) inside a bucket) needs error eps/(number of
  buckets) in every bucket, so seed about r per bucket: w r in total. That is the product bound again.
  So Lemma A turns "intermediate-weight subspaces" into "exponentially small error for the rank-free class".
- Read-once case: if the edit rows have pairwise disjoint supports, phase times XOR is a product of
  functions on disjoint blocks of <= w bits with values in the unit disc. Generators for such product tests
  with seed about (w + log(m/eps)) polylog are in the literature (from memory: C. H. Lee, "Fourier bounds
  and pseudorandom generators for product tests", CCC 2019; I did not re-read it). With that, the card
  holds for every delta when the edit rows are disjoint, whatever the row space. To be checked before use.
- General overlapping edit rows with error 3^(-r): open; I have no generator and no reduction to a known
  hard problem.

## Size
One note, one script (done), one finding text. Lean: the Fourier identity of Lemma A is small (inversion
and Parseval on F_3^r), about 100 lines if wanted; not written.
