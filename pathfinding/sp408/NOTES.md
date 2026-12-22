# SP408: route 4 of the 407 plan: are band lower bounds easier than general ones, and can
# approximation reach the NOT budget?

2026-12-22 04:24:06 UTC, Fable (AI model); reading plus by-hand arguments. Reviewed by another AI
model (Opus): sound, parking justified; its corrections applied 2026-12-22 04:27:37 UTC. No new result.
Sources: K = Kardes arXiv 2612.00464 (copy in sp347; lines cited); Ros = papers/ros15.txt
(Rossman CCC 2015; abstract and lines 1-75); sp348, sp358, sp369, sp401, sp406 (own).
NOT read: Berkowitz 1982, Valiant 1986, Wegener's book, Dunne (slice functions);
Amano-Maruoka 2004/2005; Jukna 2004; the body of Rossman's paper.
Band_D(f) = the function that is 0 below weight a, f on the D layers a..a+D-1, 1 above.

## Answer in short
(a) Berkowitz-type check: for CONSTANT width the kill triggers (band lower bounds are
    general lower bounds up to a polynomial). For growing width it does not: there is
    a window, up to n^(D + O(1)), in which a monotone lower bound for a band implies
    nothing general. But a band LOWER bound does not lead to NP either; only a band
    UPPER bound would move the threshold of sp369. Neither is in sight.
(b) Approximation / correlation at the NOT budget log n - log log n + O(1): the one
    generic transfer in the literature (Rossman's lemma) is capped near (1/2) log n
    negations, and Amano-Maruoka's direct method is at (1/6) log log; nothing reaches
    the budget.
Route 4 is parked with these reasons. Consistent with the plan: no NP-reaching route
that avoids the recorded obstacles is known to us.

## 1. The Berkowitz-type relation for bands [cited + by hand]
[cited, K 497-505, Lemma 5.1] f monotone with a circuit of size s (negations allowed);
then Band_D(f) "has a monotone circuit of size n^(d + O(1)) (s + 1)" (d = D).
[by hand] Apply it to f := Band_D(f) itself (it is monotone and its band is itself):
   C(Band) <= C_mon(Band) <= n^(D + O(1)) (C(Band) + 1),
C = general circuit size, C_mon = monotone size. Hence:
- D constant: monotone and general complexity of bands are polynomially related, as for
  slices (D = 1 is Berkowitz's theorem [repo, sp358 Lean, with constants]). A
  superpolynomial monotone lower bound for a constant-width band of an explicit
  function IS a superpolynomial general lower bound. Kill at constant width:
  constant-width band lower bounds are exactly as hard as general ones, so they are
  no easier intermediate target.
- D = D(n) growing: a monotone lower bound L for Band_D gives the general bound
  L / n^(D + O(1)), which is empty for L <= n^(D + O(1)). So monotone band lower bounds
  between poly(n) and n^D are monotone-only statements: not as hard as general ones.

## 2. What a band is, restated [by hand]
Band_D(f) = Thr_a AND f OR Thr_(a+D). So C_mon(Band_D(f)) is, up to O(n log n) gates, the
least size of a MONOTONE circuit that agrees with f on D consecutive layers. For D = 1
this is polynomial in the general size of f; for D = n it is C_mon(f), which can be
exponentially larger than C(f) (Tardos [mem]; the paper is K's reference [Tar87],
K 870, "The gap between monotone and non-monotone circuit complexity is exponential"). So for such f there is a
width at which the cost leaves the polynomial range; the open question (sp348) is
whether that can happen at D = O(log n) (cost n^(Omega(D))) or only at D = polylog and
beyond (cost 2^(D^Omega(1)) poly).
Two facts on record:
- Embedding lower bound: fixing variables embeds any monotone h on about D variables
  into a width-D band, so C_mon(Band_D) >= the monotone complexity of the best explicit
  h on D variables, at most 2^D and currently 2^(D^(1/2 - o(1))) (K 288: Cavalar-Kumar-
  Rossman). An n^(Omega(D)) bound must use far more than D variables across the layers.
- The pseudo-complement selector fails (no construction known; not an impossibility). With g_(w,i) = Thr_w(x minus x_i) in place
  of NOT x_i in a De Morgan circuit for f one gets monotone u_w with u_w = f on layer w,
  u_w >= f above it, u_w <= f below it, and u_w non-increasing in w. So
  u_(a+D-1) <= f <= u_a on the band, and f(x) = u_|x|(x). The map x -> u_|x|(x) is itself
  monotone (it is the band), but the two natural monotone combiners collapse:
  OR_w (Thr_w AND u_w) = u_a and AND_w (Thr_(w+1) OR u_w) = u_(a+D-1). So this particular
  construction gives nothing; that is all it shows.

## 3. What each direction would give, one-way [by hand from sp369 S1]
sp369 S1: for a monotone NP family f, L_(<= r(D))(f) > U(D) = about n^(D + O(1)) poly(n)
implies NP not in P/poly, with r(D) = ceil(log2 ceil(n/D)) NOT gates; U comes from the
band UPPER bound.
- A better band upper bound B(D) (in place of n^(D + O(1)) s) lowers the threshold to
  about (n/D) B(D): e.g. B = 2^(O(D)) poly would make "superpolynomial size with
  log n - log log n + O(1) NOT gates" sufficient for NP not in P/poly. Useful, and not
  available: no construction is known (Section 2), and in free-threshold models
  gluing is provably not free (sp406).
- A band LOWER bound n^(Omega(D)) for some monotone f in P/poly shows that this
  construction cannot be improved. It gives no lower bound for NP and does not
  exclude other ways of spending few NOT gates.
- Lower bounds for L_(<= r)(f) themselves: by sp369 S2 the subcube-fibre arguments
  (which include Kardes's) prove at most (D + 1) 2^(D + 1), below U(D) at every width.

## 4. Approximation and correlation at the NOT budget [cited + by hand]
[cited, K Table 1 (lines 86-106) and 465-474] Amano-Maruoka: CLIQUE, floor((1/6) log log m)
NOT gates; Kardes improves the clique threshold to about sqrt(log w) log log w NOT gates
(Cor 4.3) by her recursive-majority construction; her CLIQUE theorem gives log m - (4 + eps) log log m for CLIQUE(m, ceil(m/2)); Jukna: multi-output,
log n - O(log log n); Rossman: (1/2 - eps) log n NOT gates for NC1.
[cited, Ros abstract; three separate statements]
- the transfer (ros15.txt 23-26): "if a balanced monotone function f is 1/2 + delta hard for
  monotone circuits of a given size and depth, then f is 1/2 + (2^(t+1) - 1) delta hard for
  (non-monotone) circuits of the same size and depth with at most t negation gates";
- about the correlation bound (17-19): it "is nearly best possible, since every monotone
  function has agreement 1/2 + Omega(log n / sqrt n) with some function in mNC1";
- about the negation count (27-29): "Our bound on negations is 'half' optimal, since
  ceil(log(n + 1)) negation gates are known to be fully powerful for NC1".
[by hand] Combining the first two: the transfer needs (2^(t+1) - 1) c log n / sqrt n < 1/2,
that is t < (1/2) log n - log log n + O(1). The budget of sp369 is
log n - log log n + O(1): out of reach for an argument via this lemma under the uniform
distribution (the lemma holds for other product distributions [per review]; the
agreement floor is stated for the uniform one). Amano-Maruoka's direct approximation
is exponentially further away. I found no non-fibre method stated for more than
(1/2) log n negations in what I read.
(Also: Rossman's lower bound is for depth O(log n), and his hard function has
polynomial monotone circuits of larger depth (K 70-73).)

## 5. Verdict
Parked. Constant width: equivalent to general bounds. Growing width: a monotone-only
window exists, but lower bounds in it do not reach NP, and for the useful direction
(a cheaper band) no construction is known; the pseudo-complement selector fails. The two known non-fibre techniques stop at
(1/6) log log and (1/2) log n negations.
What would reopen it: a band upper bound 2^(O(D)) poly(n, s) (any construction that does
not enumerate dropped sets), or a negation-limited technique that is neither
subcube-fibre nor via correlation.
