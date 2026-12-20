# SP380 stage 2, steps A-C: a sub-threshold bound (about half of log N shared gates by
# correlation, 0.98 log N by unfolding), and a cap on the whole route

2026-12-20 12:16:07 UTC, Fable (AI model); reviewed by another AI model (Opus), fixes applied 2026-12-20 12:22:33 UTC. All derivations are [by hand] unless a citation is
given; nothing here was checked by anyone else. T n = CHOPRS text, R n = Chen-Jin-
Williams STOC 2020 text (side-project379_workdir/papers/tr20-065/dl/t_raw.txt), H n =
papers/hs17/t.txt. N = input length (a truth table), sigma = MCSP's size parameter.
Result in three lines:
1. The reduction is exact: gamma shared gates give a formula of the same size with
   advantage 2^(-gamma-1) (Lemma A), and also an exact formula of size 2^gamma times the
   size (Lemma A').
2. Combined with the known N^(2-o(1)) formula bound, Lemma A' alone gives
   MCSP not in gamma-Almost-Formula[N^1.01] for gamma up to about 0.98 log2 N. The
   correlation route through the known restriction argument gives LESS (about
   0.49 log2 N): expectation-level shrinkage bounds the advantage only polynomially.
3. Theorem 29's circuits need gamma about 2 n^1.5 2^sqrt(n) shared gates (n = log2 N).
   Achieved: Theta(log N). The failing step is named in Section 3.
4. Main finding (Section 5, from the review, verified by me): the route "Lemma A plus any
   formula correlation bound" is capped at gamma < log2 |YES| + 2 = O(2^sqrt(n)/sqrt(n)),
   below Theorem 29's count by a factor of about n^2. So it cannot reach the frontier
   even in principle.

## Step A. The reduction, with constants
Setting: C a gamma-almost-formula with s gates (AND, OR of fan-in 2, NOT) computing
f on N bits; g_1, ..., g_gamma its gates of fan-out > 1 in topological order; a*(x) in
{0,1}^gamma their values on x. The gates of C split into the principal formulas
P_1, ..., P_gamma (of the g_i) and Out (of the output); each non-shared gate lies in exactly
one of them (T 1252-1254 for the notion).
For a in {0,1}^gamma let P_i^a, Out^a be these formulas with every read of a shared gate g_j
replaced by the constant a_j. They are formulas (trees) on the inputs.
Claim 1. If a = a*(x) then P_i^a(x) = a_i for all i and Out^a(x) = f(x). If a != a*(x)
then P_i^a(x) != a_i for the first i with a_i != g_i(x). (Induction along the order: up to
that i all substituted constants are the true values.)
Lemma A. For b in {0,1} let F^(a,b)(x) = Out^a(x) if P_i^a(x) = a_i for all i, and b
otherwise. Then F^(a,b)(x) = f(x) when a*(x) = a, and = b otherwise. F^(a,b) is a De
Morgan formula with at most s + 2 gamma + 2 gates and at most s + gamma + 2 leaves (the
original binary gates, gamma ANDs for the checks, one gate to combine with Out, NOTs for
the comparisons). For every distribution D on inputs there are a, b with
    Pr_D[F^(a,b)(x) = f(x)] >= 1/2 + 2^(-gamma-1).
Proof of the probability: let w_a = Pr_D[a*(x) = a]; some a has w_a >= 2^(-gamma). For
that a, Pr[F^(a,0) = f] + Pr[F^(a,1) = f] = 2 w_a + (1 - w_a) = 1 + w_a. No balance of f
under D is needed. This is the argument sketched at T 1258-1267, made exact.
(Tighter, per review: no averaging over b is needed, and the count is s + gamma + O(1):
fix the most likely pattern a* and output the best constant off its set. The bound holds
for every D; it contradicts a correlation bound only if D's bias is below 2^(-gamma-1).)
Lemma A'. f(x) = OR over a of [ AND_i (P_i^a(x) = a_i) AND Out^a(x) ], exactly; so
    f in gamma-Almost-Formula[s]  ==>  f has a De Morgan formula with at most
    2^gamma (s + 2 gamma + 2) gates.                                        (one-way)
Consequences (contrapositives, one-way):
 (A)  if under some D every formula with at most L leaves agrees with f with probability
      below 1/2 + 2^(-gamma-1), then f is not in gamma-Almost-Formula[L - gamma - 2];
 (A') if f has no formula with B gates, then f is not in gamma-Almost-Formula[s] whenever
      2^gamma (s + 2 gamma + 2) <= B.

## Step B. The correlation bound that the restriction argument gives
The argument [cited, R 1342-1367 for the pattern; Theorem 3.2 at R 803-812]: a
pseudorandom restriction rho with star probability p; E[L(F|rho)] <= (p^2 L(F) +
p sqrt(L(F))) N^(C/log log N); with probability > 2/3 at least pN/2 stars.
Natural distribution D_p [by hand]: draw rho; with probability 1/2 output the canonical
completion (stars filled by the fixed rule that makes the string easy: YES), with
probability 1/2 fill the stars with uniform bits (a NO instance except with probability
eta, as soon as the number of stars exceeds the NO threshold times a logarithm; this
forces p >= sigma polylog(N) / N).
For a formula F with L leaves, with delta = Pr_rho[F|rho is not constant]:
    Pr_(D_p)[F correct] <= 1/2 + delta/2 + eta/2,
    delta <= E[L(F|rho)] <= (p^2 L + p sqrt(L)) N^(C/log log N).
Exact arithmetic at p = 20 sigma / N (the choice at R 1345):
    p^2 L = 400 sigma^2 L / N^2,      p sqrt(L) = 20 sigma sqrt(L) / N.
 - At L = N^1.01:  p sqrt(L) = 20 sigma N^(-0.495), p^2 L = 400 sigma^2 N^(-0.99); so
   delta <= 20 sigma N^(-0.495 + C/log log N) (1 + o(1)): advantage at most about
   10 sigma N^(-0.495 + o(1)).
 - In general at L = N^(2 - 2 theta): delta <= about 20 sigma N^(-theta + o(1)).
 - At the largest size the argument handles, L = N^(2 - K/log log N)/sigma^2, delta is only
   N^(-Theta(1/log log N)): not even polynomially small.
And the advantage under D_p cannot be made superpolynomially small by ANY analysis: the
one-leaf formula "NOT x_i" is correct with probability 3/4 when rho(i) is a star (the
canonical completion has a fixed bit there, the random one a uniform bit), so its
advantage is about p/4 >= 5 sigma / N. Every distribution of the form "restriction, then
easy or random completion" has this feature, with advantage at least about p.

## Step C. What follows, and the comparison
(C1) Baseline from Lemma A' and the worst-case formula bound. With the bound of C4,
     "not in De Morgan Formula[N^1.99]" (T 209) read as B = N^1.99 gates:
       MCSP[2^(n^(1/2))/10n, 2^(n^(1/2))] is not in gamma-Almost-Formula[N^a] whenever
       gamma <= (1.99 - a) log2 N - 1   (for large N; a < 1.99).
     At a = 1.01:  gamma <= 0.98 log2 N - 1.
     (With the sharper n^(2 - K/log log n)/sigma of Chen-Jin-Williams: gamma <=
     (0.99 - o(1)) log2 N - log2 sigma.)
(C2) Correlation route, Lemma A with Step B, at size N^1.01: need
     2^(-gamma-1) > 10 sigma N^(-0.495+o(1)), i.e. gamma < (0.495 - o(1)) log2 N - log2 sigma.
     This is WEAKER than (C1). So the correlation route with expectation-level shrinkage
     adds nothing over unfolding the shared gates.
(C3) The cap for restriction-type distributions: advantage at least about sigma/N exists,
     so this route can never give more than gamma = log2(N / sigma) + O(1).
(C4) Needed for Theorem 29's circuits: gamma about 2 n^1.5 2^sqrt(n) shared gates at size
     N^1.01 (LIT Section 2). Achieved: gamma = Theta(log N) = Theta(n). The gap is
     between advantage 1/poly(N) and advantage 2^(-2 n^1.5 2^sqrt(n)).
     (The review derived Step B independently: advantage <= N^(a/2 - 1 + o(1)) at size
     N^a, the p sqrt(L) term binding; gamma <= (1 - a/2 - o(1)) log2 N, about 0.49 log2 N at
     a = 1.01. The baseline (C1) is better.)
(C5) Nechiporuk. For MCSP itself the method is not known to apply at all: Hirahara-
     Santhanam say that "the method of random restrictions, the Neciporuk technique and
     the polynomial method do not appear to be directly applicable" (H 180-182). For a
     function where it does apply, shared gates are handled no better than by Lemma A':
     any formula bound B transfers to gamma <= log2(B/s) - O(1), and a direct count would
     have to guess the gamma gate values on a block of about log N variables, which leaves
     nothing once gamma exceeds the block size. So again gamma = O(log N).
(C6) Check against parity [cited, T 1255-1272]: Theorem 30 reaches gamma = n^eps because the
     correlation of formulas with parity is exponentially small (approximate degree).
     Lemma A' would give only gamma <= log2 n there. So everything beyond O(log N) shared
     gates comes from an exponentially small correlation bound, and for MCSP none is
     known to me.

## 3. The failing step, named
To reach N^o(1) shared gates by Lemma A one needs a distribution D on MCSP instances and a
bound: every formula of size N^1.01 has advantage below 2^(-gamma-1) with gamma =
2^(c sqrt(log N)), i.e. superpolynomially small advantage. The known MCSP argument fails
at "F restricted by rho is constant with high probability": the probability of
non-constancy is at least about p for trivial reasons, and the completion-based
distribution lets a single variable gain advantage p. A different distribution is needed
in which no small formula has even 1/poly advantage; the natural candidate is
"output of a generator with small circuits" against "uniform", for which the advantage is
the generator's error against formulas of size N^1.01. [mem, not read] Known generators
against formulas (Impagliazzo-Meka-Zuckerman) have seed length about L^(1/3+o(1)) for
size L, which would make the YES instances have circuit size about N^(1/3), not N^o(1):
that is MCSP with a much larger size parameter than frontier C's. Step D is DROPPED after
the review: it would need k-wise independent YES completions with seeds no longer than
the YES size, and it is capped by Section 5 in any case.

## 5. A cap on the whole route (found by the review; verified by hand by me)
Claim. Let YES be the set of YES instances (truth tables with circuits of size at most
sigma) and let D be any distribution on YES and NO instances. If every formula with at
most N + 1 leaves agrees with the problem with probability below 1/2 + 2^(-gamma-1) under
D, then gamma < log2 |YES| + 2.
Proof. Let mu = D(YES). The constant formulas agree with probability mu and 1 - mu, so the
hypothesis forces |mu - 1/2| < 2^(-gamma-1). Let y* be the most likely YES instance:
D(y*) >= mu/|YES|. The formula [x = y*] (an AND of N literals) is correct on y* and on all
NO instances: agreement 1 - mu + D(y*) >= 1/2 - 2^(-gamma-1) + (1/2 - 2^(-gamma-1))/|YES|.
The hypothesis then gives (1/2 - 2^(-gamma-1))/|YES| < 2^(-gamma), hence 2^gamma < 2|YES|/(1 -
2^(-gamma)) <= 4|YES| for gamma >= 1. QED. (Balance of D is not assumed; it is forced.)
Consequence. Lemma A needs exactly such a correlation bound at size at least N. So
"Lemma A plus ANY step B" gives at most gamma < log2 |YES| + 2. Here |YES| <= 2^O(sigma log
sigma) with sigma = 2^sqrt(n)/10n, so the cap is O(2^sqrt(n)/sqrt(n)). Theorem 29's circuits
have about 2 n^1.5 2^sqrt(n) shared gates (LIT Section 2): above the cap by a factor of
order n^2, for every choice of the constants. So this route cannot prove the hypothesis
of Theorem 29, whatever correlation bound is found. (Scope: this is about the route
through Lemma A, and about the circuits of Theorem 29; a magnification construction with
fewer shared gates, or an almost-formula argument not passing through formulas with
small advantage, is not covered.)
A second, independent reason [cited + per review]: Theorem 46 / Theorem 59 of CHOPRS.
Lemma A turns the oracle almost-formulas of C1_O into formulas with bottom oracles of
small fan-in, against which the known formula arguments still hold; so no argument of
that kind can separate MCSP from them.

## 4. What is new and what is not
Lemma A is the paper's sketch made exact (the 2^(-gamma-1) and the size count are mine;
they may well be in the literature). Lemma A' and the O(log N) baseline are elementary
and presumably folklore; I did not find them stated, and did not search beyond stage 1.
Nothing here approaches the threshold.

## Limits
One AI reader; no review yet. The NO-instance probability eta and the exact gap
parameters of MCSP under D_p were not worked out (they do not affect the comparison).
"Formula[N^1.99]" is read as a bound on gates up to a constant; leaves against gates
changes gamma by O(1). Step D dropped.
