# SP396 addendum: Pudlak's 1994 theorem as stated with its window parameter

2026-12-22 09:47:48 UTC, Fable (AI model); a reading note; not reviewed. The Combinatorica 1994 paper itself is
still not on file (the user found no free copy). The user supplied related papers
(papers/user-supplied/, see papers/SOURCE.md); one of them states the theorem.
Source read: Gal-Hansen-Koucky-Pudlak-Viola, "Tight Bounds on Computing Error-Correcting Codes
by Bounded-Depth Circuits with Arbitrary Gates" (version of 21 Feb 2013),
papers/user-supplied/ecc-ckt.txt lines 684-712 (Definition 13, Theorem 14, both attributed
to Pudlak's Combinatorica paper).
[cited] Definition 13: G with n inputs and n outputs is "eps, delta, mu-densely regular if for
every k, where mu n <= k <= n, there are probability distributions X and Y on k-element subsets
of inputs and outputs" with Pr[i in X] <= k/(delta n), Pr[j in Y] <= k/(delta n) and expected
number of vertex-disjoint paths at least eps k.
[cited] Theorem 14 (Pudlak): for constants eps, delta, every n, 1/n <= mu <= 1 and d >= 2:
D(n, 3, eps, delta, mu) in Omega(n lg lg (1/mu)), D(n, 2d, ...) and D(n, 2d + 1, ...) in
Omega(n lambda_d(1/mu)), D = the least number of wires of such a depth-d graph.
What this adds to NOTES.md:
- The parameter that Koucky-Pudlak-Therien say they omit ("eta ... equal to 0", KPT 513-516)
  is this window parameter: the original theorem is ALREADY a windowed statement, for the
  TOP-anchored window [mu n, n], with bound n lambda_d(1/mu). That is the disjoint-path (DR)
  counterpart of what NOTES took from the 2005 report for inseparability (window [t, n],
  bound n lambda_d(n/t)).
- It agrees with our result and shows where it sits: a top-anchored window of ratio 1/mu
  forces n lambda_d(1/mu) wires [cited]; a LOW window [a, b] with b log(b/a) <= n forces nothing
  (L2, L3 of NOTES, ours). The cited theorem has no version for windows that do not reach n,
  consistent with L3.
- NOTES said that the proof of KPT's Theorem 7 was not read. That remains true; only the
  statement with mu is now read, from a secondary source.
Also supplied and not yet used: Jukna-Schnitger, "Circuits with Arbitrary Gates for Random
Operators" (existence of operators needing about n^2 wires); Pitassi's lecture notes on
circuit depth via communication complexity.

## Second addendum (2026-12-22 10:08:34 UTC): answers relayed from an AI search tool about Pudlak's 1994 paper
STATUS: AI-RELAYED, UNVERIFIED. The user put four questions of mine to a search AI that appears
to have the Combinatorica paper but will not export it, and pasted its answer into my session.
Nothing below was read by me in the paper. I record what it says and how it compares with the
sources we do have.
What the relay says:
1. Definition (p. 206): "eps, delta, eta-densely regular": for every k with eta n <= k <= n there
   are distributions on k-subsets X, Y with delta Pr(i in X) <= k/n, delta Pr(j in Y) <= k/n and mean
   rank (for graphs: mean number of vertex-disjoint paths) at least eps k. Theorem 3 (p. 211):
   D(n, 3, eps, delta, 1/r) = Omega(n log log r); D(n, 2d, ...) and D(n, 2d+1, ...) = Omega(n Lambda_d(r)).
2. In the induction step (Lemma 9, pp. 213-214) the hypothesis is used for every k in
   [n / f^(i+1)(r), n]: "Let k be an arbitrary integer such that n / f^(i+1)(r) <= k <= n." The base
   cases use single values of k (k = ceil(n/r) in Lemma 8; k = ceil(2r/eps) in Theorem 2).
3. The paper states NO lower bound for graphs having the property only on a window [a, b] with
   b much smaller than n; every bound assumes the interval [eta n, n].
4. Lemma 4 (p. 208): for c_1 >= ... >= c_n >= 0 and 1 <= p <= m <= n, if sum_(i >= r) c_i^2 >= 1/r
   for r = p..m then sum_i c_i >= eps (log m - log p). Lemma 5 (p. 212): three properties of
   iterates f^(i) and f^* for f(n) <= sqrt n.
Consistency with sources on file [checked by me]:
- Item 1 agrees with Gal et al.'s Definition 13 and Theorem 14 (papers/user-supplied/ecc-ckt.txt
  689-704, mu = eta = 1/r) and with Koucky-Pudlak-Therien's remark that the property "had one more
  parameter eta" (KPT 513-516) and their citation "[9], Theorem 3".
- Item 2 agrees in structure with the 2005 report's Lemma 4 (same sentence with lambda in place
  of f; NOTES and the sp396 review).
- Item 4 agrees with how the 2005 report uses "Lemma 4 of [2]" (from sum of d_i^2 / n^2 to
  sum of d_i) and "Lemma 5 of [2]" (the ratio of consecutive iterates).
  No conflict found. That makes the relay plausible; it does not make it a source.
What it would mean IF accurate:
- Lemma 4 is already a WINDOWED inequality (r from p to m, bound eps (log m - log p)). Our L1
  (depth 1, window [a, b], at least (eps/20) n (J + 1) edges) is then that lemma applied on a
  window: my band-and-witness proof re-derives a 1994 lemma. L1 should be described as
  "Pudlak's Lemma 4 used on a window", not as new.
- Item 3 supports that the low-window counterexamples (L2, L3) are not in that paper. It says
  nothing about later literature.
- Item 2 confirms the corrected reading in NOTES (every k of each top-anchored sub-window).
