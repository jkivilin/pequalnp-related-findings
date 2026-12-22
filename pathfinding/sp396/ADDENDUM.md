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
