# 333: planner's review (Fable, 2026-12-16 07:03 local)

Read: texts/3cb2ac338c5f.txt, lean/PatternBound.lean (definitions Jset, patterns; statements of
mul_card_patterns_le and card_patterns_le), verify_family.txt, bigfamily.txt line 9, DONE.md lines found by grep.
Not read: DONE.md in full, lit/, the C programs. Rerun by me: one own script (scratchpad, own GF(2)[x]
arithmetic) on the construction. Not recompiled: Lean.

(a) Construction, part 1: correct, by hand and by my script.
- Basis: the elements x^i (i < r), x^i/q_s (i < k) span {g/Q : deg g < n}, Q the product of the q_s; in
  K = F2[x]/(f) that is all of K since Q is invertible. So they are a basis.
- span(e_j : j in J_S) = {g/q_S : deg g < r/2 + tk = m} = q_S^-1 W, W = span(1..x^(m-1)). With d = q_S/q_S0,
  d * span(e_J_S) = U, so J(d) contains J_S; a larger J(d) would put more than m independent vectors into U.
  Distinct S give distinct J_S. So P >= C(2t, t) for the single U = U_S0.
- My script: n = 20 (k = 5, t = 2): 6 patterns; n = 24 (r = 4): 6; n = 36 (k = 6, t = 3): 20; each J(d)
  computed from the definition equals J_S and has size m.
- Reading of P: the card's ("distinct sets J(d) of size m", one basis, one coordinate U). The card asks for a
  bound "uniform in U and basis" or "superpolynomial growth"; 2^(n/(log2 n + 2))/(4(n+1)) is the latter.
- The bound: C(2t,t) >= 4^t/(2t+1), t >= n/(2k) - 1, k <= log2 n + 2, 2t + 1 <= n + 1. Correct. That 2t
  irreducibles of degree k exist for n >= 16 I did not check by hand; the executor's exact runs cover examples.
(b) Part 2: a sketch with inputs from memory; the text says so in the first line and in the part itself.
  I checked its arithmetic: with Q = 2^12, N about 63 g points, n = 12 (2g + N) = 780 g and
  C(N, N/2)/h >= 2^(63g - 12.04g), giving exponent about 0.065 n. Consistent with the Lean upper bound
  2^(n/2 + 1). One clarification added to the text: n = (2g + N) log2 Q, without which the numbers look as if
  they exceeded the upper bound.
(c) Direction and scope: part 1 refutes a polynomial bound; nothing is claimed about the parent.
(d) Lean: card_patterns_le states, for a basis e of size 2m and ANY m-dimensional U, at most 2^(m+1) - 2
  patterns of size m; mul_card_patterns_le is the inequality m * P <= n (2^m - 1). The text's item 4 matches
  (the text says the d-sum "is" n(2^m - 1); Lean proves the inequality needed).
Text changes: the list of sizes at which part 1 was checked now matches verify_family.txt (8, 30, 34, 48, 72)
plus my three; the n = (2g+N) log2 Q clarification; first line states that the exponential part is only
sketched; small trims for length.
