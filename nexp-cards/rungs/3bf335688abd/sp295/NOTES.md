# 295: what the literature gives for card 3bf335688abd outside P

Read 2026-12-14 from the PDFs (ECCC), converted with pdftotext. Quotes are as printed; superscripts that the
text conversion flattened are written with ^ and the line numbers refer to the .txt files in papers/.

## The three papers
1. Chen, Lyu, Williams, "Almost-Everywhere Circuit Lower Bounds from Non-Trivial Derandomization",
   ECCC TR20-150 (papers/tr20-150/, lines 131-166).
   - Definition (line 136): "We say that a function f : {0, 1}^n → {0, 1} cannot be (1/2 + ε)-approximated by
     circuits of type C, if every circuit from C computes f correctly on less than (1/2 + ε)2^n of the n-bit
     inputs."
   - "Corollary 1.3. For every d, m ∈ N, there is an ε = ε_{d,m} and a language L ∈ E^NP such that L_n cannot be
     (1/2 + 2^{−n^ε})-approximated by AC0_d[m] ◦ THR circuits of 2^{n^ε} size, for every sufficiently large n."
   - "Theorem 1.8. For all δ > 0, there is a language L : {0, 1}^* → {0, 1} in E^NP such that L_n cannot be
     (1/2 + 2^{−n^{Ω(1)}})-approximated by n^{1/2−δ} degree F2-polynomials, for every sufficiently large n."
2. Chen, Ren, "Strong Average-Case Circuit Lower Bounds from Non-trivial Derandomization", ECCC TR20-010
   (copy in side-project118_workdir/paper-tr20-010/, lines 192-196 and 832-840).
   - "Theorem 1.5. For every constant k ≥ 1, NQP cannot be (1/2 + 2^{−log^k n})-approximated by ACC0 ◦ THR
     circuits of size 2^{log^k n}. Consequently, NQP cannot be computed by MAJ ◦ ACC0 ◦ THR circuits of size
     2^{log^k n} (in the worst-case), for all k ≥ 1. The same holds for (N∩coN)QP/1 in place of NQP."
   - Notation (2.1.2): "We say a language L can be γ(n)-approximated by C, if there is a circuit family
     {C_n} ∈ C such that C_n γ(n)-approximates L_n for all sufficiently large n."
     So "cannot be approximated" there is a statement about infinitely many n, not all large n.
3. Chen, Lyu, "Inverse-Exponential Correlation Bounds and Extremely Rigid Matrices from a New Derandomized
   XOR Lemma", ECCC TR21-003 (papers/tr21-003/, lines 231-262).
   - "Theorem 1.1. There is a function f ∈ E^NP which, for every sufficiently large n and for any
     d ≤ o(n/ log n)^{1/2}, it holds that corr(f_n, d) ≤ 2^{−d}."
   - "Theorem 1.3. For every β ∈ (0, 1), there is an E^NP function f such that, for every sufficiently large n,
     it holds that corr(f, n^β / log n) ≤ exp(−Ω(n^{(2/3)(1−β)}))."
   - Both are about F2-polynomials only (corr(f, d) is the correlation with degree-d F2-polynomials). The paper
     has no statement about mod 3, mod 6 or ACC0 beyond citing [CR20] and [CLW20]. So TR21-003 does not give
     the card's mixed statement; TR20-150 does.
   - Its summary of Chen-Ren (line 218): "In [CR20], a (1/2 + 2^{−polylog(n)})-inapproximability bound for NQP
     against ACC0 was proved".
   The title in the assignment, "Average-case hardness of NP from exponential worst-case hardness", is a
   different paper and was not read.

## The reduction (by hand; elementary)
Tests: chi = (-1)^P w^Q, P over F2 and Q over F3 of degree <= d. With z a primitive 6th root of unity,
chi = z^R for R = 3P + 2Q over Z6, of degree <= d (CRT; side project 281).
1. chi = sum_{a in Z6} z^a 1[R = a], so |E (-1)^H chi| <= sum_a |E (-1)^H 1[R = a]|.
2. For a Boolean g, g = (1 - (-1)^g)/2, so E (-1)^H g = (1/2) E (-1)^H - (1/2) E (-1)^(H xor g).
   If H agrees with each of 0, 1, g, not g on fewer than (1/2 + delta) 2^n inputs, both terms are at most
   2 delta in absolute value, so |E (-1)^H g| <= 2 delta and |E (-1)^H chi| <= 12 delta.
3. Circuit for g = 1[R = a]: write R = sum_S c_S prod_{i in S} x_i with c_S in {0..5}. A MOD6 gate (1 iff
   the number of ones is not divisible by 6) fed with c_S copies of AND_S for every S, and 6 - a constant
   ones, outputs 1[R != a]; a NOT on top gives g. Each AND_S is a threshold gate. So g is in AC0_3[6] ◦ THR
   with at most 5 C(n, <= d) + 6 gates below the MOD6 gate. For d = log^2 n this is 2^(O(log^3 n)) wires,
   below 2^(n^eps) for large n, and below 2^(log^k n) for k = 4.
4. With Corollary 1.3 of TR20-150 (d = 3, m = 6): there is L in E^NP and eps > 0 such that for every
   sufficiently large n and every test of degree up to log^2 n (indeed up to n^eps / log^2 n),
   |correlation of L_n with (-1)^P w^Q| <= 12 * 2^(-n^eps).
   With Theorem 1.5 of TR20-010 (k = 4): an NQP language with correlation <= 12 * 2^(-log^4 n) at
   infinitely many n.

## Answer to the assignment's questions
- E^NP in place of P: yes, outright, for all large n, with bound 12 * 2^(-n^eps). Source: TR20-150 Cor. 1.3.
  This is even the exp(-n^c) form the card's note asks about.
- NQP in place of P: yes at infinitely many n, with bound 12 * 2^(-log^4 n). Source: TR20-010 Thm 1.5.
  (This is what the 281 finding cited; it holds as stated there, including "infinitely many n".)
- TR21-003: no; binary polynomials only.
- What stays open is polynomial time for the mixed test with both degrees above log n. Whether that is
  "the known barrier": for a P function the card's bound would put it outside quasi-polynomial
  MAJ ◦ MOD6 ◦ AND_(log^2 n) (281, item 2). I have not found that stated as open in these three papers;
  TR20-010 presents its MAJ ◦ ACC0 ◦ THR bound for NQP as new (worst case). The pure binary barrier quoted in
  TR21-003 (Open Problems 1 and 2, for NP) is NOT the right one to cite: the card's thread relies on a 2026
  paper (CHLLTV) for binary and for ternary tests alone, which I did not read here.
