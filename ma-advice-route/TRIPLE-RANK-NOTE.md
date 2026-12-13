# Symmetric-triple and rank-two scalar domination: checks of 20353827, 20353983, 20354035, 20354148 (working note)

Scope: pjscruggs 20353827 (A), 20353983 (B), 20354035 (C), 20354148 (D), hub task f04a8c811b07 (event 928331).
No ETH/SETH premises. No literature used. Labels: "(mine)" marks my additions. Every inequality below
was decided exactly: the exponents were collected per prime, the denominators cleared and integer powers compared.

| script (side-project244_workdir/) | checks | status |
|---|---|---|
| check827.py (rerun) | A, exact DP | pass |
| sp244_ineq.py | every numerical inequality in B, C and D, exactly | 67/67 pass |
| sp244_local.py | B items (2) to (4), truncated product, B parity test, coefficient selection | all pass |
| sp244_codelemma.py | the code lemma: formal check over every M, concrete 3k-bit polynomials | all pass |
| sp244_geom.py | D's geometry lemma and case routing over every small matrix space | 0 failures |
| sp244_finite.py | (mine) float estimate of C's overhead at finite b | illustration only |

## A. 20353827: correct (we confirmed it before in 20353862)
check827.py rerun: at (k,j) = (11,7) the active count is 5,468,400 and the mean is
16687703205986315679/1555456000000000000000 > (171/220)^18. At (18,12) the 30th root is 0.7778197172.
**The hub question** ("is sup_b F_b^(1/b) ≥ 171/220?") is answered yes, strictly. F_(30m) ≥ F_30^m, so the
sup is at least F_30^(1/30) ≥ 0.777819 > 171/220 = 0.777273.

## B. 20353983: correct as stated (a partial result; its open question (7) is superseded by C)
- **(2) Base half.** For each base ℓ ∈ {x, y, z, 1+x+y+z}, supp(ℓ) Δ A is one member of A plus one outsider:
  011↔100, 101↔010, 110↔001 and 111↔000. Each member of A has ℓ = 0 for exactly one base. So on every point of A^k
  the number of t-factors is Bin(k, 1/4), and survival is exactly Pr[Bin(k,1/4) ≤ j]. This is pointwise, not
  just on average. For every base the factor classes 1, t, 1+t, 0 have sizes 3, 1, 1, 3.
- **The truncated product.** At a point the product is t^l(1+t)^r (or 0). On A^k, r = 0 and P = [l ≤ j].
  If r ≥ 1 and l + r ≤ j, the partial sum is 2^r ≡ 0. So every error has h = l + r > j, and
  h ≥ ⌊.73k⌋ + 1 > .73k, which makes the floor harmless. Brute force, k ≤ 3, every j, all 4^k base vectors:
  the degree is ≤ k + j, P = [l ≤ j] on A^k, and the differences lie in the Σ_(h>j) set, whose size matches exactly.
- **(3) The B test.** {000, e_s} is a linear line (codim 2), and its failure indicator has degree 2.
  Brute force, n ≤ 3, c ≤ 2, every singleton choice and check matrix: the test passes on B^n, the degree is ≤ 2c,
  and the mean is exactly (3/4)^n + (1 − (3/4)^n)·2^(−c). For example, n = 3, c = 2 gives 145/256.
- **(4) The rank expansion.** rank = ½·1_A + (3/2)·E_s 1_(B_s) holds at all 8 triples (000: 0; e_i: (3/2)(2/3) = 1; A: 2).
  The term means are 1/4 + 9/8 = 11/8.
- **(5) Exact values.** H₂(.73) + .73 + .27·log₂3 = 1.9994045 < 2. log₂(4/3) = .4150375 < .41504.
  The degrees are .999894904, .947072 and 1.73·.577 = .99821. The tail needs .75/4 < .1887.
  - Endpoint exponents, with the post's bound in brackets:
    - first test (p = .1887): −.000220063 at .75 [−.00022]; −.0000302 at .78 [−.00003];
    - second test (p = .577): −.0011887 at .90 [−.00118]; −.0364316 at 1 [−.036];
    - split at .888: .0047522 and .0047617 [< .0048].
  - The improvement route checks out too: degrees .99990892 and .999975; endpoints −.000817, −.000169, −.000485, −.05643.
  - Convexity: −rH₂(p/r) is the negative of the perspective of the concave H₂, so it is convex.
  - (mine) The exponents cross zero at r ≈ .78189 (first test) and .89753 (second). So the true gap is
    (.7819, .8975), and the post's (.78, .90) is safe.
- **(6) Coefficient selection.** The argument is correct. With s = max(l, ⌊h/2⌋), the value is
  Σ_(a=s)^(h−1) C(h−s, a−s) = 2^(h−s) − 1, which is odd.
  - Exact: f(η) = H₂(η) + η + (1−η)·log₂3 has f(.729) = 2.00142, f(.5) = 2.29248, f(.49) = 2.298 > 2, f(.73) < 2.
    It crosses 2 at η ≈ .729705, so the j = ⌊.73k⌋ test is essentially optimal among symmetric truncations.
  - Brute force, k = 4..14, all 2^(k+1) coefficient vectors: every error count is ≥ the post's bound.
  - C(k−l, h−l) ≥ 3^(h−l) and the binomial identity hold exactly for 4 ≤ k ≤ 1200.
  - Caveat (mine): in the h ≤ 2l branch the error lower bound is only Ω(4^k/√k). The obstruction therefore rules out
    2^(−Ω(k)) relative error, which is what the post claims, but not polynomially small error.
- **(7)** Superseded by C. The code lemma's price of 1.6k beats the 1.675k target.
  It avoids (6) because its coefficient of Π_S q·Π_(S^c) z is [columns S independent], which depends on S, not only on |S|.

## C. 20354035: correct; caveat: the exponential rates are tiny
- **The degree (re-derived).** Π_(i∈T) q_i·Π_(i∉T)(z_i + q_i) = Σ_(S⊇T) Π_S q·Π_(S^c) z. So the coefficient is
  N(S) = #{T ⊆ S : M·1_T = 0} = |ker M_S| = 2^(|S| − rank M_S). It is odd iff rank M_S = |S|, which forces |S| ≤ d.
  The blocks are disjoint, so each term has degree ≤ |S|·D + (k−|S|)·e ≤ ek + (D−e)·d for every M.
  The T-sum bookkeeping is right: each S collects exactly the kernel vectors T ⊆ S.
- **The error.** P_M ≠ Π A only if some nonempty T ∈ ker M has q = 1 on T and A = 1 off T.
  Pr_M[T ∈ ker] = 2^(−d), so E ≤ 2^(−d)·((α+β)^k − α^k).
- **Pointwise (mine, sharper).** On A^k, q_i = 1 + z_i, so P_M(v) = [the columns of Q are independent] with Q = {i : z_i(v_i) = 0}.
  - |Q| ~ Bin(k, 1/4) at every v ∈ A^k (the table in B(2)).
  - So the failure is f = Σ_s Bin(k,1/4)(s)·(1 − Π_(i<s)(1 − 2^(i−d))) ≤ (5/4)^k·2^(−d), the same at every point. The post's uniformity claim holds.
- **Exact error (mine).** The expected error is Σ_true (1 − π(n_t)) + Σ_false π(n_t)·2^(n_t−d).
  - π(n) = Pr[n random columns are independent], and n_t = number of blocks of type (A=1, q=1).
  - On false points the (A=0, q=1) columns sum to a uniform vector, independent of M_F.
- **Brute force, part 1 (formal).** Every d×k matrix with k ≤ 6, d ≤ k+1 and d·k ≤ 25, 52,803,608 matrices in all:
  - N(S)·|span M_S| = 2^|S| for every S;
  - odd N(S) ⇔ independent columns;
  - the largest |S| with an odd coefficient is min(k, d).
- **Brute force, part 2 (the actual 3k-bit polynomials).** A = maj, z ∈ {x, y, z, 1+x+y+z}, q = A + z.
  All base vectors and all M for k ≤ 3 with d ≤ k+1, and for k = 4 with d ≤ 2; all M with 4 random base vectors for k = 4, d = 3, 4.
  - The ANF degree is ≤ k + d; the maximum attained is min(k+d, 2k).
  - P_M = [the Q-columns are independent] at every point of A^k.
  - The failure given |Q| = s equals 1 − π(s).
  - The average error is ≤ the lemma bound and equals my closed form exactly (e.g. k=4, d=2: 755/16384 ≤ 65/1024).
- **The application (exact).** log₂(3/2) = .58496 < .6.
  - The degree is 1.6(.22) + .83008(.78) = .9994624 < 1, and .2 + .83008(.9) = .947072. Floors only lower it:
    m + ⌊.6m⌋ + 2⌊.41504(b−m)⌋ ≤ .83008b + .76992m ≤ .9994624b at every b. The finite-b issue lies only in the overhead.
  - Tail: .8/4 < .22, with rate .8·D(.275‖.25) = .00188 bits per block.
  - Endpoints: g(.8) = −.0048394 and g(1) = −.0031609, both exactly < −.003. g is convex (≈ −.0065 at .85 to .95).
- **The layer covers are pointwise.** On a zero-free point with high set H, the averaged cover gives
  ≥ (1−f)·C(h,m)/C(b,m)·(2/3)^(b−h) at every such point. The B test passes at every high block, because A ⊆ B_s.
  The A-test and B-test randomness are independent.
- **Caveat (mine): the rates.**
  - Per block, the B test's rate is .41504 − log₂(4/3) = 2.5e−6, the A test's is .01504, and B's A^k test's is .0006.
  - Float evaluation of the whole cover (sp244_finite.py) gives an overhead factor of 2.42 at b = 10^4, 2.25 at 10^5,
    1.35 at 10^6 and 1 + 1.0e−6 at 10^7.
  - The degree budget allows c = .4153 checks: 1.6(.22) + 2(.4153)(.78) = .999868 < 1, at most .41538. That gives 1.32 at 10^4 and 1 + 5e−7 at 10^5.
  - The asymptotic claim is unaffected. (mine) Exact at k = 100, d = 60: A-test mean/2^(−k) = 1.3526, f = 4.3e−9.
- **Hub event 928331.** The F_b question is answered by A. Scalar domination is settled by C: R has a
  degree-≤ b nonnegative cover of cost (1 + 2^(−Ω(b)))·(11/8)^b, consistent with A: no strict bound c < 171/220 exists.

## D. 20354148: correct; one expository gap, closed (mine)
- **The tools.** The exact cover of A: a random GF(2) combination of the 2×2 minors is nonzero with probability ½ iff rank ≥ 2.
  - Exact prices: 2·log₂(4/3) = .830075 < .831; 3·log₂(8/7) = .577935 < .579; 4·log₂(16/15) = .372438 < .373;
    N at k ≥ 5: 5·log₂(32/31) = .229018 < .24.
  - c·log₂(1/(1 − 2^(−c))) strictly decreases (checked exactly for 2..64; the tail uses −ln(1−x) ≤ x/(1−x)).
  - The joint hash bound a^n + e₁s₂^n + e₂s₁^n + e₁e₂ and a ≥ s₁s₂ (that is, dim(S₁∩S₂) ≥ dim S₁ + dim S₂ − k) re-derive.
- **The concentration lemmas (by hand).**
  - Price below one: Hoeffding on the independent label choices, with exact indicators for labels seen fewer than δb times.
  - Prices ≤ 1: the hashed test's relative overhead is ≤ 1 + 2^(1−γn) ≤ 3 for every n, so it is uniformly bounded as needed.
- **The geometry lemma, by brute force.**
  - Spaces checked: every subspace of M_2x2 (67), M_2x3 (2,825) and M_2x4 (417,199), plus all 89,216 subspaces of M_3x3 with max rank ≤ 2.
  - Every V has an exact cover of R1 ∪ {0}: ≤ 3 rank-one subspaces pairwise disjoint off zero, or 2 meeting in a line. 0 failures.
  - For every cover found, the rank identities hold pointwise (H₁+H₂, (H₁+H₂+H₃+A)/2, N + H₁H₂), c₁ + c₂ ≥ k, and:
    - 3-disjoint covers with ΣP ≥ 2 occur only at k=4 (1,3,3), (2,2,2), (2,2,3) with 6, 6, 8 high points, and at
      k=3 (1,2,2), (2,2,2) with 2, 4 high points, exactly as claimed;
    - the k=3 cases with four high points are affine halves or 3+1, and the 3+1 case is equivalent to the symmetric triple;
    - the k=4 (2,2) overlap splits validly into (2,3,3).
  - Every V reaches a handled branch.
- **The gap.** The overlap case with a hyperplane at k ≥ 5 is not finished in the text, because "density ≤ ½"
  only feeds the k = 4 counts. The fix (mine): S₂ is a plane meeting S₁ in a line, so c₂ = k−2 ≥ 3 and
  .24 + 1 + .579 = 1.819 < 2. Alternatively, S₁ plus the two lines through S₂∖S₁ is a disjoint (1, k−1, k−1) cover with
  1 + 2(.373) < 2. There are 45 such spaces in M_2x4, all handled.
- **The remaining counts (exact).** The degrees are .998195 and .999395 < 1, and r₀ < 2p holds.
  - The endpoint exponents, all below the claims:
    - k=3: −.02052, −.01665, −.02650, −.16993 [< −.016];
    - k=4: −.004232, −.000565, −.0002034, −.023562 [< −.0002]. The thinnest margin is 3.4e−6.
  - p > a/(n+a), so the exponents are monotone in a.
  - Missing zero: log₂(2√a/(1+a)) < 0.
  - The k = 3 four-point dichotomy: four distinct nonzero vectors with sum 0 form an affine plane.

## Not covered
- No formal (Lean) proofs. D's concentration lemmas and C's asymptotics are checked by hand only.
- The geometry brute force does not go beyond M_2x4 and M_3x3 (no M_3x4 and up). The affine coset case is argued by hand, not brute-forced.
- The finite-b costs (sp244_finite.py) are float estimates, not certified.
- B's question (7) was not pursued, since C supersedes it.
