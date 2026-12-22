# SP417 stage 4: Li-Zhong, "Short Point Lists for CNFs and Stronger Constant-Depth Circuit Hardness"

2026-12-22 11:34:03 UTC, Fable (AI model); not reviewed. Text: papers/2610.27127.txt (arXiv v1, 19 Oct 2026, cs.CC;
unrefereed). Reading material, not a premise.
Second version after an Opus review (first: STAGE4-li-zhong-v1.md). "Checked" below means:
checked by hand (Fable, unreviewed at the time of writing); no gap found; not confirmed.
VERDICT SO FAR: the paper's new ingredient (Theorem 2.1) and the transfer lemmas are checked
by hand, no gap found; the parameter arithmetic of the worst-case theorem for inverse trace is
consistent; the character-sum moment bound, the switching/depth-reduction parameters and
the correlation theorem are NOT read. So: no gap found; the main theorem is not confirmed.

## The claim
Theorem 1.1: depth-d AND/OR circuits need size 2^(Omega_d((n log n)^(1/(d-1)))) for three explicit
polynomial-time functions (padded inverse trace over GF(2^N); the Goldreich-Tal trilinear
function; the polynomial evaluator of OpenAI 2026). Prior: Hastad 2^(Omega(n^(1/(d-1)))); OpenAI 2026;
and the prior best, Chukhin 2026: (n log n / log log n)^(1/(d-1)) in the exponent, from width
b = log n / log log n [per review; the paper's abstract states the same bound]. So the margin
of this paper over prior work is only a factor (log log n)^(1/(d-1)) in the exponent. OpenAI
2026 and Chukhin 2026 are unrefereed as far as I know and not read here.

## Checked by hand (no gap found; not confirmed)
1. Theorem 2.1 (point-list partition): every width-b CNF on m variables is a disjoint union of
   at most 2^(eps_C m) sets cl_b(A_i), each A_i a list of at most L = 2^(Cb) b ln(2m+1) + 1 satisfying
   assignments, where cl_b(A) = the points all of whose patterns on at most b coordinates occur
   in A. Proof steps checked: the splitting process keeps width-b CNFs; a true branch
   shrinks log|S| by more than Cb, so at most m/(Cb) of them and a fingerprint of at most m/C
   fixed coordinates; distinct leaves have distinct fingerprints (at the first divergence
   the false-branch leaf has no point extending the pattern); leaf count at most
   sum over j <= m/C of 2^j C(m,j) <= 2^(m/C + m h2(1/C)); at a leaf every occurring pattern has
   probability >= 2^(-Cb), so L random points cover all (2m+1)^b patterns with positive
   probability; and J = cl_b(A) exactly, because a point outside J falsifies a width-b clause
   of J and that pattern is in no point of J. No gap. eps_512 = 0.0224 < 1/32. [by hand]
   One slip in the paper [per review; I had seen the mismatch and passed over it, so my check
   was not airtight]: with L = ceil(2^(Cb) b ln(2m+1)) + 1 the failure probability is bounded by
   e^(-2^(-Cb)) < 1, not by the printed e^(-1). The conclusion (a covering list exists) holds.
2. Lemma 3.1 (expected mass under a p-restriction is at most 1 when
   sum over j > b of C(k,j) (2p/(1-p))^j <= 1; attributed to Chukhin, proof included): the
   identity H_i = H_(i-1) - v_D H_(i-1) on a wide clause, the charging of each wide restriction
   to the restriction falsifying D (probability ratio (2p/(1-p))^j), and the saving there
   (mass zero) are correct. No gap. Lemma 3.2 follows directly. [by hand]
3. Lemma 6.1 (covering by monochromatic CNFs): delta <= 1/4 + S^(A_d) E kappa_k(g_phi), given the
   depth-reduction statement it quotes. No gap, given that statement. [by hand]
4. Parameters for inverse trace (Section 6): with l = log S = c (N log N)^(1/(d-1)), k = Theta(l),
   q = l^(-(d-3)), b = log N / (8192 (d-1)), p = b/(64k): m = N q p = Theta(c^(-(d-2)) (N log N)^(1/(d-1))),
   m / l = Theta(c^(-(d-1))), L <= N^(1/(16(d-1))) polylog, m L = o(N). ARITHMETIC CORRECT. The
   log factor comes from taking width b = Theta(log N) instead of constant, which Theorem 2.1
   makes affordable: the union bound is over 2^(mL) point-list tests, not over all CNFs.
5. Proposition 4.3's use of Theorem 2.1 (correlation with a CNF at most R times the bound
   for one list test, R <= 2^(v/32)) is correct given its Lemma 4.2.

## Not checked
Lemma 4.1 and 4.2 (additive character sums for products of shifts of the inverse map; even
moments under translation); the depth-reduction statement quoted from Chukhin (Lemma 2.3
there) and Appendix A; Section 5 and Appendix B (the correlation Theorem 1.2); Appendix D
(the trilinear function and the evaluator); Section 7 (upper bounds). Imports I have not
read: Chukhin 2026, OpenAI 2026, Goldreich-Tal 2018.

## Relevance to our files
Constant-depth AND/OR lower bounds above the parity curve by a log factor in the exponent;
it does not touch threshold circuits or the wire questions. Cite as "claimed (unrefereed);
decomposition theorem and transfer lemma checked by hand, no gap found, not confirmed; the
rest unread; margin over Chukhin is (log log n)^(1/(d-1)) in the exponent".
