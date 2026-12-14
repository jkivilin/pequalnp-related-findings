# 296: reading audit of Ren-Williams, ECCC TR26-118, against our MA prediction cards

Read 2026-12-14: the whole paper (papers/tr26-118/tr26-118.txt, 1,410 lines, from the ECCC PDF by
pdftotext; this copy prints cross-references as "??"), the cards c5426dc2713a and c635b83bd49b with their
threads, f2ea1032880c, and our earlier notes in nexp-cards/rungs/. Quotes are as printed; superscripts
flattened by the conversion are written with ^. The analysis is by hand.

## 1. The exact statement
- Title: "Near-Maximum Circuit Lower Bounds for Exponential Time with Merlin-Arthur Queries", Hanlin Ren and
  Ryan Williams, July 10, 2026. (The assignment's title is the abstract's first claim, not the title.)
- "Theorem 1.1 (Main Result). There is a function in E^prMA/1 that requires circuits of Ω(2^n/n) size."
- "Corollary 4.6. The following "near-maximum" complexity lower bounds hold for smart-E^prMA/1:
  1. smart-E^prMA/1 ⊄ SIZE[2^n/n]." (items 2, 3: average-case and against TIME[2^kn]/(2^n - α(n)).)
- The hardness holds on infinitely many input lengths, not all: "Theorem 4.3. There is an infinitely-often
  smart-FP^prMA/1 algorithm A solving AVOID. In particular, there are infinitely many input lengths
  {n_i = 2^k_i} such that A(1^n_i) outputs a string y ∈ {0,1}^2n_i \ Range(G_n_i), and for every input length
  n = 2^k, A(1^n) never makes any query outside the prMA promise."
- prMA as used (Definition 2.1): completeness 1, soundness 1/2, |w|, |r| <= poly(|x|).
- The one advice bit says which of two algorithms to run at this length (proof of Theorem 4.3).
- Section 1: "there is a relativizing proof of a half-exponential circuit complexity lower bound" for E^prMA,
  and (Section 5) "non-relativizing techniques such as the PCP theorem are crucial to our proofs."

## 2. Every use of the oracle
The final algorithm A(1^n, α) is A_0 or A_1 by the advice bit; Theorem 4.5 wraps it in A_Korten.
U1. NP queries, branch A_0: "A_0 simulates BF_i using queries to SAT" (i >= i*, where BF_i runs in poly(n_i)
    time with r_i = O(n_i) rounds of NP queries of witness length n_i). Plain SAT queries; both answers used.
U2. NP queries in Lemma 4.4: "There is an FP^NP algorithm A_Korten" turning the hard truth table into a
    solution of AVOID for general circuits (Theorem 4.5). Plain SAT queries; both answers used.
U3. Prefix search, branch A_1 = Recon (Theorem 4.1): r'(n) = O(r(n) log t(n)) ADAPTIVE prMA queries q_pfx:
    "Merlin provides a circuit C ... of size at most k'(n). Arthur samples randomness z ← O(log t(n)) (for
    the PCP verifier) and z_Corr ← {0,1}^polylog(t(n)) (for the Low-Degree Self-Corrector). If V^C(x, z)
    rejects then Arthur rejects. Otherwise ... Arthur accepts if and only if pfx ◦ 1 is a prefix of
    pfx~(Π_C)". "If q_pfx accepts, then we let pfx ← pfx ◦ 1; otherwise we let pfx ← pfx ◦ 0."
    The string found is the first r' bits of the lexicographically largest history, which are the numbers
    y_1..y_r of accepted NP queries in each round of the simulated machine (Lemma 3.2): a census.
    Both answers are used; a NO answer certifies "no succinct sound proof has a larger prefix".
U4. Output bit: one more query q_pfx,i, "the same query as q_pfx except that Arthur additionally rejects if
    the i-th bit ... is 0". "If q_pfx,i accepts, then Recon_f(x, i) outputs 1; otherwise ... outputs 0."
Where randomness is needed: Arthur checks a proof of length poly(T_i) given by a circuit of size
poly(n_{i+1}), with O(log T_i) + polylog(T_i) coins, in time poly(n_{i+1}, log T_i). T_i is superpolynomial
in the instance size below level i*, so the coins cannot be enumerated in the allowed time.
The paper's own account of its gap (Section 5): "A significant bottleneck in our proof is the highly adaptive
search-to-decision reduction for SAT". Under "an FP^NP_tt algorithm for searchSAT" Theorem 5.1 gives
"smart-E^prMA[2^εn]/1 ⊄ SIZE[2^n/(2n)] and (MA_E ∩ coMA_E)/2^εn ⊄ SIZE[2^n/(2n)]", because "only the last
prMA query depends on i. Hence, we can simply hardwire the answers of all other queries as an advice string".

## 3. Can our prediction primitives replace the oracle?
The primitives. c5426dc2713a / f2ea1032880c: for a paired MA language (exactly one of two inputs is YES) an
NE test with a common tag of at most n bits; a tag never predicts wrongly (eventually), and at infinitely
many lengths some tag predicts. c635b83bd49b: the same without a tag when, for fixed input and message,
the predicate on the coins has polynomial-size ACC circuits of fixed depth and modulus.
- U1, U2: no, and they are not about MA at all. These are SAT queries whose NO answers are used. A
  prediction rule for MA pairs says nothing about them. In the paper they are counted by the census.
- U3: no. (a) A query q_pfx has no partner: its NO side is a coMA statement, and the query for pfx ◦ 0 is not
  the complement (a sound proof with a smaller prefix may exist), so there is no pair with exactly one YES.
  (b) The search is adaptive with r' rounds; the answers form the census string of r' = O(n_i log T_i) bits
  for an instance of size n_i, i.e. poly(2^m) bits at input length m = log n_i. A tag of m (or m^2) bits
  cannot hold it; even under Theorem 5.1's assumption it has 2^εm bits. (c) A census that is too small
  makes wrong outputs pass, so as a tag it would lie; the cards demand that no tag lies.
- U4: this is the one place where the format matches. With the exact census, q_pfx,i and its twin with
  the bit flipped form a pair with exactly one YES, both sides MA. This is what Theorem 5.1 uses for
  MA_E ∩ coMA_E. A paired predictor would handle it, but only given the census.
- c635b83bd49b on U3/U4: no. After fixing Merlin's circuit C, Arthur's predicate evaluates C at points
  computed from the coins (PCP queries and self-correction). C is an arbitrary circuit of size k', so the
  predicate is not in ACC of fixed depth unless the history itself has small ACC circuits.

## 4. Verdict
The cards ask for more than the published near-miss needs; they do not match its gap.
- The paper never predicts or derandomizes MA. Its oracle supplies (i) NO answers to NP-type questions,
  which is where the census comes from, and (ii) MA verification of exponentially long proofs. Its stated
  gap to prMA_E is the number of adaptive rounds (search to decision for SAT), and even its conditional
  Theorem 5.1 keeps 2^εn bits of advice for the census.
- Our cards ask for an NE predictor of arbitrary paired MA languages with a short tag that never lies. By
  f2ea1032880c (the author's claim, not checked here) that is equivalent to NEXP ⊄ P/poly itself. Nothing in
  the paper yields such a predictor, and the paper's proof would not need one.
- What the two share: certifying that a census is maximal. The paper does it with oracle NO answers; our
  front statement keeps the census as advice with the caveat that a census that is too small lets easy
  tables pass (nexp-front README); the cards forbid lying tags. For a superpolynomial bound for NEXP by this
  route the missing piece is therefore a short self-certifying census, not MA prediction.
- Small positive point: U4 shows that with an exact census the remaining MA work is a single paired
  instance per output bit. A census-tagged form of the paired predictor (tag = census, required to be
  sound only for the true census) is exactly what Theorem 5.1's MA_E ∩ coMA_E step uses.

## Not checked
The paper's proofs (I read them, I did not verify them); the claim in f2ea1032880c; anything about the
FOCS version. The revision on ECCC ("Fix broken links in the pdf") was not compared.
