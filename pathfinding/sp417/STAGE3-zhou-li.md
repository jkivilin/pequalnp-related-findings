# SP417 stage 3: Zhou-Li, "ScaleShift: Base-Two Wire Lower Bounds for Threshold Circuits"

2026-12-22 11:32:36 UTC, Fable (AI model); not reviewed. Text: papers/2612.00239.txt (arXiv v3, 14 Dec 2026, 49 pages,
listed under cs.AI; unrefereed). Reading material, not a premise.
VERDICT SO FAR: no gap found in the parts read; the main chain is plausible and internally
consistent; NOT confirmed (constants and the induction are unread). One import is itself an
unrefereed preprint, but the base-2 claim does not depend on it (item 2).
Second version after an Opus review (first: STAGE3-zhou-li-v1.md). "Valid" below means: checked
by hand (Fable, unreviewed at the time of writing); no gap found; not confirmed.

## The claim
Theorem 5.1: depth-d threshold circuits with arbitrary real weights and skip wires computing
parity need n^(1 + 1/Sigma_(d-1)) / log^(15/2) n wires, Sigma_(d-1) = (77/130) 2^d - 1 - (12/65)(-1/2)^(d-1); at
d = 2, n^(32/19) / log^(32/19) n. Prior: Impagliazzo-Paturi-Saks, base 1 + sqrt 2.

## Checked by hand
1. No clash with known bounds. Table 2 lower vs Paturi-Saks upper exponents: d = 2: 1.684 vs 2;
   d = 3: 1.271 vs 1.5; d = 4: 1.118 vs 1.25; d = 5: 1.056 vs 1.143. Paturi-Saks's own
   n^2 / log^2 n at depth 2 is for polynomially bounded weights only (their abstract, read as
   page image), so the n^(3/2) "prior bound" for real weights is stated fairly.
   Formula (3) reproduces the table: Sigma = 19/13, 48/13, 17/2 at d = 2, 3, 4. [by hand]
2. Lemma C.1 (depth-2 base; attributed to Paturi-Saks Lemma 1): PROOF VALID as written. For a
   variable i, Delta_i(y) = L(y,+1) - L(y,-1) changes strict sign across every edge of the
   (m-1)-cube, only gates reading x_i contribute, and each contributes two hyperplanes; so
   2 deg(i) >= S(m-1), S = the edge-slicing number. With O'Neil's S >= sqrt m this is the
   classical n^(3/2). Klein (FOCS 2023, refereed) has S >= m^(2/3) / log^(4/3) m [per review, from
   the Sauermann-Xu abstract], giving n^(5/3) / log^(4/3) n wires at depth 2. The paper's 32/19 uses
   Sauermann-Xu, arXiv 2510.16592 (UNREFEREED, not read): S >= m^(13/19) / log^(32/19) m.
   What depends on Sauermann-Xu [per review]: not only the depth-2 exponent. The end step with
   19/13 feeds the constants 77/130 and 12/65 of formula (3) at every depth. Without it the
   paper's "Standalone" result is Sigma = (3/5) 2^d - 1 - (1/5)(-1/2)^(d-1), still base 2. So the
   base-2 claim itself does NOT depend on the unrefereed import; only the constants do.
3. Lemma C.2 (one layer removed, given the two survival bounds (6), (7)): logic VALID as
   written: degree pruning, Markov on three quantities, fixing live inputs of active
   multi-input gates, folding single-literal gates into skip wires; wires never increase.
4. The recurrence [reproduced by the reviewer, with Table 2 for d = 2..6 in exact fractions]: with gate survival ~ sqrt(D) q and q ~ D^(-3/2), writing D_t = delta^(a_t),
   n/n_t = delta^(b_t): a_(t+1) = 1 + b_t + a_t/2, b_(t+1) = b_t + (3/2) a_t; characteristic
   polynomial x^2 - (3/2) x - 1 with roots 2 and -1/2, matching both the base 2 and the
   (-1/2)^(d-1) term of (3). [by hand]
5. Theorem 4.1, the new step (survival of a gate at most polylog * sqrt(D) * q instead of
   sqrt(q)): the mechanism is sound on the test cases I tried by hand.
   - Lemma B.2 (shallow case), proof read in full: the independence used (the bucket's own
     scalar is independent of the other scalars and of the signs outside the bucket) holds
     because bucket supports within a gate are disjoint and the signs are independent given
     the shift; Hoeffding and Berry-Esseen are applied to independent bounded terms; the
     product of the two factors gives about sqrt(D) polylog (1 + h)/k for a bucket with k
     fixed variables and normalized plank width h. VALID as far as I can see.
   - Averaging over the survivor set (my reconstruction, not the paper's text): a bucket of
     size M contributes at most (M q)(1/M) + q, small buckets by the trivial bound M q.
   - Deep case (Lemma B.3), proof now READ in full: part (1) (the plank is at most
     (2 log n + 3) times the dominant bucket's live mass) by counting scales within a factor
     2 n^2; part (2) by a greedy chain of buckets separated by s_gap scales, each shown to be
     fully fixed, one representative per bucket, conditioning on all other fixed signs,
     and at most one compatible sign per reveal (probability at most 3/4 inside the box),
     giving (3/4)^(90 log n). It is the argument I had reconstructed; no gap found.
   - Sanity example: disjoint majorities of f = 1/q inputs (D = 1): uniform signs give
     survival about sqrt(q); the shift spreads the mean over a range f / (20 ln n), giving
     about q ln n. The gain needs f >> D ln^2 n, so it is asymptotic only (no simulation run:
     at feasible sizes the shift is below the rounding noise).

   - The case analysis closing Theorem 4.1 (cases 1a-1c by bucket size k_u against D, 1/q and
     1/q^2; part (2) cases 2a, 2b), read: each case combines Lemma B.2's two factors with
     E[s], E[s^2 1[s >= 1]] <= 2 k q for k q <= 1, and Chernoff tails; the orders of magnitude
     come out as stated (log n sqrt(D) q up to log^5 n sqrt(D) q per bucket, times log^2 n
     buckets). No gap found; exact constants not tracked.

## Not checked
Constants and the log powers (7, 8, 15/2) as exact values; Lemma B.1; Lemma C.3
(the induction) and Corollary C.4 (depth up to log log n); gate-count and formula corollaries
(Appendix D); the barrier results (Section 6, Appendix E); Appendix G. The claim that the
method "transfers directly to the symmetric-group word problem" (one sentence, by encoding
parity) is not a new lower bound for a harder function.

## Relevance to our files
If correct, the parity curve's lower-bound base moves from 2.414 to 2 (upper bound 1.618
unchanged); the parity cap that parked sp400 route 2 stands, since the hard function is
still parity. Our files should keep citing it as "claimed (unrefereed)", now with the note
"main chain read, no gap found, not confirmed".
