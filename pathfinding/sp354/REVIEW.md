# 354: Fable review (2026-12-18 03:20Z)

Read by me: NOTES.md in full (Sections 0 to 6), texts/note.txt, the paper's Lemma 46 proof, Lemma 47, the
proof of Theorem 34, Corollary 24, Proposition 26 and Definition 13 (read in project 353 and again today
where the notes quote them). Spot-checked in papers/: the Goldberg-Kabanets sentence on Saks-Santhanam, the
TR25-215 sentence on MnKtP, the phrase "access to MIN l-nKT" in revision 2, and the sentence on non-adaptive
oracle calls after Definition 13: all four are as quoted. NOT done: I did not open Appendix A, Lemma 22's
source [Hir21], Lemmas 36-45 (relying on the executor's statement that none uses the hypothesis, which
agrees with my grep in 353), TR26-253, or the CCC version.

## Verdict
CONFIRMED as a reading of the proof, with the executor's qualifications. I found no failing step.
(R1) SAT is in RP^MINnKT; (R2) MINnKT in P/poly <=> NP subseteq P/poly.
Confidence: high for the lemma chain; the residual risk is the model (oracle versions of (P1)-(P3)), which
the paper itself presupposes when it writes pK^{t, ||D}.

## The five risk items
1. Eq. (25) with the oracle. Right. The description holds Recon's code, k advice bits, the code of the
   fixed oracle algorithm B^O, and O(log t) bits of parameters (including the threshold s). It forms
   Recon's query list first (Lemma 22 item 1: non-adaptive), then all O-queries (x o z_j o R_i, 1^(s+l), 1^t)
   for every j and i; the samples R_i come from the shared random string w, as in the proof of
   Corollary 24. So every O-query is fixed before any answer: non-adaptive, poly(t) time. The key point,
   which I checked separately: the bound k + O(log t) on the description length does not charge for the
   oracle, and the quantities k and s are defined from oracle-free l-nK terms, so the language MINnKT is
   not changed by the relativization.
2. The polynomial p' and Lemma 47's sequences. Right. With p2 := p', t_0 = 2p'(tau) + p3(tau^6) and step
   2p'(tau): Lemma 46^O's constraint t >= 2p'(tau) holds for every t_i; t_0 - p'(tau) >= p3(tau^6), so the
   Lemma 37 bound applies to the first telescoping term; the identities l_{i+1} = l_i + tau^3,
   t_{i+1} - p' = t_i + p', b_{i+1} + 1 = b_i - 2 are unchanged. Monotonicity of pK^{T, ||O} in T follows
   from randomness extension, as argued.
3. Proposition 26 with the oracle. Right: the sampler picks a length, a random string and a program and
   runs it with the oracle; the probability bound does not involve the oracle. The witness bound
   k <= n^c + O(log n) is inside the sampler's length range for m = n^c.
4. Appendix A with query tapes. Not checked by me (appendix not opened). The argument given (the proofs of
   simulation, universality, extension and composition never use the absence of an oracle; randomness
   access is sequential, so (P3) is unaffected) is plausible. This is the one item resting on the
   executor alone.
5. (<=) of (R2). Right: MINnKT = {exists Pi, w0: Pi(w0) = x and NOT N(Pi, x, 1^t)} with N an NP predicate;
   NP in P/poly gives circuits for N, so MINnKT is in NP/poly, and NP/poly is in P/poly when NP is.
   (=>) is also right: amplify the one-sided error below 2^(-n), fix one random string for all inputs of
   length n, replace each oracle query by MINnKT circuits for all lengths up to the running time.

## Other points
- Why the reading is not vacuous: replacing "in BPP" by "in P/poly" directly in the paper's proof fails,
  because the description would have to contain the circuit; with an oracle the access is free, and the
  circuits are inserted only at the end. This is worth one sentence in any write-up [by hand].
- Barrier comparison: the quoted Saks-Santhanam caveat (time bound of the queried K^t above the running
  time of the reduction) is as printed in Goldberg-Kabanets; here the queries carry 1^t and t is below the
  running time, and the measure is nK, so no conflict. I did not check the other barrier papers.
- Novelty: the executor's search is reasonable and honestly worded. The most relevant find is TR25-215
  rev. 1, p. 4, by the same group: "MnKtP not in SIZE[poly] if and only if NEXP not subseteq SIZE[poly]".
  So the authors state the analogue at the NEXP level; (R2) is the NP-level counterpart. They may well
  regard (R1) and (R2) as evident. The note now says this.
- Typos: Lemma 41's 1^(s+l) agrees with my reading in 353; the Lemma 47 subscript (b0+1)/n^3 I did not
  check on the page.
- NOTES 3.4's "oracle-independent" sketch is labelled as not checked and is not in the note. Keep it out.

## The note
Rewritten by me (executor's version kept as texts/note.draft.txt). Changes: "non-adaptive under a
syntactic definition" removed (true but needs a definition the note cannot carry); the barrier sentence
removed (one barrier paper spot-checked only); new item 7 with the TR25-215 context, which matters for
credit and for how new (R2) is; verdict line says "as a reading of their proof".

## Is it worth more than a hub note?
Yes, modestly. (R2) is an exact equivalence between NP not in P/poly and a lower bound for one explicit
Sigma2^p problem, and (R1) says MINnKT is NP-hard under randomized Turing reductions. Both come from
someone else's proof; our part is noticing that the hypothesis is used only through oracle-style calls.
Recommendation, in this order:
1. A two-page write-up in the findings repository: statement with model conditions, the relativized
   lemma chain (NOTES Section 2 condensed, with the table of changed bounds), both directions of (R2), what
   it does not give, the TR25-215 analogue, and the open model check (Appendix A with oracle tapes).
2. A short, polite question to the authors (Hu, Lu, Oliveira): is this known or evident to them, and is
   the model condition as they intend. This is outward-facing and needs the user's yes; I recommend it,
   because the authors can settle both points in one reply and the claim should not circulate under our
   name before they have seen it.
3. No claim of novelty anywhere until the authors have answered.
