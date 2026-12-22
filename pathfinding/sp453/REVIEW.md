# SP453: planner's adversarial review of PROOF.md (Fable)

2026-12-22 22:42 UTC. Read: Sections 0-5 in full; Sections 6-7 skimmed. By hand; toy script not run by me. sp435's gate lemma and
sp429's lemmas taken as quoted (both published after independent review). I planned this; an independent review is
required before publication.

## Verdict: no error found.
## The four points asked
1. Lemma 3.B's event count. (a) Bottom: at most 3 circuits x n^2 bottom circuits x s gates = 3 n^2 s events; each at most
   2^(-tau) + (tau s - 1)/2^l <= 2^(1 - tau) by the choice l = tau + ceil(n^sigma) + ceil(log2 tau) and log2 s <= n^sigma; with tau =
   ceil(n^sigma) + 8L this is at most 2 s^(-1) n^(-8); total at most 6/n^6. Correct. (b) Top: per gate at most 2 W n^4 threshold
   events and W n carry events, each at most 2^(-(L^2 + 8L)); three gates; with W <= 2^(L^2): at most 9/n^4. Correct.
   All events are defined at the true values (bottom gates at the true inputs of the gate, the top at the true
   wire vector), and one seed for all bottom gates is fine because only fixed points enter the union bound.
2. Section 3.D's operation count. Every polynomial formed is multilinear in x of degree at most D, so at most
   (n + 1)^D monomials, and log2 of that is O(L^4 n^(1 - delta/4)) = o(n). The number of operations per seed is
   2^(O(n^sigma)) for the bottoms plus, per top gate, the monomials of the threshold polynomials (log2 = O(L^2 n^(1 - 3 delta/8)))
   times their degree, plus poly(W) for the comparison block; times 2^(7 n^sigma) seeds. All exponents are o(n), so
   2^(n/4) is safe. This is the count the independent reviewer of sp435 found understated there; here the
   monomial count of the threshold polynomials is included. I checked exponents, not constants.
3. The proximity-proof lemma on circuits of size 2^(O(n^eps)). As quoted in sp429 (Chen-Williams Lemma 24): a system
   "for Circuit-Eval with ... random bits r = O(log n)" in the size n of its instance, constraints that are ORs of
   three literals, and a prover running in time polynomial in the instance. Nothing in the statement restricts
   the circuit's size relative to anything else, so applying it to D_e of size 2^(O(n^eps)) gives O(n^eps) random bits,
   2^(O(n^eps)) constraints and proofs. I re-read sp429's Section 6 step by step with these sizes: guesses of 2^(O(n^eps))
   bits; the second language is still in E^NP (2^(O(n^eps)) oracle queries of size 2^(O(n))); the proof-index length
   becomes O(n^eps + log n), so the input length of the second language stays between N_x and 2 N_x; the number of
   estimator calls is 2^(O(n^eps)), each saving 2^(N_x^(delta/32)), and eps = delta/(64 d) < delta/32. The estimator's hypothesis
   log2 s <= N_x^(delta/(32 d)) holds for the restricted circuit (2 N_x^(delta/(64 d)) below it). Correct as far as I can check.
   What I did NOT check: that the verifier of that lemma runs in time polynomial in its instance (standard for
   such systems; the quoted statement does not say it). The independent reviewer should look at the lemma's
   source for this.
4. Does T1' claim more than sp435 plus this file justify? No. It is the composition of two gate polynomials (as in
   sp435) over bottoms that are now polynomials of degree tau^d instead of bucketed atoms; the degree product
   c_delta^2 L^6 (M F)^((1 + gamma)/2) 2^d n^(delta/16) <= n^(1 - 5 delta/16) polylog and the event count (at most 3(n^2 + 1) threshold
   gates) are the same arithmetic. The number of bottom circuits is at most M F <= n^2, as used.
## Scoping remarks
 - The stated range (arbitrary-weight tops, n^(2/3) < M <= n^(2 - delta)) is conservative for circuit bottoms, where the
   correlation route reaches only about n^(2/(3 + 2d)) by my rough estimate; keeping the conservative statement is
   right until that estimate is checked.
 - Section 5(c) (above about n no correlation bound against a class containing parities can work through the
   discriminator argument, by Parseval) is a remark about ONE route; it is labelled so and should stay a remark.
 - T2's second language depends on delta and d (through eps); sp435's did not. Say so in any summary.
 - Relation to the open problem of Chen-Ren: untouched (their top has unbounded polynomial fan-in and the
   bottom is ACC0 with any modulus; here fan-in below n^2 and parity only). The header says this; keep it.
 - Nearby published results the reviewer should compare with: Vyas-Williams (exact-majority and sparse symmetric
   tops over ACC0 o THR), Chen-Lu-Lyu-Oliveira ICALP 2021 (a promise-sum gate; only its abstract was read).
## Suggested wording if published
"E^NP has no circuits consisting of one arbitrary-weight threshold gate with at most m^(2 - delta) wires over depth-d
AC0[parity] circuits of size 2^(m^eps), eps = delta/(64 d), infinitely often, worst case; also with two threshold layers of
fan-in product m^(2 - delta). Assembles sp435's gate lemma with Razborov-Smolensky; possibly new only for fan-in above
about m^(2/3); does not address threshold tops of unbounded fan-in; cannot reach NP by this method; proved and
reviewed by AI models, not refereed."
