# SP435: planner's adversarial review of PROOF.md (Fable)

2026-12-22 22:11 UTC. Read: the whole file. By hand; toy script not run by me; sp429's lemmas taken as quoted (they were reviewed
there). I planned this; an independent review is required before any publication.

## Verdict: no error found. The route is not the one I planned, and it is better.
Gate call. G1's literal condition is met for the Alman-Chan-Williams route (their Step 4 needs a top part that
depth-reduces, which a polynomial-fan-in majority does not give). The executor did not push through that step; it
replaced the whole route by sp429's (probabilistic F_2 polynomials with short seeds for every layer, no majority
vote, no depth reduction). The gate was written to stop a degree blow-up at the top, and that blow-up does not
occur on the new route (checked below). I accept continuing; my gate was worded for one route only.

## The five points asked
1. Degree against the saving. Per gate of fan-in bound m: (tau + 2) 2^(t-1) * 190 sqrt(kw p) with tau, kw = O(L^2), t <= 2 + 8/delta,
   p < 4 m^(1+gamma), gamma = delta/8: at most c_delta L^3 m^((1+gamma)/2). Two layers multiply: d <= 3 c_delta^2 L^6 (M F)^((1+gamma)/2), and
   (2 - delta)(1 + delta/8)/2 = 1 - 3 delta/8 - delta^2/16. Amplifier K <= 2 n^(delta/8) (seed bits 57 L^3 plus the n^(delta/8) traded
   variables), so D <= 12 c_delta^2 L^6 n^(1 - delta/4) and 6 L D = o(n). Each product rechecked. The only polynomial losses are
   n^(delta/8) from the fan-in f^(1+gamma) and n^(delta/8) from the amplifier, against room n^(delta/2).
2. The decomposition of a large-weight gate (Lemma 4.A): digits in base 2^ell, counts S_k of the wires listed with
   multiplicity a_(i,k) < 2^ell, then S_k itself cut into t digits; the gate becomes [Y_0 + .. + Y_(t-1) >= theta'] where every
   bit of every Y_j is a symmetric function of at most f 2^ell wires. The identity sum_k 2^(k ell) S_k = sum_j Y_j, the
   disjoint bit ranges and the bound on t are correct. Proved from scratch; the published gate-replacement
   theorem is only the source of the idea.
3. The comparison of a sum of t numbers with a constant (Lemma 4.C): carry-save steps (degree doubles each, 2^(t-1)),
   then one carry-lookahead written as a sum over the unique generating position, with the "all propagate"
   product replaced by tau random parities of a small-bias string (one-sided). I rechecked: the dropped carry at
   the top position is zero because the total is below 2^(R+1); uniqueness of the generating position; the bias
   bound of the powering construction; degree (tau + 2) 2^(t-1).
4. Is the weight bound without loss of generality? For T2 yes: every threshold gate, as a function on its own
   wire cube, has an equivalent with weights of O(f log f) bits (the classical bound, quoted through Williams
   2014), far below 2^(L^2) bits; P1'(b) does this gate by gate. T1 itself is stated for weights up to 2^(L^2) bits
   and the event count (at most 2^(L^2 + 6L + 4) events of probability 2^(-(L^2 + 8L))) covers that.
5. The top gate is handled by the same lemma as a middle gate, with fan-in M: its only polynomial loss is M^(gamma/2),
   explicit in the degree. No hidden n^(Omega(1)) factor found.
## TR20-010 (read at source now: Chen-Ren, archived copy)
It is conditional, as the executor said. Theorem 1.13 [read]: "If there is a 2^n / n^(omega(1)) time CAPP algorithm for
poly(n)-size MAJ o MAJ circuits. Then NEXP is not in MAJ o MAJ o MAJ." Their route: CAPP for AND_4 of C gives
average-case hardness against C (their Theorem 1.1), and a majority top then follows by the discriminator
lemma. Two consequences for us:
 - It does NOT subsume T2: it needs CAPP for POLYNOMIAL-size depth-two circuits and concludes for NEXP; our
   algorithms work only up to n^(2-delta) gates, and their transfer is for polynomially closed size classes.
 - But it shows what experts would expect for MAJORITY tops: any average-case E^NP bound against THR o THR with
   n^(2-delta) gates would give majority tops of unbounded polynomial fan-in over that class, far beyond M F <= n^(2-delta).
   We cannot derive that with the tools used here (no fine-grained average-case transfer is
   used). So for majority tops T2 is "what a known framework would beat if its fine-grained form
   were available"; the part with no such shadow is the ARBITRARY-WEIGHT top. Their open problem 4 [read] asks
   for any algorithmic approach to THR-top lower bounds ("THR o ACC0 ... stronger than the already notorious
   circuit class THR o THR") for unbounded top fan-in; T2 handles a threshold top only at fan-in M <= n^(2-delta)/F
   and says nothing about that problem.
## Points for the independent reviewer
 (a) Section 4.F's monomial and time counts (same level of detail as sp429's; I checked the exponents, not every
     constant). (b) Lemma 4.E's event count and that all events are defined at true inputs. (c) The use of sp429
     Lemma 4.2 at kw about L^2 (its degree bound is stated for every even kw; for p <= 36100 kw the polynomial is
     exact). (d) Section 5: P1'(b) (normalisation and the length m^5) and P3' (parity in TTT[1, N]). (e) The
     transfer is sp429's with the class replaced; nothing new there.
## Wording if published
"E^NP has no depth-three threshold circuits with (top fan-in) x (middle fan-in) <= m^(2-delta), infinitely often, worst
case; assembles known tools (digit decomposition after Maciel-Therien, short-seed probabilistic polynomials,
sp429's estimator and transfer); proved and reviewed by AI models, not refereed; new, as far as searched, only
for arbitrary-weight tops with fan-in above n^eps and for the range n^1.5 < M F <= n^(2-delta); cannot reach NP by this
method."

## Addendum 2026-12-22 22:21 UTC: the independent review [per coordinator]; what my review and my scoping missed
No fatal error; toy rerun byte-identical. Points I had not caught:
 - Lemma 4.A(iii) lacks the line sum a_i < 2^R' (a missing step, not a wrong claim).
 - Section 4.F understates the number of products (about (M+1)^(d_top), and 2^deg for negated literals); the bound
   N^0.4 still holds. I had checked exponents, not this count, and said so; the count was the weak spot I named
   without finding the flaw.
 - MY scoping was wrong, in PLAN.md, NOTES.md and the review above: "majority tops are covered by Kane-Williams
   only when M F is below about n^1.5". Their bound counts GATES; a circuit with M F > n^1.5 WIRES can have far fewer
   gates when bottom gates are shared, and is then still covered. The comparison must be by gate count. The
   same wrong wording was in sp429's entry (corrected there by the coordinator).
 - Framing: incomparable to Alman-Chan-Williams Corollary 1.1 (which allows 2^(n^eps) middle threshold gates of
   unbounded fan-in), not an extension of it. My suggested public wording above should be read with both
   corrections.
