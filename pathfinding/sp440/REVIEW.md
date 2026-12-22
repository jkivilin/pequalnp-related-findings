# SP440: adversarial review of PROOF.md (planner's review, Fable)

2026-12-22 20:12:42 UTC. Read: Sections 1, 3, 4 (all lemmas and the proofs of Theorems A-C, Propositions D, F, Corollary E),
7, 8. Not read: Section 2's quotations (taken as given), Sections 5, 6 beyond their headings.
Checked at source by me: Cheraghchi et al.'s Lemma 27 as printed (conference version). By hand;
no computation. I planned this project, so an independent review is still needed.

## Verdict
No error found. Theorems A, B, C follow from the lemmas as written, under the stated assumption
(A_KT) for the KT versions; the Kt versions need no assumption. The result is what the sp436 review
predicted: a routine adaptation, with the one real change (padding and an exact data length)
done correctly.

## Step by step
- Padded strings (4.1): data of exactly L = theta - ceil(a log n) bits outside the block, zeros
  elsewhere; tau = floor(L / v) full data blocks plus possibly one partial block. The partial
  block is needed, as the remark says: the NO side needs theta minus the data length to be
  O(log n), and tau v alone can fall short by up to v - 1.
- YES side (4.1, 4.2): immediate from (A_KT), resp. from a fixed printing machine for Kt.
- Lemma 4.3 (plain complexity below KT and Kt): correct; standard.
- Lemma 4.4 (chain): C(y | rho') <= C(x(y, rho')) - C(rho') + O(log n), from "the pair (y, rho') is
  computable from x and O(log n) layout bits" and symmetry of information for pairs. Correct;
  the layout is an interval, which is why the theorem is stated for intervals.
- Lemma 4.5 (NO side): if rho' is incompressible and rho is not distinguished from it, then each
  full block of rho, placed in the block position over rho', gives a string that is not a NO
  instance, hence of complexity at most theta + g + O(log n); with C(rho') >= L - 1 and
  theta - L <= a log n + 1 this gives C(rho_k | rho') <= b log n + g. Correct. This is the step where
  the source needed theta near n; here it needs only theta minus the data length small.
- Lemma 4.6 (counting): for fixed rho', the tau blocks of a uniform rho are independent, each
  is "simple given rho'" with probability below 2^(-v/2) since v >= 2s + 2; union bound over fewer
  than 2^(tau v/2 - 1) earlier restrictions and over "rho compressible". Correct. The greedy
  family lies in the incompressible set, as Lemma 4.5 requires of rho'.
- Theorem A: log |P| >= tau v / 2 - 1 > theta/2 - D log n - g. Arithmetic checked.
- Theorems B, C: the positions beyond the aligned blocks are fixed to 0 (consistent with the
  restrictions, whose data lie inside the aligned part by Lemma 4.7); in the gap case two
  distinguished restrictions give different sub-functions of the TOTAL function the program
  computes, which is what Nechiporuk counts. Correct. m >= n / (6 (b log n + g)) blocks, each with
  log c_j >= theta/4: the two bounds follow.
- Proposition D (ceiling): a nonzero sub-function comes from a restriction of a YES string, and
  there are at most 2^(theta+1) YES strings. Correct, and it shows the theorem is within a
  factor log n / log theta of what sub-function counting can give at polylog thresholds.
- Sanity: at theta = n - O(log n) the bounds are n^2 / log^2 n and n^1.5 / log n up to constants, the
  source's Theorem 4, not more.

## On the remark about the source's Lemma 27 (Remark 4.10): correct as a statement about the
## printed lemma, and harmless
Printed (conference version, my copy): "for any strings x, y: K(xy) >= K(x) + K(y | x) - c log K(xy)".
For a CONCATENATION with error c log K(xy) this fails when xy is very compressible: the split
point costs about log |x| bits, which can exceed log K(xy) (x = 0^p, y = 0^q with p + q simple and
p complex). The pair form with error O(log n) is what their proof uses, and their theorem is
unaffected. Wording to keep: "as printed, the lemma is stated more generally than it holds;
their application uses only the standard pair form". No more than that.

## What the public entry must say
- (A_KT): the KT results assume that the universal machine reads one data bit after O(log n)
  steps of index arithmetic, the same kind of convention the source makes; with per-bit time
  T(n) the bounds lose a factor T / log n (Remark 4.9). The Kt results are unconditional.
- Intervals only; thresholds between C log n and n - C log n; constants not computed.
- Not MCSP; inside no magnification frontier; an adaptation of Cheraghchi-Hirahara-Myrisiotis-
  Yoshida's method to thresholds their statements do not cover; "not found in the literature
  searched" (the search is described in the proof's Section 6, which I did not check).
## Recommendation
Accept after an independent review of Lemmas 4.4-4.6 and of the literature section.
