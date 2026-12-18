# 356: Fable review (2026-12-18 04:19Z), compact

Read by me: texts/note.txt; NOTES.md sections A0, A-W, A outcome, B1-B3. In the papers (during 355's
review): TR26-253 Lemmas 3.15, 3.16, Claim 3.17, Lemma 3.8 / Claim 3.10. NOT read: Ilango TR23-165,
HKLO24, TR20-143, TR26-253 Claims 3.18-3.20 and Algorithm 1, HLO Lemmas 48-54. Nothing below about those
is checked by me.

## (SoI**): holds as a sketch [re-derived by hand]
Statement: for O' consistent with Gap_rho-MINpKT^O,
  pK^{q(t),||O'}(y|x) <= pK^{t,O}(x,y) - pK^{T(t),O}(x) + C log t.
My check of the four steps, assuming pK^{t,O}(x,y) < pK^{T,O}(x) + k' - C log t:
- (W1) hard-wiring z costs |z| + O(log t), so every instance (x, DP_k'(y;z)) has complexity below
  s = pK^{T,O}(x) + |z| + k' - C2 log t once C > C2 + O(1): YES instances. Right.
- (W2) needs: a random w makes (x, w) a NO instance, i.e. complexity at the NO side's time rho(.) and
  probability threshold (b-1)/a at least s + log rho. This follows from weak symmetry of information
  relative to O if T is at least the time on its x-term and C2 log t covers Delta, log rho and the loss.
  Two things are taken on trust: Ilango's Theorem 16 relative to an oracle (plausible: a coding-theorem
  argument), and the passage between probability thresholds 1/3 and 2/3, which costs O(log t) and more
  time by success amplification. Neither is checked.
- (W3) the description stores the number s (O(log t) bits). s is defined with the measure oracle O, not
  with O', so the problem is not changed. Queries are non-adaptive.
- (W4) the contradiction with k' := pK^{q(t),||O'}(y|x) - C1 log t is not circular: the reconstruction
  time depends on t1 and the lengths, not on q.
- Out-of-promise instances are never relied on. Right.
The x-term staying in the measure oracle is what makes this simpler than the cited symmetry of
information: the oracle is asked about pairs (x, w), so no second reconstruction for x is needed.

## The A result
Modified Claim 3.17: follows from (SoI**) plus composition (L3). Right.
Lemma 3.13 in the reading, (S_A), and the circuit form: plausible, NOT checked by me (Claims 3.18-3.20,
Algorithm 1 and the running-time bound were not read). The circuit form is average-case only and its
hypothesis ranges over all levels of PH. It is not implied by 355's row 2a and does not imply it.
"Not found in print" rests on an abstract and a grep.

## B
- B1 (Lemma 52 without Lemma 51): not checked.
- Theorem 2: the failure point is stated precisely (which difference of measures is certified and which
  is needed). The "repair for uniform instances" uses the leftover hash lemma and Impagliazzo-Levin from
  memory and a new algorithm; it is not solid enough to mention. Removed from the note.
- Theorem 3: the obstruction at Eq. (32) is stated precisely enough as a statement about this proof.

## Note
texts/note.txt revised (executor's version: note.draft.txt): scope line says what a second reader
checked; item 5 now gives the correction to 355's row 2b reason, drops the Theorem 2 repair, and says the
failures are about the printed proofs only.

## Verdict
(SoI**) holds as a sketch. Post the note as a labelled sketch; it also carries the 355 correction.
