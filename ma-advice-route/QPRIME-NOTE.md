# Q′ follow-ups: count tags, an oracle threshold, one parallel SAT batch (working note)

Written 2026-12-12 08:23. Nothing was posted. **Paper arguments, not machine-checked**; `qprime.py` (under
fate) checks two finite facts exactly. Q′ is as in project 115: a tagged NE machine, every tag
abstains or predicts correctly at all large n, some tag predicts at infinitely many n.

## Verdicts

| item | verdict |
|---|---|
| (a) count-tag reduction: one batch of ≤ 2^n − 1 SAT queries ⇒ Q′ | **correct** (paper; the case analysis checked exhaustively for up to 3 queries and on random postprocessors for 4, 5: 359,790 cases) |
| (a) the converse remark (Q′ ⇒ such a predictor) | correct, given that the honest tag is short (it is, by 115) |
| (a) r(n) ≤ Cn infinitely often ⇒ Q′ relative to any oracle | correct |
| (a) r(n)/n → ∞ ⇒ an oracle defeating Q′ for a one-cell paired BPP language | **correct** (paper). Charge bound, cutoff, priority rule, BPP membership and freezing all check; the charge bound also by script |
| (b) failure of Q′ relative to A ⇒ NEXP^A = EXP^A ⊆ P^A/poly | **correct** (paper). The direction used relativizes and avoids the non-relativizing steps |
| (c) a white-box route to one parallel SAT batch | **none found for general circuits**; it would be a proof of NEXP ⊄ P/poly. What I can offer: the exact place the difficulty sits (tag length against verifier size, new), the classes where it is unconditional, and the obstruction for black-box strategies (section 3) |

## 1. (a) The two checks

**Count tag.** Let the batch be φ₁ … φ_N, N ≤ 2^n − 1, computed in time 2^(O(n)), Y the set of
satisfiable indices and f the postprocessor. On side b with tag r the NE machine guesses a set
S of distinct indices with a satisfying assignment for each, and accepts if |S| > r, or |S| = r
and f(S) = b.
- r < |Y|: both sides accept (show r + 1 witnessed queries). Abstention.
- r > |Y|: no S has |S| ≥ r. Both reject. Abstention.
- r = |Y|: only S = Y has size r, so side b accepts iff f(Y) = b: exactly the predictor's answer,
  or an abstention if f(Y) abstains.
So every tag abstains or repeats the predictor, and the tag r = |Y| (n bits) repeats it. **Correct.**
The second test indeed needs witnesses only for the chosen indices. Running time 2^(O(n)).
Converse: with the 115 machine, whose honest tag has k ≪ n bits, ask "does side b accept with
tag u" for both sides and every u of at most n/2 bits: fewer than 2^n queries, each an NE
question. Correct.

**The dichotomy.** "Not r(n)/n → ∞" is the same as "r(n) ≤ Cn infinitely often for some C", so
the two cases are complementary.
- r(n) ≤ Cn infinitely often: at those n (recognisable, r is polynomial-time computable) guess
  Merlin's string and enumerate all 2^(Cn) coins; elsewhere accept both sides. Sound always,
  predicts infinitely often, and nothing here depends on the oracle. Correct.
- r(n)/n → ∞, the oracle construction:

| step | check |
|---|---|
| H_n = min over m ≥ n of ⌊r(m)/m⌋ | nondecreasing and unbounded; r(m) ≥ m·H_m ≥ m·H_n for m ≥ n |
| freezing at stage n | for each program and tag of length ≤ n and each side: if some extension of the current partial oracle has an accepting path within 2^(n(H_n−4)) steps, fix its cells; otherwise it rejects under every extension. After this the acceptance pattern of every such triple is permanent |
| charge | stage n fixes at most 2·(2^(n+1))²·2^(n(H_n−4)) = 8·2^(n(H_n−2)) cells; with H_n ≤ H_m the total through stage m is ≤ 16·2^(m(H_m−2)) ≤ 16·2^(r(m)−2m). Script: exact for three coin functions up to stage 64 (the total stays near 8·2^(m(H_m−2))) |
| "the priority rule can set the majority of the m-th row" | each of the two rows at length m has 2^r(m) cells of which at most a 16·4^(−m) fraction is fixed, including cells fixed ahead by earlier stages. Fill the YES row with ones and the NO row with zeros. No padding rule is needed, unlike in project 112 |
| order | the patterns are frozen before the orientation is chosen and do not depend on it, so the 115 priority rule applies: a program with a predicting tag infinitely often is selected infinitely often, and each time its first prediction is made wrong |
| cutoff | H_n → ∞, so 2^(n(H_n−4)) exceeds every NE clock 2^(cn) from some n on. This is exactly where r/n → ∞ is used |
| BPP membership | the verifier reads one cell, r is polynomially bounded, densities are ≥ 1 − 16·4^(−m) and ≤ 16·4^(−m) at every stage length; a fixed finite prefix below the start |

No failing step. One thing to state: "consistent accepting path" is over all extensions of
the cells fixed so far, and all cells of length m are filled at the end of stage m, so later
stages only read them.

## 2. (b) The oracle consequence

Claim: if Q′ fails relative to A (for some paired MA^A language), then
NEXP^A = EXP^A ⊆ P^A/poly. **Correct.** The contrapositive is the forward direction of 115,
which splits into two implications, each relativizing:
- **EXP^A ⊄ P^A/poly ⇒ Q′ relative to A.** The exact table of a padded hard E^A language has
  high A-oracle circuit complexity infinitely often. IKW Theorem 11 is stated for an arbitrary
  oracle: such a table gives a generator fooling A-oracle circuits, and the verifier with a
  fixed witness is one. The machine and the argument are those of 115.
- **NEXP^A ≠ EXP^A ⇒ Q′ relative to A.** For an NE^A relation of a language outside EXP^A, for
  every d infinitely many k have an instance all of whose witnesses have A-oracle circuit
  complexity > k^d; otherwise enumerating small A-oracle circuits (evaluated with the oracle)
  decides the language in EXP^A. The hard instance is the tag.
So ¬Q′^A gives both EXP^A ⊆ P^A/poly and NEXP^A = EXP^A.
What is used: Theorem 11 with oracle gates; MA = MA with perfect completeness (relativizes);
enumeration of oracle circuits. What is **not** used: "EXP ⊆ P/poly ⇒ EXP = MA" (BFL) and
"NEXP ⊆ P/poly ⇒ NEXP = EXP" (IKW Theorem 24, whose proof uses BFL). Those appear only in the
other direction (the priority construction needs the diagonal language inside MA), which the
oracle construction replaces by building the language directly in BPP^A.
Consequence worth stating: pjscruggs's oracle is a world with NEXP^A = EXP^A ⊆ P^A/poly built
by hand. (Correction, 12 Dec: it does **not** stand in for Heller's oracle in the bounded-excess obstruction, which needs the diagonal language in BPP^A/MA^A; pjscruggs's adaptiveOracle or S3 construction does.)

## 3. (c) One parallel SAT batch from the circuit's syntax

**Where the difficulty sits (new; paper argument, the generator fact is from memory).**
Allow the tag to have polynomial length, with the polynomial chosen **after** the language.
Then Q′ is unconditionally true: read the tag as the truth table of a function on O(log n)
variables, build the generator of the exponential-hardness-to-randomness theorem
(Impagliazzo–Wigderson) from it, guess a Merlin string, accept iff every generated tape
passes the perfect-completeness verifier. Every tag is sound, because the YES side accepts
whatever the tag; a tag that is a hard table (most strings are) predicts, at every length.
This is "MA ⊆ NP/poly" with harmless advice. With the tag bound fixed **before** the language
(n bits, or any fixed polynomial) Q′ is equivalent to NEXP ⊄ P/poly; the priority
construction stays in EXP for any fixed bound, and the diagonal language simply has a
verifier too large for that bound. So the whole content of Q′, and of the SAT batch, is:
**compress a table that is hard for the verifier's size n^c into a tag of n bits that an NE
machine can expand**. IKW's hard instance is such a compression; a white-box route has to
find one from the circuit.

**What a route through the circuit's syntax can be.**
- For general polynomial-size verifiers, any such route proves NEXP ⊄ P/poly (115), so it must
  avoid relativization, and I expect algebrization as well (Aaronson–Wigderson; from memory,
  not checked).
- Unconditionally, for verifiers whose acceptance as a function of the coins lies in a class
  with an explicit generator of seed length O(n) (constant depth, read-once small space,
  low-degree polynomials, small formulas: from memory): enumerate seeds; this gives even Q with
  no tags and no SAT queries, at every length.
- Conditionally, "targeted" generators that take the circuit itself as input and use a
  function hard on almost all inputs (Chen–Tell; from memory) are the one known technique
  that reads the circuit rather than only evaluating it. They need a hardness assumption of a
  different kind; I do not see an unconditional version.
- A concrete subproblem that might be tractable: Q′ for verifiers that are ACC0 in their
  coins. The lower bound side is known (Williams), and Chen–Lyu–Williams give an E^NP function
  that small ACC0 circuits cannot approximate. But that function needs **adaptive** NP queries,
  and neither the count tag (one parallel batch) nor an n-bit tag can carry an adaptive
  transcript of that length. Whether a nondeterministic, two-sided version exists I could not
  check from the sources at hand.

**Obstruction for a class of strategies.** Any predictor whose SAT queries refer to the
verifier only by evaluating it on chosen (input, witness, coins) relativizes, and fails
relative to the section 1 oracle as soon as r(n)/n → ∞; for r(n) ≤ Cn infinitely often no
strategy is needed. So black-box strategies are settled exactly by the coin count. For
strategies that read the circuit I have no obstruction beyond the equivalence with
NEXP ⊄ P/poly.

## 4. Script

`qprime.py`: part 1, the count-tag case analysis for all postprocessors with N ≤ 3 queries and
600 random ones with N = 4, 5; part 2, the exact charge totals for r(n) = n², n·⌈log n⌉²,
6n·⌈log n⌉ through stage 64. (A first version with larger parameters was too slow and was
stopped; nothing else was affected.)

## Files

`DONE.md`, `PROGRESS.md`, `qprime.py`, and the three given files.
