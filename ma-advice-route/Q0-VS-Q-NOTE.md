# Trying to break the oracle separating Q⁰ from Q (working note)

Written 2026-12-12 09:02. Nothing was posted. **Paper arguments, not machine-checked**; `phases.py` (under
fate) checks the phase and charging bookkeeping on random runs of an abstract model.

Q: an advice-free NE machine accepts the YES at all large lengths and rejects the NO
infinitely often. Q⁰: it never accepts only the NO, and accepts exactly the YES infinitely
often (project 118).

## Verdict

**I could not break it.** Every step asked about holds on paper, and the corollary is correct.
Three things should be stated explicitly in a write-up (they are implicit in the post), and
one remark makes the construction's logic more general. No counter-scenario.

| item | verdict |
|---|---|
| 1. negatives persist once later markers are placed | **holds**; the unary encoding is not even needed |
| 2. phases terminate | holds |
| 3. budget and vote majorities | hold |
| 4. "eventually accepts both" covers every advice-free NE^A machine | holds, provided every length is a step |
| 5. Q⁰ holds, language in BPP^A | holds |
| 6. the coNTIME corollary | **correct**; it is the exact form of what was missing in project 118 |

## 1. Persistence of negatives

A test is refused at step n when it has no accepting path, within 2^(n²) steps, under any
completion in which every unfinished marker row is zero and all other unfinished cells are
arbitrary. The final oracle differs from such a completion only by markers placed later.
- Markers at lengths below n were placed before step n; they are commitments, not later changes.
- A refusal can only occur at a step that charges (if nobody refuses there is no charge), and
  such a step forbids markers through length 2^(n²). So this covers **every** refusal at that
  step, not only the charged one.
- A later marker therefore sits at a length n′ > 2^(n²). Its cell (n′, b, z) has |z| = n′⁶ > 2^(n²),
  so a computation of 2^(n²) steps cannot even write the query. This holds whether n′ is written
  in unary or binary: the coin string z alone is too long.
- Paths that query marker rows at lengths in (n, 2^(n²)] see zeros in every completion, and those
  lengths get no marker later; when such a path is retained its zeros become commitments and
  the eventual marker is a fresh unqueried cell.
- Votes and all other cells at later lengths were arbitrary in the completions.
So a refusal is permanent, and so is every granted acceptance. **Holds.**

## 2. Termination of a phase

A charge raises the score of a program whose score was ≤ s. Only programs of length ≤ s can have
score ≤ s, each at most s − |P| + 1 times. So a phase has finitely many charges, after the last
one the forbidden bound is fixed, every later step has no refusal, and the first such step
beyond the bound places a marker and ends the phase. **Holds.** Script: the per-phase bound in
every run.
Remark: the marker-guessing machine of Q⁰ is itself a tested program. It refuses both sides at
every unmarked step, so it is charged in every phase in which it is included until its score
exceeds s. This is consistent (it does not accept the YES there) and it means every phase from
some point on contains a charge, hence a forbidden stretch of exponential length.

## 3. Budget

At most 2^(s+1) programs have score ≤ s, two sides, so ≤ 2^(s+2) paths per step, each of ≤ 2^(n²)
cells, and s ≤ n because every phase uses at least one length. Through step n at most
2^(n²+O(n)) cells are locked, against 2^(n⁶) votes and 2^(n⁶) cells per marker row at length n. So
after the acceptance pattern at step n is fixed, either side can be given all free votes
(a 1 − o(1) majority), and a fresh unqueried marker cell exists. The votes at length n are
final after step n. **Holds.**

## 4. The final argument

Let P be a machine with clock 2^(cn) that accepts the YES at all large n.
- From n ≥ c on the cutoff 2^(n²) covers its clock, so its tested behaviour is its behaviour.
- Each charge of P makes a side it refuses the YES, permanently (section 1). So P is charged
  finitely often and its score stabilises at some D.
- In phases s ≥ D, at any step where P refuses a side, some refusing program of least score is
  charged, and that score is ≤ D. Programs can be charged at score ≤ D only finitely often in
  total (script: check 3). So from some step on P refuses nothing.
- Not refusing means both acceptances were granted and retained, so P really accepts both sides
  at every later length. It rejects the NO only finitely often.
So no machine satisfies Q. Phases go to infinity (section 2), so every program is eventually
included. **Holds**, with one condition to state: **every length from the start on must be a
step.** If lengths were skipped, a machine could reject the NO at skipped lengths. The post's
"continue phase s at n + 1" reads that way; "fresh increasing lengths" could be misread.

## 5. Q⁰ and BPP^A

Every phase ends with a marker, so there are infinitely many; each is on the YES side; all
other marker cells are zero, because completions keep unfinished marker rows at zero and
retained paths only commit zeros there. The machine "guess z, accept iff S(n, b, z) = 1" then
accepts exactly the YES at marked lengths and neither side elsewhere. The verifier reads one
vote; the YES value has a 1 − o(1) majority at every length. **Holds.**

## 6. The corollary, and what it says in general

Claim: the set of marker lengths, written in binary, is in NE^A but has no infinite subset in
coNTIME^A[2^(O(2^k))], k the number of bits of n.
- In NE^A: guess (b, z), of 2^(O(k)) bits.
- If C were such a subset, its complement is accepted in nondeterministic time 2^(O(n)). The
  machine "accept if n ∉ C is certified, or if a marker on my side is found" accepts both sides
  off C, and exactly the YES on C. That is Q. Contradiction. **Correct.**

The same argument works for any language, which gives a clean statement of the gap found in
project 118 (my addition, paper argument):

> **Q holds for a paired language iff it has a Q⁰ machine whose set of predicting lengths
> contains an infinite set C whose complement is recognisable in nondeterministic time 2^(O(n))
> (n in unary).**

(⇐ is the argument above. ⇒: for a Q machine, "it rejects one of the two sides at length n" is a
union of two coNE conditions, and from some length on that set is exactly its predicting set.)
So what the ACC⁰ routes of project 118 lack is precisely an infinite coNE set of good lengths;
this oracle shows that, for black-box verifiers, such a set need not exist.

## 7. Things to state explicitly

1. Every length is a step (section 4).
2. A step with any refusal forbids markers through 2^(n²), which protects all refusals of that
   step (section 1).
3. Cells have |z| = n⁶ coins in their address, which is what makes later markers unreachable;
   the unary encoding can be dropped.

## 8. Script

`phases.py`: an abstract model (programs with random refusal behaviour, a short stand-in for
the forbidden reach), 200 runs: the per-phase charge bound; no marker within reach of a
charged step; the loss bound used in section 4; scores of programs that stop refusing
stabilise. It checks the bookkeeping only, not the oracle.

## Files

`DONE.md`, `PROGRESS.md`, `phases.py`, and the five given files.
