# Property Q (two inputs per length) and the tagged variant: a check, and the open case (working note)

Written 2026-12-12 07:53. Nothing was posted. **Paper arguments, not machine-checked**; the one script
(`priority.py`, under fate) checks the combinatorial charging lemma on random runs. IKW was
read in the extracted text `paper/ikw02.txt` (Theorems 11, 12, 18–20, 22–25, 35, Lemma 17).

Inputs at length n: 0^n and 0^(n−1)1. A paired language has exactly one of them at each length.

- **Q:** for every paired L ∈ MA there is an advice-free NE machine M such that M accepts the
  YES at all large n and rejects the NO at infinitely many n.
- **Q′** (post 05:48Z): M also gets a tag u, |u| ≤ n, the same on both sides. "Exactly one side
  accepted" is a prediction of that side; both or neither is an abstention. For all large n
  every tag abstains or predicts correctly, and at infinitely many n some tag predicts.

## Verdicts

| item | verdict |
|---|---|
| (a) Q ⇒ NEXP ⊄ P/poly, the priority proof | **correct** (paper). Selection rule, charging, cutoff, EXP bound and quantifiers all check; the charging lemma also by script |
| (b) NEXP ∩ coNEXP ⊄ P/poly ⇒ Q | **correct** (paper). The use of IKW Theorems 11–12 and of perfect completeness is right |
| Q′ ⟺ NEXP ⊄ P/poly (follow-up post) | **correct** (paper), including the all-tags soundness step, which holds at every length and for every tag |
| (c) does NEXP ⊄ P/poly alone give Q? | **not settled.** New: Q already follows from "EXP ⊄ P/poly or NEXP ∩ coNEXP ≠ EXP" (weaker than their premise). The only case left is the world EXP ⊆ P/poly, NEXP ∩ coNEXP = EXP ≠ NEXP. No oracle separating Q from NEXP ⊄ P/poly is available to me |

Chain established:  (EXP ⊄ P/poly or NEXP ∩ coNEXP ≠ EXP) ⇒ (G) ⇒ Q ⇒ Q′ ⟺ NEXP ⊄ P/poly,
where (G) is defined in section 3.

## 1. (a) The priority proof

Negation of Q: there is a paired L ∈ MA such that every NE machine either rejects the YES at
infinitely many n or rejects the NO at only finitely many n.

| step | check |
|---|---|
| eligibility is decided before the orientation | yes: whether a program rejects 0^n or 0^(n−1)1 does not depend on L |
| selection rule and charging | Let P be eligible infinitely often but selected finitely often, with final score D. Whenever P is eligible and loses, the winner has score ≤ D at that moment and is incremented. A program Q can win at score ≤ D at most D − |Q| + 1 times, and only programs of length ≤ D can. So P loses finitely often: contradiction. **Correct.** Script: 300 random runs, the bound Σ_{|Q| ≤ D} (D − |Q| + 1) on losses at score D held every time and is attained |
| "make a side it rejected the YES" | then the selected program rejects a YES at this length. If it rejected both sides either choice works |
| the cutoff 2^(n²) | an NE machine runs in time 2^(cn) ≤ 2^(n²) for n ≥ c, so from max(c, its length) on the truncated behaviour is the real one. Selections at earlier stages only add finitely many increments |
| staying in EXP | "program P rejects input x within 2^(n²) steps" is one coNEXP predicate on inputs of length O(n); under NEXP ⊆ P/poly, NEXP = EXP (IKW Theorem 24). Stage n needs stages 1..n and 2^(n+1) programs each: exponential time |
| L ∈ MA | EXP = MA under the assumption (IKW Theorem 22, Corollary 25) |
| conclusion | an NE machine that rejects the NO infinitely often is eligible infinitely often, hence selected infinitely often, hence rejects the YES infinitely often. This is exactly ¬Q |

The reformulation in the post is right: ¬Q says some paired MA language has a NO set with no
infinite coNE subset (take the rejection set of M beyond the finitely many bad lengths).
Because the sibling map is trivial this is the same as: **some paired MA language is
coNE-immune**.

## 2. (b) The two-sided premise

- Padding a language in (NEXP ∩ coNEXP) \ P/poly into NE ∩ coNE keeps it outside P/poly.
- Guessing the whole truth table at length m with a certificate for the right side of every
  input takes time 2^(O(m)), succeeds at every m, and every successful branch outputs the same
  table. So this is nondeterministic generation with **no advice** (IKW's Lemma 1 needs the
  census as advice only because it has certificates for one side).
- The table has circuit complexity > m^d for infinitely many m, for every d.
- IKW Theorem 11 turns a table of an m^δ-variable function of complexity ≥ m^(δd) into a
  generator fooling size-m circuits with error 1/m.
- M: guess the table and a Merlin string π; accept iff the perfect-completeness verifier
  accepts on **every** generated tape. YES: the complete witness passes on every tape of the
  right length, at every n, whatever the table. NO at a good length: for every π the acceptance
  probability is ≤ 1/2, the generator errs by ≤ 1/m, so some tape rejects; every branch rejects.
- Good lengths are infinitely many because n ↦ ⌊n^(cδ)⌋ with cδ ≤ 1 hits every integer.

**Correct.** MA with perfect completeness is standard. The remark in the post that one must
use the construction and not a black-box infinitely-often simulation is right: only the
construction keeps completeness on the bad lengths.

## 3. (c) Does NEXP ⊄ P/poly alone give Q?

**What the argument really needs.** Call (G): an advice-free machine, running in time
polynomial in 2^m, that at every m has an accepting path and whose accepting paths all output
truth tables of m-variable functions, such that for every d there are infinitely many m at
which **every** output has circuit complexity > m^d. (This is IKW's "nondeterministically
generates", without advice; different paths may output different tables.) The proof in
section 2 uses only (G). So **(G) ⇒ Q**.
(G) is the same as an NP-constructive property (in IKW's sense, no largeness) that is nonempty
at every length and useful infinitely often; IKW Theorem 35 is the statement that such a
property gives NEXP ⊄ P/poly.

**A weaker sufficient premise (my reading of IKW's proof of Theorems 19–20).**
- If EXP ⊄ P/poly: the exact table of a padded hard E language, deterministic. (G) holds.
- If NEXP ∩ coNEXP ≠ EXP: take the two relations R⁺, R⁻ of a language in the difference. For
  every d there are infinitely many k at which some x has only witnesses of circuit complexity
  > k^d on its true side (otherwise enumerating small circuits puts the language in EXP).
  Guess, for **every** x of length k, a witness for R⁺ or R⁻, and output the concatenation.
  Every x has a witness on exactly one side, so every accepting path contains a hard witness
  for the hard x, and the concatenation is hard. No advice. (G) holds.
So **Q follows from "EXP ⊄ P/poly or NEXP ∩ coNEXP ≠ EXP"**. This is implied by
NEXP ∩ coNEXP ⊄ P/poly and is strictly weaker on its face.

**The case that is left.** If NEXP ⊄ P/poly but neither alternative holds, then
EXP ⊆ P/poly and NEXP ∩ coNEXP = EXP ≠ NEXP. There EXP = MA, so paired MA languages are
exactly paired EXP languages, and Q says: no paired EXP language is coNE-immune. I can neither
prove nor refute Q in that world:
- proving it by the known route needs (G), and a one-sided relation gives hard witnesses only
  for instances one cannot name;
- refuting it by the priority construction needs the rejection predicate (coNEXP) inside EXP,
  which is exactly what fails there.

**The exact advice the known methods need.** With only NEXP ⊄ P/poly, IKW produce hard tables
in two ways: Lemma 1 uses the census of a hard NE language at length m (m bits); Lemma 17 uses
one hard instance x (k bits, k = n^(cδ) ≪ n). In both the advice is O(log of the table length).
Its only job is to make every accepting path output a hard table. One arbitrary advice bit
would trivialise the two-input task, as the post says, so for Q the advice must be removed,
not shortened. Q′ is precisely the statement that survives when the advice is kept as a tag
but every tag must be sound.

**Obstruction.** I have no relativized world with NEXP ⊄ P/poly and ¬Q. A paired BPP^A language
that is coNE^A-immune can be built by the method of project 112's oracle (grant acceptance
whenever possible, then make a forced-rejected side the YES, with the same priority rule);
such a world necessarily has NEXP^A ∩ coNEXP^A ⊆ P^A/poly, because two-sided languages get
written into the oracle by the granted paths. Whether NEXP^A ⊄ P^A/poly can be kept at the
same time I did not establish. This is a sketch, not a construction.

## 4. The tagged variant Q′ (post 05:48Z)

**Q′ ⇒ NEXP ⊄ P/poly: correct.** Same priority construction; a program is eligible if some tag
predicts (2^(n+1) tags, enumerated in EXP); when selected, the opposite of its first prediction
becomes the YES, so that tag predicts wrongly. A machine with predictions at infinitely many
lengths is unsound at infinitely many lengths.

**NEXP ⊄ P/poly ⇒ Q′: correct.** Either EXP ⊄ P/poly (use the exact table, the tag is idle) or
EXP ⊆ P/poly and then NEXP ≠ EXP, which gives a relation R with, for every d, infinitely many k
having an x all of whose witnesses have complexity > k^d (IKW Lemma 17's argument). The tag
names x; each side guesses y with R(x, y) and a Merlin string and accepts iff every generated
tape passes.

**The all-tags soundness step: it checks out, and it holds at every length, not only large
ones.** For any tag: if the NO side has an accepting branch (some y with R(x, y)), then the YES
side has one too, with the same y and the perfect-completeness witness, which passes on every
tape of the right length regardless of y. So "only the NO side accepts" is impossible for
every tag. Three conditions, all met by the post's description: the tag is parsed identically
on both sides; R(x, y) does not depend on the side; every string fed to the verifier as coins
has the legal length (the padding/truncation remark). If x has no witness both sides reject.
At a hard x every y fools every fixed-witness circuit, so the NO side rejects and the tag
predicts. Parameters: k = ⌊m^δ⌋ with m = n^c and cδ < 1 hits every large integer; the tag has
k ≪ n bits; the running time is 2^(o(n)).

Also Q ⇒ Q′ directly (ignore the tag), consistent with the chain above.

## 5. Script

`priority.py`: the selection rule on random eligibility patterns, 300 runs; checks that the
winner's score is ≤ the loser's and the loss bound of section 1.

## Files

`DONE.md`, `PROGRESS.md`, `priority.py`, `paper/ikw02.*`, and the three given files.
