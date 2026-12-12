# A query barrier for the three thresholds, and the selection step in Lean (working note)

Written 2026-12-12 15:10. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** = arithmetic in base-2 logarithms (`barrier.py`,
under fate); **Lean** = compiled here (Lean 4 with Mathlib, under fate; no `sorry`, no
`native_decide`, standard axioms); "mine" marks my own remarks; "from memory" marks facts
not looked up; **unsure** = not settled. NEXP ⊆ P/poly appears only as a hypothesis of
statements being checked; no hardness hypothesis is used as a premise.

## Verdicts

| item | verdict |
|---|---|
| (c) our 158(d) sentence "the actual words are not the outputs of the optimal search program, so they carry no information about that program" | **overstated; it is a non sequitur.** Correction drafted in section 1 |
| (a) claim 1, the membership-query example | **correct** (proved; arithmetic exact for n = 16, 64, 256). It needs u ≥ 2, i.e. n ≥ 16 |
| (b) claim 2, the ordinary-circuit consequence | **correct** (proved; arithmetic exact) |
| (d) what gates give that queries cannot | one concrete thing (mine, proved under containment): a **universal** search program, the same advice for every dense circuit of the given size and every history, obtained by conditional expectations with a counting circuit. In the query model no program below r − 9n succeeds even once. It does not give the compression by 1/u: **unsure** |
| (e) `concentrate` | **Lean**: proved, compiles without warnings; axioms propext, Classical.choice, Quot.sound. File `lean/Concentrate.lean`; not handed in |

Directions, as in note 158: containment ⟺ the behaviour Σ. Claim 1 shows that no argument
which treats the rows as oracles can exclude the thresholds; it says nothing about Σ for
circuits. Claim 2 is a further consequence of containment; excluding it would also give
NEXP ⊄ P/poly.

## 1. (c) Our sentence in 158(d), and a correction

What I wrote: the earlier words are not outputs of the optimal search program, "so they
carry no information about that program". The conclusion does not follow. The words are
chosen by the history, and a history could in principle correlate them with a short
successful program (for instance each word solves all earlier rows, which is itself
search information about those rows). What I had actually shown is weaker:
1. by legality, every earlier word and everything a program of ≤ n² bits computes from the
   past within 2^(n²) steps is rejected by the current row;
2. the generic enumeration method saves about n bits.
Neither excludes that a longer program extracts its missing k/u bits from the past.

**Draft correction.**
> Correction to 20340771(d). The sentence "the actual words are not the outputs of the
> optimal search program, so they carry no information about that program" is wrong as an
> inference: not being its outputs does not make them uninformative. What our check
> supports is only (i) every earlier word, and every word a program of at most n² bits
> computes from the past in 2^(n²) steps, is rejected by the current row, and (ii)
> enumeration with self-checking saves about n bits. Whether the past can supply the
> missing k/u bits to a longer program was left open by us. Post 20340826 settles it in
> the membership-query model (it cannot); for circuits it remains open.

## 2. (a) Claim 1: the query example

- **Simulation.** At stage i all programs of length < L run for 2^(2n) steps (this covers t₀ and
  the longer clock 2^n·t₀) and all of length ≤ n² for 2^(n²) steps, in search and common-input
  mode. Probes to completed rows get the true values; probes to unfinished rows get zero,
  permanently; every output is made a zero of row i. So each simulated run is the real
  run against the final oracle, and every such program fails at every stage. A
  common-input program is one run; its output is a zero of the first row.
- **Count** (script Q1). 2^(n+L+2n) = 2^(r−6n) exactly for the first term; the others are far
  smaller. Zeros per row are at most that plus r, a fraction below 2^(−6n+1) < 2^(−4n). The next
  history word must avoid the zeros of at most 2^n completed rows: room. ✓
- **K.** There are 2^(r−1−m) middle strings and at most O(2^(r−6n)) touched ones (m = ⌈log₂ r⌉). For an
  untouched K the cells 0K0^m and 1K∗ were never probed, printed or used, so setting the r
  cells 1K∗ of row i to the bits of y_i changes no simulated run (by induction over the
  queries of each run) and no history word. 0K0^m stays a one of every row. ✓
- **Costs.** Hardcoding K gives a common tape, hence a search program, and an exact predictor
  that reads r cells of the current row: r + O(log n) bits, time r. Every program shorter
  than L fails everywhere, and an exact predictor is a search program: all three costs
  lie in [r − 9n, r + O(log n)]. The cutoff (1 − 1/u)·k ≤ r − r/u + O(log n) is below L as soon as
  u ≥ 2. ✓
So on all stages at j = 0 shorter programs have success zero in all three tasks, although
they have the earlier words, the stage index, Z_n and adaptive queries to all rows.
**Correct.** It extends note 131, item 3a (query access is useless at these parameters) to
the threshold statement.

## 3. (b) Claim 2: the circuit consequence

- **Fourth cost.** Pairs (program, cutoff b): the program gets n, Z_n and the history before b
  and prints one word. Adding all pairs with programs of ≤ n² bits to the miss test costs a
  factor T and keeps the fourth cost above n²; the final word with b = 0 keeps it ≤ n^c.
- **Moves.** Successes of a pair are counted on stages ≥ b; restricting to them keeps b before
  the first selected stage. A pair valid for S is valid for a subset. So the product
  argument runs with four costs: at most (4d − 8)·u·ln n moves. ✓ (script Q2.)
- **Groups.** With 2^q groups a group has at least |S|/2^(q+1) stages, and a shorter program with a
  cutoff up to the group's start succeeds on fewer than 2^(−H)|S| stages in all: a fraction
  ≤ 2^(−(H−q−1)) of the group. ✓
- **Sampling.** Fewer than 2^(k+n) pairs; N independent uniform rows of the group are all hit by
  a fixed pair with probability ≤ 2^(−(H−q−1)N); N = ⌈(k + n + 1)/(H − q − 1)⌉ makes the union bound
  < 1 (script Q2: exponent −29 at n = 10⁴, k = n²). The AND of the sample has size ≤ N·n^c and
  rejects at most N·2^(−4n). ✓
- **Statement.** One word, printed by a k-bit program from one prefix before S, is accepted
  by the AND of every group; no shorter program, from any prefix through a group's start,
  is accepted by that group's AND. The prefix does not contain the group's rows, and the
  AND is not an input of any program. ✓
**Correct.**

## 4. (d) Gates against queries (mine)

**A use of gates that queries cannot simulate** (proved under containment).
- Under NEXP ⊆ P/poly the function "description of a circuit D of size ≤ n^c ↦ the first word D
  accepts" is in PSPACE ⊆ EXP, hence has circuits of some size κ(n) = poly(n). (Equivalently:
  conditional expectations bit by bit with a counting circuit.) A program that hardwires
  this circuit finds an accepted word of **every** nonempty D of that size.
- So for every history, every S and every clock ≥ poly: k_search ≤ κ(n) + O(1), with advice
  that does not depend on the history. The legality of the history then says κ(n) > n² at
  these lengths.
- In the query model nothing like this exists: against the adversary of claim 1 every
  program below r − 9n fails at every stage, and the program that succeeds is tied to one
  oracle through K.
So what gates add is **universality**: one piece of advice, a function of the description,
serves all rows. The description is fed to a circuit as data; a query cannot do that.

**What this does and does not give.**
- It bounds k from above by a quantity independent of the history, which the selection
  argument did not provide.
- It does not compress: a refutation needs a program of (1 − 1/u)·k bits succeeding on 2^(−H)
  of S. One would need the universal circuit, or a version of it restricted to the rows
  of S, to be compressible by a 1/u fraction, and I have no argument for that. A circuit
  specialised to the 2^n rows of one history is again a lookup object.
- Other description-based operations I considered give no more: evaluating D on chosen
  inputs is a query; reading the message hidden in the description gives bits chosen by
  the history; feeding the description to Z_n is impossible, since Z_n stops at width √n.

## 5. (e) Lean

`lean/Concentrate.lean`: the statement of proposal 3e4b0f1a4d1b, copied verbatim, with a
proof by contradiction: an induction over j ≤ H builds nonempty u_j ⊆ s with
card s ≤ B^j · card u_j and cost j u_j ≤ a^j · cost 0 s (nonemptiness of the next set follows
from card u ≤ B · card v), and j = H contradicts the floor. Compiled under fate, exit 0, no
warnings; `#print axioms`: propext, Classical.choice, Quot.sound. Their own proof is not
public, so this is an independent proof of the same statement.

## Scripts

`barrier.py`: Q1 the query model; Q2 the circuit consequence. `lean/Concentrate.lean`.
