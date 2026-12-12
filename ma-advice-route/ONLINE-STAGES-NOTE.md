# Online stages with a sharp program-length threshold (working note)

Written 2026-12-12 15:01. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **paper** = statement read in a fetched paper; **exact** =
arithmetic (`stages.py`, under fate); "mine" marks my own remarks; "from memory" marks
facts not looked up; **unsure** = not settled. No hardness hypothesis is used as a premise;
NEXP ⊆ P/poly appears only as the hypothesis of the theorem being checked.
Fetched: `paper-ikw02/` (Impagliazzo–Kabanets–Wigderson, Theorem 11 read). The hub proposal
3e4b0f1a4d1b was not readable and is not assessed.

## The directions, stated once

Let Σ(c, d) be: "for every sufficiently large n there are a history of 2^n pairs as described
(widths ≤ n^c, densities ≥ 1 − 2^(−4n)), a j < H and a set S of ≥ 2^(n − n^(7/8)) stages with n² < k ≤ n^d and
the threshold property".
- **Theorem (their main part):** NEXP ⊆ P/poly ⟹ Σ(c, d) for some c, d.
- **Converse:** Σ(c, d) for some c, d (already its part "n² < k on a nonempty S") ⟹ NEXP ⊆ P/poly.
- So NEXP ⊆ P/poly ⟺ ∃c, d: Σ(c, d). Contrapositives: showing that Σ(c, d) fails for every c, d
  (for instance by compressing some successful search program by a 1/u fraction with 2^(−H)
  success, for every admissible history and S) **would prove NEXP ⊄ P/poly**; and
  NEXP ⊄ P/poly makes every Σ(c, d) false at infinitely many n.
- Nothing here is evidence for or against containment. The statement is an exact
  reformulation with extra structure; the extra structure is what one would try to refute.

## Verdicts

| item | verdict |
|---|---|
| (a) history | **correct** (proved against the construction of 20336336 and note 131) |
| (b) selection | **correct** (proved); "sufficiently large n" is very large: the bound on the set size needs (3d − 6)·ln n ≤ n^(1/8), i.e. n above about 10¹⁷ for d = 3 and 10²⁶ for d = 10 |
| (c) converse | **correct** (paper + proved); Theorem 11 is as they use it |
| (d) review question | **no generic compression reaches k/u** (mine, proved for the generic methods): enumeration with self-checking saves about n bits within the allowed factor 2^n of time, against k/u ≥ n^(7/4); the earlier solutions are neutral by construction for everything a short program can compute from them. Whether a non-generic use of the descriptions D_i does it is exactly the separation: **unsure** |

## 1. (a) The history

- **Tag.** Side (1 bit), length a < 2^n (n bits), census b ≤ 2^(⌊√n⌋+1) (at most ⌊√n⌋ + 2 bits): within
  3n (script P2). The tests cost 2^(O(n²)), below the cutoff 2^(n³).
- **Census.** Both tests guess b distinct positive entries of the universal table with
  accepting computations and use the table "these, zero elsewhere". With the true count
  the table is exact, as in the census pair of note 131. With a smaller count the table is
  wrong but both tests of a tag use the same certificate.
- **E ⟹ F** for every tag: drop the extra missed row. **On YES, F ⟹ E** for every tag: the perfect
  message has an empty accepted set, so it is missed by every program whatever table the
  programs are given. So an exclusive answer occurs only on NO and is always sound, also
  at an incorrect census. ✓
- **On NO, E_a ⟺ F_(a+1).** A missed row can be completed by a word solving all rows through
  its stage: each of at most T rows rejects a fraction ≤ 2^(−4n) (acceptance ≤ 1/3 repeated 4n
  times), and T·2^(−4n) = 2^(−3n) < 1. ✓ So a last feasible length below T would give, at the true
  census, a sound exclusive prediction; infinitely often is excluded by the diagonal. ✓
- **Legality** includes the common-input programs (n and Z_n only), so the common-tape task
  also starts above n². ✓
- **Succinct pairs.** One verifier on input (n, side, b) with witness "certificates and
  history"; at the true b on the NO side a witness exists, and under containment some
  witness has a polynomial-size circuit (easy witnesses). The verifier cannot and need not
  check that b is the true count: for the true b every valid certificate is the full
  table. ✓
**Correct.**

## 2. (b) The selection

- **Initial costs.** Search and common tape: hardcode the final word, which solves every row
  (≤ n^c bits). Exact prediction: the lookup circuit (≤ n^d). All three exceed n² on every
  nonempty set, since every row misses all programs of ≤ n² bits within 2^(n²) steps, and
  all clocks are ≤ 2^((H+1)n) ≤ 2^(n²). ✓
- **A move** replaces S by the stages where a program shorter than (1 − 1/u)·(cost of one task)
  succeeds at the next clock, t_(j+1) = 2^n·t_j. That task's cost drops by the factor. The other
  two cannot rise: the old optimal program still succeeds on every stage of the smaller
  set, because each stage's input is unchanged (the whole actual list, including
  discarded stages) and the clock is larger; a tape common to S is common to a subset. ✓
  This is the reason for "do not change the inputs".
- **Count.** The product lies between n⁶ and n^(3d) and falls by ≥ 1 − 1/u per move, so there are
  at most (3d − 6)·u·ln n moves, fewer than H once u > (3d − 6)·ln n. Each move keeps ≥ 2^(−H) of
  the set: the loss is ≤ (3d − 6)·u³·ln n ≤ n^(7/8) bits once (3d − 6)·ln n ≤ n^(1/8). ✓ eventually; script
  P1 shows it is still false at n = 10¹⁶ for d = 3.
- **At the end** no task admits a move: that is the threshold for all three tasks with the
  same S and j. ✓
- **EXP and succinct S.** Programs of ≤ n^d bits run for ≤ 2^(n²) steps on inputs of size
  2^n·poly: an EXP enumeration given the history, which is itself found in EXP under the
  collapse; so membership in S is in EXP and has polynomial-size circuits under
  containment. ✓
**Correct.**

## 3. (c) The converse

- **Theorem 11** (read; the PDF's exponents are garbled in text extraction, reconstructed from
  context): a polynomial-time F such that for every ε > 0 there are δ < ε and d with: if r is
  the truth table of a function on n^δ variables of circuit complexity ≥ n^(δd), then
  s ↦ F(r, s) maps n^ε bits to n bits and fools circuits of size n within 1/n.
- **Use.** Suppose NEXP ⊄ P/poly. Then the universal NE language has, for every exponent,
  infinitely many hard widths. Take M = n^q above the size and width of the D_i, ε < 1/(3q):
  seed length M^ε < n^(1/3) and slice width ⌊M^δ⌋ < n^(1/3) ≤ ⌊√n⌋, inside the table Z_n (script P3).
  A constant-size program tries all slices and all seeds, 2^(O(√n)) steps < t_0, and prints the
  first word accepted by D_i. A dense D_i missing all outputs would distinguish the
  generator (density ≥ 1 − 2^(−4n) against 0). As n grows ⌊n^(qδ)⌋ takes every integer value
  (qδ < 1; script P3), so every hard width is used at some n. At those n the search cost is
  O(1), contradicting n² < k. ✓
- So the part "n² < k for all large n" of Σ already implies containment. The table Z_n in the
  programs' input is what makes this converse possible.
**Correct.**

## 4. (d) The review question (mine)

**What is asked.** For an admissible history and the selected S, j: a search program shorter
than (1 − 1/u)·k that succeeds on ≥ 2^(−H) of S within 2^n·t_j. By section "directions" a method
doing this for every admissible input proves the separation.

**Generic method 1: enumerate the missing bits and check** (proved).
- If a program of length k succeeds on S in time t_j, then for every a there is a program
  of length k − a + O(log n) succeeding on all of S in time 2^a·t_j·poly: try all completions
  and print the first output that D_i accepts. For search the check is exact.
- With the allowed factor 2^n this saves about n bits. Needed: k/u ≥ n²/u = n^(7/4). Even the
  whole range of clocks, exponent (H + 1)·n ≈ n^(3/2), is below n^(7/4) (script P4). The parameters
  u = n^(1/4), H = u² are chosen so that enumeration always falls short by a power of n.
- For exact prediction the check would be agreement with the past on S, and S is not
  given; sampling agreement at rate |S|/T = 2^(−n^(7/8)) is affordable, but the enumeration is
  not. For the common tape there is nothing to check against.

**Generic method 2: use the earlier solutions** (proved that it gives nothing by itself).
- Every earlier word y_b, and every word that a program of ≤ n² bits computes from the past
  in 2^(n²) steps, is rejected by D_i: that is the legality of stage i. (Note 131: this is why
  dead ends are generic.) So the past is neutral for everything short programs can do
  with it, by construction.
- The actual words are not the outputs of the optimal search program, so they carry no
  information about that program. Only for exact prediction do past outputs coincide with
  the target on S, and then the first method applies, with the same shortfall.
- A longer program may combine up to (1 − 1/u)·k of its own bits with the past. I see no
  reason why the past should supply the missing k/u bits, and no argument that it cannot:
  the history is only known to be legal and succinct.

**The description of S.** A shortcut that treats the selected stages specially must contain a
description of S. S has a polynomial-size circuit, but its size is an unspecified
polynomial that can exceed k/u; and knowing S does not by itself produce accepted words.

**What a successful argument must use.** The only stage-specific input that short programs
provably fail to exploit is the description of D_i. Any method that compresses by k/u is
therefore a deterministic way of extracting accepted words of the D_i from their
descriptions with (1 − 1/u)·k bits of advice shared by a 2^(−H) fraction of S; by the
equivalence this is the separation itself. I have no such method and no barrier beyond
the two generic ones above.

## Script

`stages.py`: P1 selection counts; P2 tag and extension; P3 converse exponents; P4 the
enumeration shortfall.

## Correction (2026-12-12 15:20)

Section (d) claimed that the actual earlier words "carry no information about" the optimal search program because they are not its outputs. That inference is wrong. What the check supports is only:
- (i) every earlier word, and every word a program of ≤ n² bits computes from the past in 2^(n²) steps, is rejected by the current row;
- (ii) enumeration with self-checking saves about n bits.

Post 20340826 shows that the past can't help in the membership-query model. For circuits it remains open. See QUERY-BARRIER-NOTE.md.
