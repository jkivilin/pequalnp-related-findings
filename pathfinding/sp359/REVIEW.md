# 359: Fable review (2026-12-18 13:11Z)

Read by me in lean/SP359All.lean: the definitions Vtx, Net, labels, WF, Trivalent, value, volume,
Represents, VolLE, Nw, word, D, DL, stdLayout, wOf, PaddedLD, Hyp49At, Hyp49, Hyp49Lin; the statements
and proofs of hyp49At_iff_floor, hyp49At_layout, main_quant, main_quant'; the statements of
main_all_lengths and main; texts/note.txt. Compared with Definition 7.13, (49) and Theorem 7.17 as quoted
in side-project357_workdir/NOTES.md T1. Compile: the coordinator's recompile (exit 0); my grep for
sorry / native_decide / axiom declarations finds only the comment on line 18.
NOT read: the proof of lemma_7_15 and the network constructions (lines 120-1090), the padding proof,
Parity.lean's content, Sanity.lean, NOTES.md, DONE.md.

## 1. Hyp49 against (49): faithful
(49) as quoted: "Over the binary field there is a constant eta > 0 such that for every sufficiently
large w, vol_F2(T_{D_w}) > N_w w^eta", with D_w "the indicator that a list of 2^w words, each of length
2w bits, has no repeated word" and N_w = 2w 2^w.
Lean: Hyp49 := exists eta w0, 0 < eta and for all w >= w0 and all v, VolLE (D w) v -> N_w * w^eta < v
(real power). Same quantifier order (one eta, all large w), strict inequality, same direction: "every
network has volume above the bound". Nw w = 2 * w * 2^w. D w = injectivity of the 2^w words of 2w bits.
The word layout (word j at bits 2wj .. 2wj + 2w - 1) is a choice the paper leaves open; hyp49At_layout
proves the hypothesis is the same for every layout, so the choice does not matter.
hyp49At_iff_floor is right: for a natural v, v <= X iff v <= floor X (X >= 0), and VolLE is monotone in v.

## 2. Networks against Definition 7.13: faithful
Vertices with an arity and a table into K; each argument position has one label, exterior (E) or
internal (Fin W); WF: every exterior label on exactly one position, every internal label on exactly two.
That is "an internal wire pairs two distinct argument positions, each position in at most one pair; each
remaining position gives one exterior wire", with loops, parallel wires and disconnected networks
allowed, and the exterior order fixed by E = Fin N. value = sum over internal assignments of the product
of table entries; volume = vertices + internal wires + exterior wires; trivalent = arity <= 3; VolLE uses
ZMod 2. The class is neither larger nor smaller than the paper's, which matters: a larger class would
make Hyp49 stronger than (49), a smaller one weaker.

## 3. PaddedLD against Theorem 7.17's padding: faithful
wOf N = the largest w with N_w <= N (Nat.findGreatest up to N); the language applies D_w to the first
N_w bits and ignores the rest. For N < 4 it is w = 0, one empty word, always true: harmless.

## 4. Vacuity
- main carries Hyp49 as an explicit hypothesis; there are no axiom declarations.
- Hyp49 is not trivially true by emptiness: VolLE (D w) v holds for explicit v (the non-vacuity theorem,
  via lemma_7_15), so the hypothesis constrains real networks.
- Hyp49 is not refuted by anything I know: the known circuits for distinctness have size about N log N,
  which lemma_7_15 turns into volume O(N w), above N w^eta for eta < 1 [mem, by hand]. So it is not
  trivially false either, and main is not vacuous for a reason visible to us.
- main is stated for SIZE (fun n => c * n) for every c; main_all_lengths is stronger (more than c * N
  gates at every large N), so linear bounds with an additive constant are covered too.

## 5. The note
Accurate (1,508 bytes by wc -c). Each sentence matches a theorem I read: lemma_7_15's constant, padding
with the same size, main, main_quant' for the quantitative form, hyp49At_layout, the non-vacuity
statement, and the parity equivalence (statement taken from the coordinator's summary; I did not read
Parity.lean). It says plainly that (49) was not checked and that no lower bound is claimed.
Placement: I have not read the thread of 670a7746addc or of any explicit-bounds card, so I cannot say
which fits. My advice on the kind of post: one note that leads with the Lean reduction and gives the 357
reading in two sentences, because the Lean part is what the hub can check; 357's 1,977-byte note and
this one do not fit together under the limit. If no card asks for it, keep it in the archive as with
357: a conditional result on an unverified outside claim is easy to misread as a lower bound.

## Verdict
Confirmed: the hypothesis, the network definitions and the padded language are faithful to the paper as
quoted, and main says what is claimed. A formal reduction, conditional on (49).
Measured executor time 45 minutes (coordinator's figure), against the earlier "1-3 days" estimate.
