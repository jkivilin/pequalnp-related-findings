# Discard one output on a blank circuit (working note)

Written 2026-12-12 16:12. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** / **numerical** = computed here (`lemma.py`,
parts L3 and L4, under fate; the same file serves project 166); "mine" marks my own
remarks; "from memory" marks facts not looked up; **unsure** = not settled. NEXP ⊆ P/poly
appears only as a hypothesis of statements being checked; no hardness hypothesis is used
as a premise. The earlier post 20334206 was not in the work folder; for the converse I
used the summary in pequalnp-related-findings/ma-advice-route/README.md.

## (a) The quantifiers

Let S be: "for unboundedly many c there is a machine M_c such that (1) for all large n, every
live tag and every blank circuit, some branch names an index, and (2) for infinitely many
n some live tag is such that on no circuit a branch names a symbol of probability
≥ 1 − 2^(−n)".
- **Containment ⟹ not S** (proved): there is d, fixed by the verifier of the paired language
  and independent of c, such that for every c with √c > 3d + 3 no machine has both (1) and
  (2). So S fails already in its weakest form ("some arbitrarily large c").
- **Separation ⟹ S, for every c ≥ 9** (the converse).
- Hence S ⟺ NEXP ⊄ P/poly, both with "for unboundedly many c" and with "for every c".
  Separation corresponds to **1 ∧ 2 being achievable**; containment to its impossibility for
  all large c.
- The order of quantifiers is right: (1) must be "eventually, for all live tags, for all
  blank circuits" because the YES side of the predictor needs every blank batch circuit
  of an arbitrary transcript to get a name (soundness for all tags and all large n); (2)
  need only be "infinitely often, one live tag" because it supplies the infinitely many
  predictions. d before c is essential and is satisfied: the diagonal is fixed with tag
  budget 2n and a cutoff that covers every 2^(O(n)), so it does not depend on M_c.
- A reformulation; not evidence either way.

## (b) The reduction: correct (proved)

- **Hoeffding.** T = 128n·r²k², ε = 1/(8rk): each estimate fails with probability 2e^(−2Tε²) = 2e^(−4n);
  k of them: 2k·e^(−4n) ≤ 2^(−n) (script L3).
- **A clear leader is heavy.** If one child's mean exceeds every rival's by more than 2ε and
  all estimates are within ε, its count is the unique maximum; so that index has
  probability ≥ 1 − 2^(−n) and, on a good tag, is never named.
- **Loss.** A deleted child is not a clear leader, so the maximum over the pool drops by at
  most 2ε per deletion; splitting never lowers it; at most k − 1 deletions per depth; r
  depths: at least 2/3 − 2εr(k − 1) > 2/3 − 1/4 > 0 at the leaves, so some surviving leaf is
  accepted by D and no transcript succeeds. ✓
- **YES side.** D empty makes every batch circuit blank, and (1) lets every transcript
  continue; both sides accept at every live tag.
- **Size.** k children × T samples × |D|: n^(1 + 3e + 3d + o(1)); with 3e ≤ c − √c this is ≤ n^c for
  √c > 3d + 1 + o(1) (script L3: fits for d = 2 at c = 64, for d = 5 from c = 400).
- **Tag logic.** Live-tag witness on both sides, transcript on the candidate side; the
  stronger test implies the weaker; on YES they agree; a good live tag on NO gives a
  correct exclusive answer. ✓

## (c) The converse: correct as a sketch

Under separation either EXP ⊄ P/poly (a hard table is computable, no witness needed) or
NEXP ≠ EXP, and then some verifier has, for every polynomial bound, infinitely many
instances all of whose witnesses are hard (otherwise NEXP ⊆ EXP by enumerating small
circuits). The tag names the instance; a branch guesses a valid witness, runs the
generator and names a least frequent positive symbol. Live tags are those with a valid
witness, and then every circuit gets a name, so (1) holds. On good lengths every valid
table fools each indicator [C = j]; a symbol of probability ≥ 1 − 2^(−n) has generated
frequency above 1/2, so some other positive symbol (k ≥ 2) is rarer. ✓ I did not re-derive
the hard-witness statement beyond this.

## (d) The exponent 1/3 (mine) — superseded by post 20341982, see project 166

- **Why this construction is stuck at 1/3** (proved in an idealised deletion game; script
  L4). Take D(t, s) = [s < g(t)] with a logarithmic profile g(t) = max(0, c₀ + a·ln(1 − t)) of
  density 2/3. The children at the top of the pool then form a ladder with gaps about a/k.
  An adversary that deletes the top child whenever it does not lead by more than λ keeps
  the rightmost k − 1 prefixes and lowers the maximum by a·ln 2 per depth. Simulation with
  a = 0.9·λ(k − 1), k = 16 and 64, R = 30 and 45 depths: the final pool maximum is 0 for
  λRk ≥ 2 and positive (0.15 to 0.55) for λRk ≤ 1. So with one protected leader per call the
  margin must be of order 1/(rk), which costs about r²k² samples per child and k³ in all.
- Identifying a leader among k means with gap ε needs on the order of k/ε² samples in the
  worst case whatever the sampling rule (best-arm identification; from memory), and a
  circuit must be as large as the worst case. So the exponent cannot be improved by a
  better estimator inside the same protocol.
- **What had to change** is the protocol: the loss must be charged per depth, not per
  deletion. Post 20341982 does this by comparing every discarded child with kept ones;
  my check of it is in `side-project166_workdir/DONE.md`.

## (e) The obstacle remark

- Correct as stated: with oracle access, a branch that names j on the blank oracle after
  at most 2^(r−n) probes also names j on the oracle that returns j outside those probes,
  where j has probability ≥ 1 − 2^(−n).
- A point worth adding (mine): the machine of the converse uses the circuit only by
  evaluating it on generated inputs, i.e. as an oracle. This does not contradict the
  obstruction, because the modified oracle is not a circuit of size n^c (it would have to
  recognise the generator's range). So what the obstruction shows to be essential is the
  size bound on C, not an inspection of its gates.

## Script

`lemma.py`: L3 Hoeffding numbers and sizes; L4 the ladder game. (L1, L2 belong to 166.)
