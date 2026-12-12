# Nearly every wire bit can matter (working note)

Written 2026-12-12 18:39. Nothing was posted. A focused check of the two things asked (the two-colour
rewrite and the size-uniformity step), with a light check of the rest. Status words:
**proved** = short argument re-derived here (paper, not machine-checked); **exact** =
simulated or enumerated here (`wire.py`, under fate); **light** = read through, not
re-derived in detail; "mine" marks my own remarks. The main claim is conditional on
NEXP ⊆ P/poly (it is a consequence of containment, not a premise of ours) and
one-way. Williams's Theorem 3.1 is used as read in project 169.

## Verdicts

| item | verdict |
|---|---|
| (a) the two-colour rewrite | **correct** (proved; exhaustive at 8 chains, end to end at 65,536 chains) |
| (a) the switch count L·(1 − O(log log L/log L)) | **correct** (proved; the loss is about 1.2 to 1.5 times log log L/log L in the table below) |
| (a) the counting step and the mod-q/Vandermonde programming | **correct** (proved; worst case checked for P = 5..199; end to end at P = 5, q = 32) |
| (b) size uniformity | **no circularity** (proved): verifier → lookup exponent → B → then a. One wording point about the "universal circuit" below |
| the conditional lower bound as a whole | **correct as far as checked** |
| (c) the unconditional control | **not shown as written** (mine): hardwiring n² tapes of R bits needs n²·R configuration bits, more than P. A fingerprint version works for a density notion of "near-one" |

## 1. (a) The rewrite

- **Template.** Chain c on layer l is the gate at an address whose low log M bits are c; its
  colour is the parity of c; it holds the constant "colour": OR(0, 0) = 0, AND(1, 1) = 1.
- **One flip.** Flipping one low bit of one operand pointer changes c to c ⊕ e_b on the
  preceding layer: same layer because the layers are aligned to multiples of M,
  opposite parity, so opposite colour and (if that chain is intact) opposite value.
  OR(0, 1) = 1 and AND(1, 0) = 0, and the new value then persists down the chain. ✓
- **Same colour.** If all modified chains have one colour, every chain of the other
  colour is untouched, so each flip reads an intact value; unmodified chains of the
  chosen colour read only themselves. ✓
- Script W1 (8 chains, 2 layers, exhaustive): all 96 single flips change exactly their
  chain's end value; all 57,122 choices of at most one flip per chain within one
  colour change exactly the chosen chains. With two flips in chains of different
  colours, 576 of 4,608 pairs fail to give the two intended changes, so the rule is
  needed.
- **Count.** With G gates, pointer width w ≈ log G and M ≈ G/log G chains, the switches are
  2·log M of the 2w + O(1) bits of each gate: a fraction 1 − O(log log G/log G). The universal
  circuit and decoder take R·poly(n, log R, P) gates, a fraction n^(−(g − O(√g))) of the list. ✓
  Script W4: switch fraction 0.871, 0.951, 0.988, 0.998 for G = 2⁶⁰, 2²⁰⁰, 2¹⁰⁰⁰, 2¹⁰⁰⁰⁰.
- **Counting.** More than (4/P)·T unread switches; one colour has more than (2/P)·T; a trigger
  holds T/q³ switches in all, so that colour has unread switches in more than 2q³/P
  triggers. (This does not need the two colours to be balanced inside a trigger.) If
  fewer than P groups had ≥ q free triggers, there would be fewer than P·q² + q·q ≤ 2q³/P
  free triggers, since q ≥ P². ✓ (Script W2: worst arrangement for P = 5..199.)
- **Programming.** A group with ≥ q free triggers can take any weight 0..q−1, so any symbol
  of GF(q); P such groups and distinct α_j give an invertible Vandermonde system, so the
  P sums are arbitrary field elements and their ℓ-bits arbitrary. The template gives
  weight 0 everywhere, so configuration zero. ✓
- Script W3 (P = 5, q = 32; 32,768 triggers, 65,536 chains, 4.2 million switches; a random
  reader and two readers that read whole triggers and leave just over 4/P unread):
  a random 5-bit configuration is programmed by flipping 68 to 116 unread switches;
  the modified gate list is evaluated and decodes to the target, six runs.
- **Why it gives the bound** (proved). A successful path on the template reads a fixed
  set of bits. If more than a 4/P fraction of switches is unread, the configuration
  can be set to any value without changing a read bit. If the programmed circuit
  also answers 0 on every queried tape, the path replays and returns the same y.

## 2. (b) Size uniformity

- **Order.** One verifier takes n, the machine code, the tag, R, L, P in binary and the
  probe budget, builds the template itself and checks the path with cutoff 2^(n²). Its
  input has length O(n) plus the code, whatever a is, and R = n^a ≤ 2^n is a legal binary
  input. So Williams's theorem gives a lookup of size n^e with e fixed before a. ✓
- **Fingerprint.** x ↦ Σ x_k·σ^k over GF(2^t): two tapes collide for at most R − 1 seeds; fewer than
  2^(2n²) pairs; t = 2n² + log R + 1 = O(n²) leaves a collision-free seed. ✓
- **Matching index.** The map from a fingerprint to the index of the listed tape with
  that fingerprint is computed by one exponential-time procedure on (lookup circuit,
  R, seed, fingerprint), of input length poly(n) with exponent depending on e only. Under
  containment it has circuits of size n^(B′), B′ fixed before a. ✓
- **The programmed circuit.** A(i, x) = y_i·[x ∉ S]: fingerprint x; get the candidate index; compare
  x with the candidate tape using R copies of the lookup; multiply by y_i from the
  lookup. Parameters: the lookup circuit, the index circuit and the seed, n^B bits
  with B fixed before a. P = n^⌊√g(a)⌋ exceeds that for large a. ✓
- **Forbidden output.** The programmed circuit is 0 on S and equals y elsewhere, so y has
  at most |S| ≤ 2^(n²) ≤ 2^(n^(g(a))) exceptional tapes. The path replays and returns y. ✓
- **No circularity**: nothing fixed before a (e, B′, B) depends on a, R, L or P; the template
  depends on them but is never an input. Same pattern as 169, 173 and 180.
- **Wording point (mine).** "An ordinary universal circuit" cannot mean a universal circuit
  for circuits of size P: the programmed A must read all R tape bits and uses R
  copies of the lookup. What works, within the stated cost R·poly(n, log R, P), is a fixed
  architecture (fingerprint of x; a configured index circuit; R copies of one
  configured lookup circuit; comparison) whose configured parts are evaluated
  universally. The post's cost figure matches this reading.

## 3. (c) The unconditional control (light; mine)

- As written ("simply hardwire those tapes and compare") the programmed circuit needs
  the n² queried tapes, n²·R bits. The configuration has P = n^⌊√g(a)⌋ < R bits, and the scheme
  cannot give more than about (R·n^(g(a)))^(1/6) bits (q³ triggers with q ≥ P²). Without containment
  there is no small lookup for the tapes, and a machine with unbounded computation
  can query incompressible ones. So this step is **not shown**.
- What does work: hardwire a seed and the n² fingerprints, O(n²·t) bits, and output
  [fingerprint of x is not listed]. That circuit is 0 on the queried tapes and 1 on all
  but an n²·2^(−t) fraction. So the control holds if "near-one" means density, not "at
  most 2^(n^(g(a))) exceptional tapes".

## 4. Direction (mine)

The bound says that a selector must essentially read its input on the template: it
rules out sublinear-probe algorithms under containment, and under separation the
generator needs no probes at all. It is a statement about one access model and does
not restrict algorithms that read the whole circuit, which is the case that matters.

## Script

`wire.py`: W1 exhaustive rewrite; W2 counting; W3 end to end; W4 switch count.
`lemma_core.py`: field arithmetic (from project 174).
