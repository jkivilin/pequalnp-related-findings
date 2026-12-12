# The selector and compressor criteria against quantified derandomization (working note)

Written 2026-12-12 17:23. Nothing was posted. Status words: **read** = statement read today in the
fetched paper (`paper-tell-1709.07635/`, `paper-chen-tell-tr18-199/`; proofs not checked);
**memory** = from memory, not verified; **proved** = short argument given here (paper, not
machine-checked); **exact** = arithmetic in `table.py` (under fate); "mine" marks my own
reading. No hardness hypothesis is used as a premise; "NEXP ⊆ TC⁰" appears only inside
quoted conditional statements. Williams's ACC paper was not re-fetched (the brief lists
it); what I say about the algorithmic method is **memory** or quoted from Chen–Tell.

## Verdict

- Tell's algorithm does **not** give a selector or compressor in the regime the reductions
  need. The miss is in the number of exceptional inputs, by an exponential margin, not
  in the wire count.
- The only known way to close that miss is error reduction inside sparse threshold
  circuits, and that is exactly Chen–Tell's bootstrapping. So the gap is the Chen–Tell
  gap: wire exponent 1 + c^(−d) with c > 30 known, c < 1.618 needed.
- If it closed, the consequence is NEXP ⊄ TC⁰ (Chen–Tell Corollaries 5 and 45), not
  NEXP ⊄ P/poly.
- Most of pjscruggs's relaxations (nondeterminism, short advice, one-sided "accept on
  the all-accepting circuit") are already in Chen–Tell's Corollary 45. Two are not:
  "infinitely often" and the compressor form. I found no use for either against Tell's
  algorithm.
- So the outcome is the expected one from 175: a clear statement of the gap, no new bound.

## 1. The literature statements (read)

- **Tell, Theorem 5.1 / 1.1.** Linear threshold circuits on n inputs, depth d, n^(1+ε) wires.
  Deterministic, time n^(O(log log n)²). Accepts if C accepts all but B(n) inputs, rejects if C
  rejects all but B(n), with B(n) = 2^(n^(1−δ))/10 and δ = d·30^(d−1)·ε. With ε = 2^(−10d): B(n) > 2^(n^(1−1/5d)).
  (Script P1: δ < 1/(5d) for d = 1..40.)
- **Tell, Theorem 1.2 / 6.10, Corollary 1.3.** An algorithm of the same kind for n^(1+O(1/d)) wires,
  B(n) = 2^(n^(1−1/5d)), time 2^(n^(1/4d)), gives standard derandomization (2/3 against 1/3) of
  polynomial-size threshold circuits in time 2^(m^(1−Ω(1))), hence NEXP ⊄ TC⁰.
- **Chen–Tell, Theorem 4, Corollary 5.** For any fixed 1 < c < φ = 1.618…: quantified
  derandomization of depth-d TC⁰ with n^(1+c^(−d)) wires and B(n) = 2^(n^(1−c^(−d))) in time 2^(n^(o(1))), for
  all large d, gives standard derandomization of TC⁰ in time 2^(n^(o(1))), hence NEXP ⊄ TC⁰. They
  restate the known algorithm as: c > 30, δ = (d/30)·(30/c)^d. (Script P2: this δ stays below 1
  for all depths exactly when c > 30.)
- **Chen–Tell, Corollary 45.** It suffices that, *assuming NEXP ⊆ TC⁰*, for every d there is a
  nondeterministic machine with n^ε bits of advice and time 2^(n^(o(1))) that accepts (on some
  branch) every circuit accepting all inputs and rejects (on all branches) every
  circuit rejecting all but 2^(n^(1−c^(−d))) inputs.
- **Chen–Tell, Theorem 8.** The tool: an extractor for min-entropy n^(1−exp(−d)) computed on all
  seeds by a uniform depth-d TC⁰ circuit with n^(1+c^(−d)) wires, any c < φ.

## 2. The criteria in the same units (mine)

Selector of 20341982 (model of 20341878): input (1^n, tag of ≤ n bits, circuit of
description length and width ≤ n^c), nondeterministic, time 2^(O(n)) per branch. Write
W = n^c for the number of circuit inputs. Then:

| | Tell gives (read) | Chen–Tell needs (read) | the reduction needs (mine) |
|---|---|---|---|
| class | threshold circuits, depth d | TC⁰, depth d | general circuits; a class C version needs the test circuits in C |
| wires | W^(1+ε), ε = 2^(−10d) (in general c^(−d), c > 30) | W^(1+c^(−d)), c < 1.618 | up to W; by padding the verifier's tape the test circuit has wire exponent 1.0000 (script P3) |
| exceptional inputs, log₂ B | W^(1−δ) | W^(1−c^(−d)) | W − n = W − W^(1/c) |
| time | W^(O(log log W)²), deterministic | 2^(W^(o(1))), nondeterministic | 2^(O(W^(1/c))), nondeterministic |
| advice | none | W^ε | W^(1/c) (the tag) |
| completeness | two-sided | accept when C accepts everything | output on every blank circuit, every live tag |
| frequency | all n | all n (as stated) | infinitely many n, one live tag |
| output | one bit | one bit | one bit (selector, k = 1 case) up to k − 1 bits with disjoint images (compressor) |

- **Test circuits (proved, simple).** A batch circuit of 20341982 is k·128n·r² independent
  copies of the verifier's rejection circuit D (r tape bits, size ≤ n^d) under counting and
  one comparison. In threshold-circuit terms: depth(D) + 1 or + 2 (a single threshold
  gate compares two counts), wires = copies × wires(D) + O(copies). Independent sampling
  does not raise the wire exponent, and dummy tape bits lower it to 1. The mask lookup
  of 20342813 is a table read; with unbounded fan-in it is depth 2 to 3 and has as many
  wires as table bits (the constant 1/2 there is specific to the fan-in-2 gate list).
- **Where it fails.** The promise is density ≤ 2^(−n) against ≥ 1 − 2^(−n): the exceptional set has
  log₂ B = W − n. Tell needs log₂ B ≤ W^(1−δ), that is, an error exponent of W − W^(1−δ) bits where the
  test circuit has n = W^(1/c). Padding makes this worse, since each dummy bit doubles B.
  (Script P3, e.g. n = 2²⁰, W = 2¹⁶⁷: have an error exponent of 2²⁰ bits; Tell at depth 2
  needs about 0.007·W ≈ 2¹⁶⁰.)
- **Closing it.** Replace independent sampling by an averaging sampler with error set
  2^(W^β), computed within W^(1+ε) wires. That is Chen–Tell's Theorem 43/44 route, and their
  sampler needs wire exponent 1 + c^(−d) with c < φ, where Tell's algorithm has c > 30. So the
  miss, after the best known conversion, is the factor (30/1.618)^d in the excess wire
  exponent (script P2: 347 at d = 2, 2.2·10⁶ at d = 5).

## 3. Answers to the brief's questions

1. **Does Tell's algorithm give a selector or compressor in the required regime?** No. As
   a decision procedure it is a selector (and a one-bit compressor) only for circuits
   far sparser in exceptional inputs than the test circuits.
2. **Is the gap inside Chen–Tell's bootstrapping range?** It *is* that range: an algorithm at
   c < φ would give the TC⁰ selector for all polynomial sizes through their Theorem 4,
   since pjscruggs's promise is a special case of the 2/3-against-1/3 promise.
3. **What would follow?** NEXP ⊄ TC⁰, direction "algorithm ⟹ lower bound" (read: Corollary 5).
   Not P/poly: for general circuits the 2^(−n) promise is only cosmetically different from
   the standard one (majority of O(n) copies; proved, Chernoff), and the general-circuit
   criteria are equivalences with NEXP ⊄ P/poly of the Impagliazzo–Kabanets–Wigderson
   kind (memory for the IKW statement; the equivalences themselves were checked in
   165, 166).
4. **Do the relaxations help?**
   - Nondeterminism, advice and one-sided completeness: already in Corollary 45 (read).
   - Infinitely often: not in Corollary 45 as stated. It comes from pjscruggs's paired
     priority diagonal, checked by us only for general circuits. Whether that diagonal
     can be run with TC⁰ test circuits is **unsure**: the verifier D is a general circuit,
     and replacing it by a TC⁰ circuit needs a verified guess, which in the literature
     costs a satisfiability-type check or a PCP with simple queries (memory:
     Santhanam–Williams, Ben-Sasson–Viola; both cited by Chen–Tell for this step).
   - Compressor form: genuinely weaker than deciding, and not in the papers read. But
     Tell's algorithm produces, per restriction, one threshold function that is
     1/10-close to the restricted circuit (read: Proposition 5.2); I see no way to turn
     that into a short string with disjoint images in a wider regime. **unsure**, no
     partial result.

## 4. What this means for the programme (mine)

- In the literature's terms, pjscruggs's criteria are nondeterministic, advice-taking,
  infinitely-often derandomization at subexponential time, with two extra relaxations.
  For general circuits that family is known to be equivalent to the separation, which
  is consistent with every equivalence we checked.
- The restricted-class version leads straight into a studied gap (c > 30 against c < 1.618)
  where the authors believe the known techniques stop. I would not start a project on
  closing it.
- The one question that is specific to pjscruggs's work and still open here: a
  compressor (not a decider) for a restricted class where no decider is known. Our
  174 and 176 notes are instances for affine and quadratic samplers; for threshold
  circuits I have no candidate.

## Script

`table.py`: P1 Tell's δ against 1/(5d); P2 the constant 30 and the bootstrapping constant;
P3 width, wire exponent and exceptional sets of the batch circuits.

## Remark (2026-12-12 17:55)

Where the text says that δ stays below 1 at all depths "exactly when c > 30", the precise threshold is c ≈ 30.37. The maximum over d of d·(30/c)^d/30 is about 3.7 at c = 30.1 and about 0.37 at c = 31. Nothing else depends on this.
