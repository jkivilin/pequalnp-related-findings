# One loss per depth, and a compression consequence (working note)

Written 2026-12-12 16:12. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **paper** = statement read in the fetched paper; **exact**
= computed here (`lemma.py`, under fate); "mine" marks my own remarks; **unsure** = not
settled. NEXP ⊆ P/poly appears only as a hypothesis of statements being checked; no
hardness hypothesis is used as a premise. Fetched: `paper-dell-tr14-075/` (Dell, Section
3.3, Lemma 10 read). Their Lean proof of the lemma is not public and is not assessed.

## Verdicts

| item | verdict |
|---|---|
| (a) the finite lemma: 3\|S\| ≤ \|U\| + 8k² with witnesses inside S | **correct** (proved; exact on 18 instances with k = 2, 3) |
| (b) the application and the exponent k = n^(c − g(c)) | **correct** (proved). It supersedes 165(d): the loss is now per depth, which is the change the old construction needed |
| (c) the compression consequence and its quantifiers | **correct** (proved), with (i) read as "for all large n, every live tag, every identically zero circuit" and (ii) as "for infinitely many n, one live tag". The direction is right: such a compressor ⟹ NEXP ⊄ P/poly; and separation supplies one, so it is again an equivalence |
| (d) producing collisions through the common circuit | an unconditional collision argument for all compressors would prove NEXP ⊆ P/poly, and a compressor without collisions proves the separation; I see no partial result on either side: **unsure** |

## 1. (a) The finite lemma

- If m = |U| ≤ 4k², S = U works: 3m ≤ m + 8k².
- Otherwise group the k-sets by what remains after removing the designated point. There
  are C(m, k) sets and C(m, k−1) possible remainders, so **some** group has at least the
  average (m − k + 1)/k > 4k − 1 > 3(k − 1) members (the post says "the average group size";
  what is used is a group of at least that size, counting empty groups in the average).
- Its sets are T ∪ {w} with distinct w ∉ T. Recursing on U ∖ W gives S′; S = S′ ∪ T has
  3|S| ≤ |U| − |W| + 8k² + 3(k − 1) < |U| + 8k². T avoids W, so it lies in the smaller ground set.
- Witnesses: T itself for the points of W; the recursive witnesses, which lie in S′ ⊆ S, for
  the others. ✓
- Script L1: the recursion run on random, "largest element" and hashed f, for k = 2 with
  |U| = 17, 25, 40, 60 and k = 3 with |U| = 37, 45: the bound holds and every discarded point
  has a (k − 1)-set inside S that designates it.
- Dell's Lemma 10 (read): a hypergraph tournament on V has a dominating family of at most
  t·log|V| sets of size t − 1. The post's variant trades the logarithm for a set S that is a
  constant fraction of U but contains all witnesses, which is what the application needs.

## 2. (b) The application

- Pool ≤ 8k² prefixes, at most 16k² children; the lemma gives S with |S| ≤ (16k² + 8k²)/3 = 8k²,
  so the invariant is kept.
- YES side: all batch circuits are blank; property (1) gives each k-batch a nameable
  index, which defines f; the lemma supplies S and one batch per discarded child. Only
  those batches are guessed and run.
- NO side on a good tag: a discarded x was named on the batch T ∪ {x}, so it is not a clear
  leader there: with accuracy 1/(8r) (128n·r² suffixes, failure 2k·e^(−4n) ≤ 2^(−n)) some t ∈ T has
  F(t) ≥ F(x) − 1/(4r), and t is kept. So the maximum falls by at most 1/(4r) per depth,
  1/4 in all, and stays ≥ 2/3 − 1/4 > 0: some surviving leaf is accepted. ✓
- Size: k·128n·r²·|D| plus a linear comparison chain: k·n^(1+3d+o(1)) ≤ n^c as soon as g(c) > 1 + 3d
  (script L3: with g = ⌈√c⌉ it fits for d = 2 at c = 64 and for d = 5 from c = 400). d is
  fixed before c, as in 165. ✓
So the equivalence of 20341878 holds with k = n^(c − g(c)).

## 3. (c) The compression consequence

Model: a nondeterministic N on Boolean circuits of size ≤ n^c, each branch printing k − 1
bits or abstaining; (i) on every identically zero circuit some branch prints, for every
live tag; (ii) for infinitely many n one live tag has no string printed both on a circuit
of density ≤ 2^(−n) and on one of density ≥ 1 − 2^(−n).
- **Pigeonhole.** For a blank k-symbol circuit C all 2^k circuits [C ∈ P] are identically
  zero, so each gets an output by (i); 2^k subsets and 2^(k−1) strings give P ≠ Q with a
  common output. (Script L2: trivially confirmed on random maps.)
- **The derived machine** names an element j of P △ Q. If j had probability ≥ 1 − 2^(−n), one of
  [C ∈ P], [C ∈ Q] would have density ≥ 1 − 2^(−n) and the other ≤ 2^(−n), with a common output:
  excluded by (ii) on a good tag. So the derived machine has properties (1) and (2) of
  20341878 for k-symbol circuits of size n^c − O(k·log k). ✓
- **Direction.** N for unboundedly many c ⟹ the machines of 20341878 ⟹ NEXP ⊄ P/poly. Conversely,
  under separation the generator machine prints one bit (padded to k − 1) that separates
  the two density classes on good lengths. So the existence of N is equivalent to the
  separation.
- **Quantifiers.** (i) is needed for every live tag and every zero circuit at all large n
  (it feeds property (1)); (ii) only infinitely often and for one tag. Nothing is required
  on circuits that are neither zero nor in the two density classes.

## 4. (d) Collisions through the common circuit (mine)

On a blank C the two subset tests collide by counting. The question is whether a collision
survives when C is replaced by a circuit with a heavy symbol j ∈ P △ Q.
- For oracle access it does (the obstruction of 20341878): the branches cannot tell the
  two circuits from the blank one.
- With descriptions, a transfer argument valid for every N would show that no N exists,
  and by the converse that would prove NEXP ⊆ P/poly. A single N for which no transfer is
  possible proves the separation. So the question has the full strength of the problem
  in both directions, and I have no partial argument. The structure it adds is this: the
  2^k circuits share C and differ only in O(k·log k) membership gates, so N must distinguish
  "high" from "low" among circuits that differ in a part of size about k out of n^c.

## Script

`lemma.py`: L1 the lemma; L2 the pigeonhole; L3 sizes for both posts; L4 the ladder game of
project 165.
