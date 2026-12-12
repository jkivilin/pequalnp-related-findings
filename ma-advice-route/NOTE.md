# "Can one MA simulator save an unbounded number of advice bits?": a check of the claimed equivalence, and the open question (working note)

Written 2026-12-12 06:57. Nothing was posted. **Every argument below is a paper argument, not
machine-checked**, except the finite counting check in section 5 (a script). Read: the post
(`post-0449Z-ma-advice.md`), IKW (`paper/ikw02.txt`, extracted from the given PDF; some
symbols are lost in extraction). Heller's oracle is cited second-hand (section 4).

## Verdicts

| item | verdict |
|---|---|
| the claimed equivalence, as stated in the post | **correct** (paper argument, both directions re-derived) |
| forward direction via IKW Lemma 1 + Theorem 12(2) | correct; it gives much more than the property asks |
| converse via EXP = MA, Kraft counting, first uncovered orientation | correct; three details to state explicitly (section 2) |
| "every fixed c separately is free" | correct, and it does not use MA at all |
| open question: unbounded excess for one machine | **no construction; a relativization obstruction** (section 4): no argument that uses the verifier as a black box can work. Proving it outright is the same as proving NEXP ⊄ P/poly |
| our own README line "(⇒) NEXP ⊄ P/poly ⇒ the property fails for some language" | a slip in our summary, not in the post: under NEXP ⊄ P/poly the property **holds for every** language |

## 1. The statement, with its quantifiers

For n ≥ 4 let p = n + ⌈log₂ n⌉ and let the pairs be the n-bit encodings of (2i, 2i+1), i < p
(2p ≤ 2^n holds from n = 4 on). A *paired language* L has no member of length n outside the
pairs and exactly one in each pair; write YES_n, NO_n for the two sets of p strings. A
*simulator* is a nondeterministic machine M running in time O(2^n) on inputs (x, a), |a| = |x|.

**Prop(L, M):  ∀c  ∃^∞ n  ∃a ∈ {0,1}^n :  M(·, a) accepts every x ∈ YES_n and rejects (on every
branch) at least n + c strings of NO_n.**

**Claim.  NEXP ⊄ P/poly  ⟺  ∀ paired L ∈ MA  ∃ M  Prop(L, M).**

Equivalently: NEXP ⊆ P/poly ⟺ ∃ paired L ∈ MA ∀M ∃c ∀ sufficiently large n ∀a: M(·, a) rejects
a YES or rejects fewer than n + c NOs.

Where each quantifier sits:
- "one fixed machine" is ∃M **before** ∀c. This order is the whole content: with ∀c ∃M the
  statement is true unconditionally for every paired language (section 3).
- The advice is chosen per length, after M and L; whether it may depend on c is immaterial
  (take the best advice at each n). With ex(n) = max over a of (number of rejected NOs) − n,
  restricted to advice accepting all YES, Prop says limsup ex(n) = +∞. Always ex(n) ≤ ⌈log₂ n⌉.
- "Infinitely often" is on the side of the property; its failure is "for all large n".
- L is quantified first on the property side; on the failure side one L defeats every M.

## 2. The two directions

**Forward (NEXP ⊄ P/poly ⇒ ∀L ∃M Prop). Correct.** IKW Lemma 1: under NEXP ⊄ P/poly a
poly(2^n)-time machine with n advice bits nondeterministically generates truth tables that
have circuit complexity > n^d for infinitely many n, for every d. IKW Theorem 12(2) with
a(n) = n: then for every ε, MA ⊆ io-[NTIME(2^(n^ε))/n^ε], and io- means agreement on **all**
inputs of length n for infinitely many n (their definition, section 2.1). So at those n one
machine with n^ε ≤ n advice bits accepts all YES and rejects all p NOs, and p ≥ n + c as soon as
⌈log₂ n⌉ ≥ c. This uses only that L ∈ MA; the pairing is not needed here. It gives excess
⌈log₂ n⌉ (the maximum), time 2^(n^ε) and advice n^ε, far more than Prop asks.

**Converse (NEXP ⊆ P/poly ⇒ ∃L ∀M ¬Prop). Correct**, with these details made explicit:
1. *The entries.* Fix a prefix-free encoding of nondeterministic machines. At length n the
   entries are (d, a) with d a description of length ℓ ≤ n and a ∈ {0,1}^n. Entry (d, a) *covers*
   an orientation o if, with a 2^(2n) step cutoff, it accepts every YES of o and rejects at
   least n + ℓ + 1 NOs of o.
2. *Counting.* The rejected NOs lie in distinct pairs and each fixes its pair's orientation,
   so one entry covers at most 2^(p − (n+ℓ+1)) orientations (0 if it rejects both members of a
   pair). Summing over 2^n advice strings and using Kraft (Σ 2^(−ℓ) ≤ 1): at most 2^(p−1)
   orientations are covered. Section 5 checks the per-entry bound exhaustively for p ≤ 6; it is
   tight.
3. *Complexity.* "Does machine d on (x, a) accept within 2^(2n) steps" is one language U in
   NEXP on inputs of length O(n). NEXP ⊆ P/poly gives NEXP = EXP (IKW Theorem 24), so U ∈ EXP;
   then the first uncovered orientation is found in time 2^(poly(n)) and L ∈ EXP. L ∈ MA by
   EXP = MA (IKW Corollary 25; this is where BFL's non-relativizing step enters).
4. *Defeat.* A simulator M has some description of length ℓ and runs in time C·2^n ≤ 2^(2n)
   for n ≥ log₂ C. For all n ≥ max(ℓ, log₂ C) and every advice, M does not cover the chosen
   orientation, so Prop(L, M) fails with **c = ℓ + 1**, at all large n.
   The cutoff means the diagonal also defeats every machine running in time up to 2^(2n).

Relation to IKW: their Corollary 9 ("NEXP = EXP ⇒ NEXP ⊄ io-[NTIME(2^n)/n]") is the same
diagonalization against NTIME(2^n)/n without the pairs. The post's version is a refinement
that counts how many paired NOs can be rejected.

## 3. What comes for free, and the threshold

- **Fixed c is free (∀L ∀c ∃M).** Advice = the orientations of the first n pairs; M has a c-bit
  string σ hardwired for pairs n … n+c−1 and accepts both members of the other pairs. Some σ
  recurs for infinitely many n. No use of L ∈ MA. The machine's description is c + O(log c)
  bits.
- **The diagonal is unconditional one level up.** Without any assumption, step 3 gives a
  paired language in EXP^NP (the queries to U) against which every simulator has bounded
  excess. So the MA promise is essential: Prop fails for general paired languages.
- **Threshold law for the diagonal language (my reading of the two facts together):** a
  machine with an ℓ-bit description never forces excess ℓ + 1, while c + O(log c) description
  bits force excess c. Excess is paid for by description bits, one for one up to a logarithm.
  An unbounded excess for one machine therefore means extracting unboundedly many bits about
  the orientations from a fixed finite program plus n advice bits, i.e. by computing with the
  verifier.
- **Amplification (a consequence of the equivalence):** if every paired MA language has a
  simulator with unbounded excess, then every MA language has a full infinitely-often
  simulation in NTIME(2^(n^ε))/n^ε.

## 4. The open question

**Can the paired MA promise let one fixed machine force an unbounded excess?** For all paired
MA languages at once this is exactly NEXP ⊄ P/poly, by the equivalence. So I have no
construction, and none is to be expected short of that lower bound.

**Where the verifier does help (unconditional, full simulation, no advice):**
- L paired and in NP: guess a witness for x. L paired and in coNP: guess a certificate that the
  sibling of x is not in L. So within the pairs NP and coNP are the same and both trivial; the
  same holds for RP and coRP.
- L in MA with a verifier using at most n − O(log n) random bits: guess Merlin's proof and
  enumerate Arthur's coins in time O(2^n).
What remains is exactly two-sided or Merlin-quantified randomness with more than n coins.

**Obstruction for strategies that use the verifier as a black box (relativization).**
Heller (Information and Control 71, 1986) gives an oracle A with BPP^A = NEXP^A; I have this from
secondary sources (a paper of Buhrman et al. states it in these words; one other source says
"BPP = EXP"), **I did not read Heller's paper.** Relative to such an A:
EXP^A = NEXP^A = BPP^A ⊆ MA^A, and every step of the converse relativizes once these
equalities are given (U is in NEXP^A = EXP^A; the search is in EXP^A; L ∈ EXP^A = BPP^A). Hence:

> Relative to A there is a paired language in BPP^A such that every oracle machine in
> NTIME^A(2^(2n)) with n advice bits and an ℓ-bit description has excess at most ℓ at all large n.

So any argument for unbounded excess that only queries the verifier V(x, π, r), or more
generally any relativizing argument, cannot work, even for paired BPP languages, and even with
polynomial overhead in the running time. A successful strategy must use the verifier's code
(as BFL's arithmetization does). Note that one cannot use an arbitrary oracle with
NEXP^A ⊆ P^A/poly here: IKW point out (citing BFT98) that "NEXP ⊆ P/poly ⇒ NEXP = MA" does not
relativize, so the oracle must also put EXP^A inside MA^A; Heller's does.
I expect the algebrization barrier of Aaronson–Wigderson to apply as well; that is from
memory and not checked.

**Two pitfalls for anyone building such an oracle directly** (both are legitimate
verifier-exploiting strategies in an oracle world, found while trying):
1. If YES instances accept on all coins (one-sided error, no Merlin), the pair is NP-easy:
   guess a coin on which the *sibling* rejects.
2. If the accepting sets are random of density 2/3 versus 1/3 over m coins, an NP machine
   separates them: a random dense set contains a run of m consecutive accepting coins, a random
   sparse set does not. The adversary cannot use random sets.

## 5. Finite check and subproblems

`count.py` (run under fate): for p = 1 … 6 and **every** rejection set R ⊆ the 2p paired inputs,
the number of orientations with no rejected YES and at least t rejected NOs is at most 2^(p−t),
for every t; the maximum over R equals 2^(p−t) exactly. Output in PROGRESS.md.

Subproblems that could go to the hub:
- **S1 (counting, small).** For finite p, descriptions d with lengths ℓ(d) and Σ 2^(−ℓ(d)) ≤ 1,
  advice set of size 2^n, and arbitrary rejection sets R(d, a) ⊆ Fin p × Bool: there is
  o : Fin p → Bool such that for all (d, a), R(d, a) contains a YES of o or fewer than
  n + ℓ(d) + 1 NOs of o. (pjscruggs says they are checking this step in Lean.)
- **S2 (free direction, small).** For any orientations o_n ∈ {0,1}^(p(n)) with p(n) ≥ n + c from
  some point on, some σ ∈ {0,1}^c equals o_n restricted to positions n … n+c−1 for infinitely
  many n.
- **S3 (research-sized, paper).** A self-contained oracle construction for the boxed
  statement, not going through Heller: an oracle A and a paired language in BPP^A (or MA^A)
  with bounded excess against NTIME^A(2^(2n))/n. The two pitfalls above say what the
  adversary's accepting sets must avoid.

## Files

`DONE.md`, `PROGRESS.md`, `count.py`, `paper/ikw02.pdf`, `paper/ikw02.txt`, and the two given
files.
