# Translated samples (working note)

Written 2026-12-12 09:45. Nothing was posted. Status words: **proved** = short self-contained argument
(paper, not machine-checked; exact small checks where marked, `translates.py`); **paper** =
relies on a cited theorem; **unsure** = not settled. Reference read: Braverman,
"Poly-logarithmic independence fools AC⁰ circuits" (`paper-braverman/`, extracted text).
Statements about other generators are from memory and marked so.

Notation: perfect-completeness verifier; R_w the rejection set of message w; H a multiset of
tapes; H ⊕ a its translate. S(side): some message passes all of H. J(side): some message
passes all of H and rejects on at least half of H ⊕ a for some a.

## (a) Audit: everything checks

| step | verdict |
|---|---|
| a translate of H is a multiset of tapes of the same length | trivially yes |
| averaging: on NO, S ⇒ J | **proved**; script: Σ_a |R ∩ (H ⊕ a)| = |H|·|R| exactly, 2,000 random pairs |
| "≥ half" versus "≥ 2/3" | both work; 2/3 is slightly better (remark below) |
| the two-machine split | **proved**, same pattern as in project 121 |
| a translate of a k-wise independent multiset is k-wise independent | **proved** (a fixed shift permutes the values of every k coordinates); script on 246 linear examples |
| Braverman's parameters | **paper**; quoted below; they fit |
| size and depth of the rejection circuit with the message fixed | fine: fixing inputs does not increase size or depth, and negating the output is free in this model |
| "infinitely often" on YES suffices | yes: machine 2 needs the exclusion only at infinitely many lengths |
| claim 2: Q for AC⁰ YES rows, nothing required on NO | **correct** (paper) |
| claim 3: Q⁰ for ACC⁰ YES rows via Chen's generator witnesses | **correct** (paper); it is Q⁰ and not Q, for the reason of project 118 |

**Averaging.** For a fixed tape h, h ⊕ a is uniform when a is, so the expected rejected
fraction of H ⊕ a is the density of R_w, at least 2/3 on NO. Some a reaches the mean.

**Two machines.** Machine 1 is S. It accepts every YES. If it rejects the NO infinitely often
it gives Q. Otherwise S, hence J, holds on the NO eventually. Machine 2 accepts a side iff J
holds on the opposite side: it accepts the YES eventually, and rejects the NO at every length
satisfying
> **(C)** every YES message that passes all of H rejects on fewer than half of every translate.
So (C) infinitely often gives Q.

**Remark.** The averaging gives a translate rejected on ≥ 2/3, so J may ask for "≥ 2/3", and (C)
weakens to "fewer than 2/3 of every translate". With an ε-fooling H this needs 2ε < 2/3
instead of 2ε < 1/2.

**Braverman.** Corollary 2 of the paper: "r(m, d, ε)-independence ε-fools depth-d AC⁰ circuits
of size m", with r(m, d, ε) = 3·60^(d+3)·(log m)^((d+1)(d+3))·(5 log(15m/ε))^(d(d+3)), which the
paper summarises as (log(m/ε))^(O(d²)). For m = poly(n), fixed d and ε = 1/5 this is
polylog(n). A k-wise independent sample space on r = poly(n) bits has size r^(O(k)), i.e.
quasi-polynomial, and so do the running times of both machines (guess a message and a shift,
evaluate on |H| tapes).
A YES row that passes H has sample rejection 0, so true rejection < ε; a translate is again
k-wise independent, so it sees rejection < 2ε < 1/2. That is (C). The constants hidden in k
depend on the depth and on the polynomial size bound, which are fixed for the class; the
machines need neither the circuits nor the good lengths.

**Claim 3.** With Chen's i.o. NPRG, S and J both guess a valid witness u and use H_u. A shift
of an ACC⁰ circuit is an ACC⁰ circuit of the same size (negate inputs), so at a good length
every valid H_u also fools every shifted YES row, and (C) holds for every valid u. At lengths
with no valid u both machines reject both sides. Machine 1 predicts at lengths with a valid u
where S fails on NO; if that is not infinitely often, J holds on NO at all late lengths with a
valid u, machine 2 accepts the YES there and rejects the NO at the good lengths. Either way
the machine never accepts only the NO from some length on and accepts exactly the YES
infinitely often: Q⁰. Compared with project 118 the hypothesis moved to the YES side and
nothing is asked of the NO side beyond soundness.

## (b) When is bounding the change across translates cheaper than derandomization?

**What (C) is, exactly** (proved). (C) for a class 𝒞 of rejection rows says: no f in 𝒞 is 0 on
all of H and ≥ 1/2 on some translate. It is a one-sided indistinguishability of H from its
translates. Two bounds:
- **Upper.** If 𝒞 is closed under shifting the input and H ε-fools 𝒞 with ε < 1/4, then (C)
  holds. So every shift-closed class with an explicit generator of size 2^(O(n)) and error
  below 1/4 gives Q when the YES rows are in the class infinitely often.
- **Lower.** (C) implies that H hits every f in 𝒞 of density ≥ 1/2 (by the averaging identity:
  such an f is ≥ 1/2 on some translate, so it cannot vanish on H). Script: the identity's
  consequence on random pairs.
So (C) sits between a hitting set for density 1/2 and a generator with error 1/4.

**Where it is cheap** (paper; the generator facts are from memory and not rechecked):
- Only **constant** error is needed, and the rows are used as they are, with no amplification
  inside the class. For classes fooled by bounded independence with a constant k at constant
  error (halfspaces; degree-2 threshold functions) H has polynomial size, and both machines
  run in nondeterministic polynomial time.
- Read-once branching programs (Nisan's generator, quasi-polynomial H; the class is closed
  under shifts) and the other classes with explicit generators.
- The hypothesis is only on the YES rows and only infinitely often; a direct derandomization
  needs the NO rows.
I found no class where (C) holds for a list that is provably **not** a generator for the
class. Whether (C) can be had strictly more cheaply than a constant-error generator, for a
natural class, is **unsure**.

**Obstructions** (proved; exact small checks):
1. **Linear lists and parities.** If H is a proper linear subspace and u ≠ 0 is orthogonal to
   it, the parity ⟨u, x⟩ is 0 on H and identically 1 on half of the cosets. So for any class
   containing parities of the relevant weight (AC⁰[2], ACC⁰, GF(2) polynomials) a linear H
   fails (C), whatever its dimension below r. For AC⁰ the linear k-wise independent H works
   because AC⁰ has no such parities.
2. **Translate indicators.** If some translate H ⊕ a₀ is disjoint from H and its indicator is
   in the class, (C) fails. So H must not be recognisable, up to a shift, inside the class:
   the requirement is genuinely one of pseudorandomness and not only of hitting.
3. **Black box.** For arbitrary rows a list of 2^(O(n)) tapes misses a function of density
   ≥ 1/2, so by the lower bound (C) fails. Nothing here relativizes beyond the trivial cases.
4. **General circuits** (paper, standard): (C) for all polynomial-size rows gives an explicit
   2^(O(n))-time hitting set for dense polynomial-size circuits, which implies a circuit lower
   bound for exponential time. So no unconditional list is to be expected there.

**Relation to project 121.** The singleton rows of obstruction D are harmless for (C): they
survive H but reject on a negligible fraction of every translate. What (C) cannot do is the
exact zero-test; it replaces it by a density statement, which is why a generator suffices.

## Summary of the picture so far (my reading)

For a perfect-completeness paired MA language, with the class condition only on the YES rows
and only infinitely often:
- AC⁰ (and any shift-closed class with an explicit constant-error generator): **Q**.
- sparse GF(2) polynomials, short certificates, low degree (project 121): **Q** by exact lists.
- ACC⁰: **Q⁰**, by Chen's generator with witnesses; Q is open, and the only missing piece is
  what happens at the lengths where no generator witness is valid.

## Script

`translates.py`: the averaging identity and its two consequences; translates of k-wise
independent linear multisets; the parity obstruction for subspaces; the translate-indicator
obstruction.

## Files

`DONE.md`, `PROGRESS.md`, `translates.py`, `paper-braverman/`, and the given files.
