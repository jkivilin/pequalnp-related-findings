# Selector tables (working note)

Written 2026-12-12 10:17. Nothing was posted. Status words: **exact** = computed here (`selector.py`, under
fate); **proved** = short argument given here (paper, not machine-checked); **paper** =
their argument re-derived, or relying on a cited result; **unsure** = not settled. No paper
was downloaded; results quoted from memory are marked.

The statement: K = 2^⌈log₂ n⌉; a deterministic 2^(O(n)) predicate on an n-bit tag and a table
G : {0,1}^n → [K]; for every d, infinitely often some tag accepts a nonempty set of tables, each
agreeing somewhere with every selector of size n^d.

## Verdicts

| item | verdict |
|---|---|
| statement ⇒ NEXP ⊄ P/poly (one easy admitted table; flip a bit) | **paper**, correct |
| the construction G(x, a) = π(a·P(x)) and its recheck | **paper**, correct |
| list size ≤ 4K²/δ² by orthogonality and Bessel | **proved**; orthogonality and the count bound **exact** on small fields |
| the averaging to "δ/2 of the x" | proved |
| the anchor argument (canonical parameter, uniformity given the line, false polynomials, candidate count) | **paper**, correct; the canonical parameter is exactly what makes it work |
| true restriction qualifies with probability Ω(δ) | proved (probability ≥ δ/4 for η = δ/8) |
| plurality over poly(k) anchors, union over Boolean targets | paper, correct |
| parameter fit | **exact**: both numerical conditions hold from k = 256 on (n = 27,756, q = 2^108); asymptotically with room |
| "equivalently, agreement ≥ (1 − 1/n)/K" | correct: the two forms are equivalent **through** NEXP ⊄ P/poly, not table by table |
| (b) a construction without separation | **yes for AC⁰ selectors**, explicitly, by a direct product of parities (paper; uses Håstad's correlation bound, from memory). For ACC⁰ a similar route looks available but I did not carry it through (**unsure**). The algebraic reconstruction itself does not stay inside weak classes |

## 1. Statement ⇒ separation (paper)

Under NEXP ⊆ P/poly, "some table is accepted for this tag" is an NE statement with the table
as witness, so by Williams's Lemma 3.1 (universal witness circuits, from IKW; see project
124's note on the numbering) each tag with a nonempty set has an accepted table computed by a
circuit of size n^c, c depending only on the predicate. Flipping its lowest output bit gives a
selector of size n^c + O(1) that agrees with it nowhere. So the statement fails for d = c + 1
at all large n. **Correct.** This refutes even the weak "agrees somewhere" form.

## 2. Separation ⇒ statement (paper)

**Construction.** W the hard witness table on k inputs for the tagged instance (all witnesses
hard, infinitely often, as in projects 115/116); F = GF(q), q = 2^m, m = 12⌈log₂(k+1)⌉;
P : F^k → F the multilinear extension, total degree ≤ k; G(x, a) = π(a·P(x)) on n = m(k + 1)
bits. The predicate reads W from G at a = 1 on Boolean x (π(0) ≠ π(1)), checks it against the
instance, recomputes G and compares: q^k·2^k·poly = 2^(O(n)) steps. The accepted tables are
exactly the G_W for witnesses W.

**Lists** (proved; exact on small fields). Fix x and write c(a) = C(x, a). With
g_y(a, z) = 1[z = π(ay)] − 1/K:
⟨g_y, g_y′⟩ = #{a : π(a(y + y′)) = 0} − q/K = 0 for y ≠ y′, because a ↦ a(y + y′) is a bijection
and π is GF(2)-linear; this includes a = 0 and y = 0. ‖g_y‖² = q(1 − 1/K), and for the centered
graph of c, ⟨c, g_y⟩ = q(Pr_a[c(a) = π(ay)] − 1/K). Bessel gives, for every θ,
#{y : |Pr_a[c(a) = π(ay)] − 1/K| ≥ θ} ≤ (1 − 1/K)²/θ². With θ = δ/(2K): at most 4K²/δ².
Script: Gram matrices for nine (q, K); the count bound for 1,500 functions c and four
thresholds; a c that avoids π(a·y₀) at every a leaves at most (K − 1)² values of y with
agreement 0.

**Averaging** (proved). If C agrees with G on less than (1 − δ)/K of the inputs, then for at
least δ/2 of the x the agreement over a is ≤ (1 − δ/2)/K, so P(x) is in the list of x.

**The anchor argument** (paper, each point checked).
- *Canonical parameter.* Parametrise the line through v and u by s ↦ v + s·w with w the
  direction scaled so that its first nonzero coordinate is 1. Then the lists along the line
  and the set of candidate polynomials are functions of the line and v only.
- *Uniformity.* For uniform u ≠ v, conditional on the line, u = v + s_u·w with s_u uniform over
  the q − 1 nonzero parameters. This is the step that needs the canonical parameter: with
  "u at s = 1" the candidates would depend on u.
- *True restriction.* For each fixed s ≠ 0 the point v + s(u − v) is uniform, so the expected
  fraction of line points whose list contains P is ≥ δ/2; hence with probability ≥ δ/4 the
  fraction is ≥ δ/4·(q−1)/q ≥ δ/8 = η. So the restriction of P is a candidate with probability
  Ω(δ).
- *Candidates.* Polynomials of degree ≤ k meeting the lists on ≥ ηq points: two of them agree
  on ≤ k points, the list points number ≤ qL, so M·ηq − k·M²/2 ≤ qL, and for q > 2kL/η² this
  forces M < 2L/η. Finding them is list recovery by weighted interpolation, possible in the
  same range.
- *False polynomials.* A candidate other than the restriction of P agrees with it at ≤ k
  parameters, so it passes the value check at s_u with probability ≤ k/(q − 1); over all
  candidates ≤ (2L/η)·k/(q − 1).
- *Plurality.* For each Boolean v a random anchor gives the right value with probability
  ≥ δ/4 − (2L/η)k/(q−1) and a wrong one with probability ≤ (2L/η)k/(q−1) ≤ δ/20. With O(k·n)
  independent anchors the plurality is right except with probability 2^(−2k), and a union over
  the 2^k targets fixes the anchors. The resulting circuit for W has size poly(k)·n^d, against
  hardness k^(d′) for every d′ infinitely often.
**Correct.**

**Parameters** (exact). With L = 4K²n² and η = 1/(8n), the two conditions q > 2kL/η² and
(2L/η)·k/(q − 1) ≤ δ/20 first hold at k = 256 (n = 27,756, K = 32,768, q = 2^108, ratio 3.9)
among powers of two, and q grows like k^12 against k^7·polylog. The tag needs k ≤ n bits.

**The two forms.** The construction gives agreement ≥ (1 − 1/n)/K with every small selector;
section 1 refutes even "agrees somewhere" under containment. So both forms are equivalent to
NEXP ⊄ P/poly. They are not equivalent for an individual table.

**Toy run** (exact, illustration only): k = 2, q = 16, K = 2, a selector agreeing with G on
2.2% of the inputs; with lists at threshold 3/8 and candidates hitting 12 of 16 line points,
all 240 (target, anchor) pairs returned the correct value, none wrong, none abstained. The toy
parameters are far from the asymptotic ones.

## 3. (b) A construction without separation?

**What the linear form buys** (proved). For each x, a selector that avoids π(a·P(x)) at every a
pins P(x) into a list of at most (K − 1)² field elements, whatever q is. So an avoiding
selector carries real information about P(x) at every point, and the list size does not grow
with the field. That is what makes the reconstruction possible with K ≈ n.

**Why this does not transfer to weak selector classes** (paper). The reduction from "small
avoiding selector" to "small circuit for W" computes agreements over a (counting),
interpolates along lines and takes pluralities. None of that is available inside AC⁰ or
ACC⁰. So hardness of W against a weak class does not give unavoidability of G against that
class by this route. This is the usual obstacle to worst-case-to-average-case reductions in
weak classes.

**AC⁰ selectors: an explicit table, no tag, no assumption** (paper; uses Håstad's bound on the
correlation of AC⁰ with parity, from memory). Let t = log₂ K, split the n input bits into t
blocks, and let G(x) = (parity of block 1, …, parity of block t). For any selector C with
output bits C_1 … C_t,
Pr[C(x) = G(x)] = 2^(−t)·Σ over S ⊆ [t] of E[(−1)^(Σ_{i∈S} (C_i(x) + G_i(x)))].
The term S = ∅ is 1. For S ≠ ∅ the term is the correlation of the AC⁰ function ⊕_{i∈S} C_i
(a parity of at most log n output bits, still AC⁰ of polynomial size) with the parity of the
blocks in S; fixing all blocks but one, it is a correlation with parity on n/t bits, which is
exponentially small in a power of n/t. So the agreement is (1 ± 2^t·ε)/K ≥ (1 − 1/n)/K. This
table is explicit and meets the strong form for all AC⁰ selectors of polynomial size.
The identity is checked exactly below; the correlation bound is cited, not checked.

**ACC⁰ selectors** (unsure). The same expansion works for G = (f(block 1), …, f(block t)) with
any f whose correlation with the class is below 1/(nK), provided the class is closed under
parities of log n outputs, which ACC⁰ is. Chen–Ren's language in (NE ∩ coNE)/1 that ACC⁰
cannot (1/2 + 1/S)-approximate (project 118) is such an f at its good lengths. In this
project's format the advice bit can sit in the tag, which is free here, but the predicate must
be deterministic, so the certificates for f's truth table would have to be part of the
table. I did not work this out; I believe it goes through for the weak form.

**A possible combinatorial alternative** (unsure; from memory). Avoiding a direct product
(W(x_1), …, W(x_t)) everywhere is the notion of W being "t-approximable" in the literature on
bounded queries (Amir–Beigel–Gasarch; Beigel–Kummer–Stephan), where approximable sets are
shown to be in P/poly. If that applies with t = log n it would give the separation ⇒ statement
direction with a direct product in place of the algebraic table. I did not check the
parameters.

**Obstruction.** I found no selector that exploits the linear structure to avoid the table;
by the list bound, avoiding is as hard as list-computing P.

## 4. Script

`selector.py`: part 1, orthogonality and norms for nine (q, K); part 2, the Bessel count bound
and the (K − 1)² pinning; part 3, the parameter fit; part 4, the toy reconstruction.
Part 5: the exact expansion of the agreement with a direct product of block parities, 120 random selectors.

## Files

`DONE.md`, `PROGRESS.md`, `selector.py`, and the given files.
