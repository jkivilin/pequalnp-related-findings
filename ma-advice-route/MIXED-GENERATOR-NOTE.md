# A generator for the mixed model with seed 2^O(√log N) (working note)

Written 2026-12-12 12:36. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **checked** = computed here (`gen.py`, under fate; arithmetic exact,
phase sums in floating point to 1e-9); **paper** = their argument re-derived, relying on
results quoted from memory (Nisan–Wigderson hybrid, Håstad's switching lemma in the form
(5pw)^t, Muroga's bound on threshold weights) and on notes 135, 138, 139.

## Verdicts

| item | verdict |
|---|---|
| (a) the restriction coupling and the order of operations | **correct** (paper) |
| the parameter arithmetic | correct, with one thing to say out loud: **K must satisfy K² > 18·d·(A + 3), and the seed h² is shorter than N only when log₂ N > 4K²** (checked). For depth 3 and A = 2 that is log₂ N above about 1,100 at the very least, and 2,500 with the K that makes the switching bound hold at that size. The statement is asymptotic |
| mass of the expansion against the saving | correct: exp(polylog N) against exp(−h^(1/3)/polylog N) |
| THR by determinant weights and a cyclic interval | correct; interval mass about 0.45·ln M (checked up to M = 4096) |
| the claim as a whole | **correct as far as a paper audit goes** |
| (b) MOD3 gates fed by parities | the box step itself removes most of each such factor (proved; checked): the corner product of ω^(b·χ) for a parity χ is 1 unless the two control copies differ in parity on every column, probability 2^(−r). This raises the number of parities one gate may read from about h^(1/3) to about h^(2/3) in the worst case. It does not reach a gate fed by polynomially many parities of the generator's outputs; reasons in section 3 |

## 1. (a) The steps, in order

1. **Hybrid.** Outputs are f on the seed restricted to graphs of polynomials of degree
   < ⌈log_h N⌉ over GF(h); two graphs share fewer than ⌈log_h N⌉ = O(√log N / K) positions. Fix
   the seed outside the current graph and the uniform suffix so as to keep the advantage;
   the test becomes a function of the h seed bits y of that graph and the challenged bit,
   with the other outputs constants or juntas of size J. The advantage is at most
   |E[(−1)^f(y)·(T(y, 0) − T(y, 1))]|/2, a difference of two tests of the class. Standard.
2. **After substitution.** Juntas are truth tables of size 2^J = N^(o(1)), so the bank stays
   polynomial with two more levels, and AC⁰[2] queries keep pointwise approximants of
   polylogarithmic degree. Correct.
3. **Restriction.** d rounds, each keeping a variable with probability p = h^(−1/(6d)) and fixing
   the others fairly. A random restriction followed by uniform free bits is the uniform
   law, so nothing is conditioned. The bank is shared, so one restriction serves every
   node and the union bound is over the polynomially many bank gates, not over branches.
   (With a fresh bank per node the tree must have polynomially many nodes, as the post
   says.) Each gate fails with probability ≤ (5pr)^r.
4. **Bundles.** A variable survives all rounds with probability h^(−1/6); a bundle of h^(1/3) bits
   keeps one except with probability about exp(−h^(1/6)). Keeping one per bundle and fixing the
   rest fairly is again uniform; the logical bit is the kept bit plus a constant; trees only
   get shallower. The target becomes the field-control bit with some inputs complemented,
   which changes no degree. Correct.
5. **Expansion.** Bank outputs are integer polynomials of degree ≤ r in the logical bits. A
   weighted sum is one too, and every phase e^(2πi·k·S(z)/M) is a product over monomials of
   degree ≤ r, which is the form the field-control bound allows (note 137's strengthening:
   any unit functions each missing a control column, or of the controls alone). Congruence
   systems have mass 1, SYM at most M, THR the mass of an interval. AC⁰[2] nodes enter the
   main binary phase, approximated on the true path only (note 135). Paths: at most
   (2·poly(N) + 1)^depth = exp(polylog N) in total.
6. **Bound.** exp(polylog N)·2·exp(−k/(8·2^r)) with k = h^(2/3)/polylog N and 2^r ≤ h^(1/3), plus the
   bad restrictions and the approximation error. Correct.

**Parameters** (checked, script N1).
- log₂ (5pr)^r = −(log₂ h)²/(18d)·(1 − o(1)) = −K²·log₂ N/(18d)·(1 − o(1)). So "for large K" means
  K² > 18·d·(A + 3 + size exponent). With K = ⌈√(18d(A+3))⌉ exactly the bound still fails at
  log₂ N = 1024 because of the factor (5r)^r; with 1.5 times that it holds.
- The seed has h² = 2^(2K√log₂ N) bits. That is below N only if log₂ N > 4K². For d = 3, A = 2,
  K = 25: log₂ N > 2,500. The table in the script shows "not shorter than N" at log₂ N = 1024
  and "shorter" from 4096 on. Worth one sentence in the post.
- h^(1/3) against polylog N: 2^267 against 2^40 at log₂ N = 1024; no issue.
- Interval mass (script N2): 1.65, 2.19, 2.71, 3.22, 3.74 for M = 16 … 4096, about 0.45·ln M.

## 2. What I did not re-derive

Håstad's lemma in the exact form used, the hybrid argument and Muroga's weights are quoted
from memory. The field-control bound is note 138; the bundle step is note 139.

## 3. (b) MOD3 gates fed by parities

**The factor.** A MOD3 test on parities χ_1 … χ_M expands into phases Π_j ω^(b_j·χ_j) (χ_j = ±1).
One factor is −1/2 ± (i√3/2)·χ: mass (1 + √3)/2 = 1.366, largest coefficient √3/2 (script N4).
For independent parities this is, after a linear change of variables, a single ternary
character, and in the linear binary dictionary its mass is between 1.155^M and 1.366^M.
This is note 135's wall with the two primes exchanged.

**What the box step does to it** (proved; checked, script N3 on 258,880 corner products).
A parity factorises over the control columns: χ(z) = χ_y(y)·Π_t χ_t(c_t). In the 2^r-corner
product of ω^(b·χ):
- if the two copies of some column have the same parity under χ_t, the corners pair off and
  the product is 1;
- otherwise (probability 2^(−r) when χ meets every column) the product is ω^(b·2^r·σ) with
  σ = χ_y(y)·Π_t χ_t(c⁰_t): a function of one data parity, which joins the main binary phase at
  mass 1.366.
So a parity-fed MOD3 phase costs nothing on most control pairs.
- Worst case (all parities share their control parts): with probability 2^(−r) all M survive,
  mass 1.366^M, against p·2^(−s) with s about k/4 active blocks. So M up to about k = h^(2/3)/polylog
  parities per phase product are affordable, instead of h^(1/3) by direct expansion.
- If the control parts are linearly independent the survivors are about M·2^(−r) and more is
  affordable. I did not work out the general case.

**Why this does not answer the question as posed** (my reading).
- In the hybrid the gate is fed by parities of generator outputs, and each output is a junta
  of the seed: a parity of outputs is a binary polynomial of degree up to J in y, not a
  parity. The factorisation over columns is lost.
- A gate may read polynomially many parities while only h = N^(o(1)) seed bits are in play, so
  rank over F_2 is automatically low (at most the number of logical bits, h^(2/3)), but
  enumerating a span of that dimension costs mass 2^(Ω(h^(2/3))) against a saving of
  exp(−h^(1/3)). A reduction would have to exploit more than rank.
- With the main prime switched to 3 the parities become monomials in ±1 variables of high
  degree; CHLLTV needs low degree in the bits (note 133: sparse in the character basis is
  not low degree).
So: no low-rank reduction beyond the span that I can see; the box step gives a quadratic
gain in the number of parities for the plain target, and the general case is the
MOD3∘MOD2 form of the 133 core.

## Script

`gen.py`: N1 parameters; N2 interval mass; N3 corner products of a parity-fed phase; N4 the
single-factor constants.
