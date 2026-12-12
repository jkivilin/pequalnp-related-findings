# Mixed moduli avoidance, and the parameter chain of 20336516 (working note)

Written 2026-12-12 11:13 (part 1; post 20336633 is in DONE-part2.md when done). Nothing was posted.
Status words: **proved** = short argument given here (paper, not machine-checked); **exact** =
computed here (`chars.py`, under fate); **paper** = their argument re-derived, or a statement
read in a fetched paper; **unsure** = not settled. Papers: the CHLLTV text supplied in
`paper-chllt26/` (Theorems 1, 4.3, 4.5, section 5); arXiv 2612.00841 (`paper-2612.00841/`,
introduction only). Everything else in the literature section is from search result pages.

## Verdicts

| item | verdict |
|---|---|
| B. the parameter chain of 20336516 | **correct**; each exponent rechecked, section 1 |
| A. the low-rank lemma (20336553) | **correct** (proved; exact on 1,487 random sums) |
| A. one fixed coordinate set (20336601) | **correct** (proved; exact, same instances) |
| A. the high-rank extension (20336601) | correct (paper), for equality systems only |
| A. the other order, MOD3∘AND∘MOD2 | same lemmas with base 2: weight and set size ≤ ⌊log₂ M⌋, and nonzeros have density ≥ 1/M (proved; exact). The gap shrinks to an additive O(log n) window but does not close |
| A. the intermediate ranks | **not closed**. Section 3 says exactly what is missing and why raising the threshold does not help |
| A. literature | no generator or hitting set found for MOD2∘AND∘MOD3, nor for depth-2 MOD2∘MOD3; nearby lower bounds are known or open as listed in section 4. **Not a claim that it is open** |
| A. our OpenGoat question | a draft for the narrow gap is in section 5; file it only if you agree it is not already covered |

## 1. B: post 20336516

With h = ⌊n^(ε/8)⌋, m = h² = n^(ε/4), w = ⌈n^(γ/2)⌉, E = ⌈n^γ⌉, L = ⌈n^(6γ)⌉:
- seed D = O((E + log n)²) = O(n^(2γ)); b = 4(D + E + ⌈log₂ n⌉) = O(n^(2γ)), larger than the b of
  20336219, which only helps (μη² = 2^(b−D−2E) ≥ 2^(3D+2E+4 log n));
- chunk length a = n^(1−6γ); cost exponent a·b² = n^(1−2γ) = o(n); moment order 10a(b + 1) ≤ μ;
- some chunk has rank ≥ n^(ε−6γ) ≫ b iff ε > 8γ;
- stage-one sampler: R/s = n^ε/n^(ε/4), J = Θ(log n), enough design sets; failure ≤ 2^(−E);
- stage two: a′ = mL = n^(ε/4+6γ); P = LD = O(n^(8γ)); E′ = 3P + E = O(n^(8γ)); D′, b′ = O(n^(16γ));
  cost exponent a′·b′² = n^(ε/4+38γ), as stated; rank m ≫ b′ iff 16γ < ε/4; sampler R/s = h/w = n^(ε/8−γ/2);
- labels: 2^(P+D′) = 2^(O(n^(16γ))); a mask for a fixed label is an AND of n^(16γ) tests, each a
  polynomial of binary degree O(log n) in parities: quasi-polynomial AC⁰[2];
- hardness: CHLLTV state "an explicit function with correlation at most 2^(−n^Ω(1)) with AC⁰[q]
  circuits of size 2^(n^Ω(1)) at any fixed depth" (introduction, from Theorem 1 and the
  Razborov–Smolensky approximation); with blocks fitting h bits this is 2^(−h^c) at size 2^(h^c);
- total: |Pr[match] − 2^(−w)| ≤ 2^(O(n^(16γ)))·2·2^(−n^(cε/8)) + O(2^(−n^γ)), against 2^(−w) = 2^(−n^(γ/2)).
  With 16γ < cε/8 the relative error is 2^(−Ω(n^γ)), and selectors of size 2^(n^γ) are allowed.
- Every length: nothing depends on good lengths; the seed polynomials come from 20336222;
  the hard function is explicit, so nothing is overwritten.
**Correct.** The condition 16γ < cε/8 implies the two others (ε > 8γ, 16γ < ε/4).

## 2. A: the lemmas

Setting: over F_4 with ω of order 3, a MOD3 test on Boolean inputs is a sum of three
characters x ↦ Π λ_i^(x_i), λ_i ∈ {1, ω, ω²}; a gate depending on b linear forms mod 3 is a sum of
at most 3^b characters; XOR is addition. So the XOR of s gates of rank ≤ b is a sum F of
M ≤ s·3^b characters.

- **20336553** (proved). Let d be the least weight of a nonzero of F and x* a witness, i in
  its support. G = F|_(x_i=1) − a·F|_(x_i=0), with a the most frequent i-th factor, has at most
  2M/3 terms, equals F(x*) at x* minus i, and vanishes below weight d − 1. After d steps at
  least one term is left, so d ≤ log_(3/2) M. Correct.
- **20336601, one set I** (proved). If some coordinate i has G_i ≢ 0, recurse on G_i and add i:
  where G_i(z, u) ≠ 0, one of the two values of x_i gives F ≠ 0. If every G_i ≡ 0 then
  F(x) = F(0)·Π_(x_i=1) a_i, nowhere zero, and I is empty. Induction on M. Correct.
- Script C1/C2: 1,487 random sums (some structured to force cancellations), r ≤ 9, M ≤ 12:
  least weight ≤ ⌊log_(3/2) M⌋, the recursion's I has at most that size, and every setting
  outside I extends to a nonzero, by enumeration of all points.
- **High-rank equalities** (paper). With every setting outside I extendable, any base point
  works for the low part. An equality gate Ax = b can fire after a change on I only if the
  outside bits satisfy a system over F_3 of rank ≥ rank(A) − rank(A_I): density ≤ 2^(−h)
  (script C4: at most 2^(r−rank) Boolean solutions, 3,000 systems), and an AND of MOD3
  tests, so Theorem 4.5 with q = 3 and error 1/(8s) fools it. A union bound leaves a seed
  where no added gate can fire under any change on I. Correct. It uses equalities: a gate
  with "≢" tests is not rare in the same way.

**The other order** (proved; exact). For MOD3∘AND∘MOD2 (a sum mod 3 of flat indicators,
"hit" = nonzero mod 3) work over F_3: a parity test is (1 ± character)/2, characters have
factors ±1, so the most frequent factor covers half the terms: weight and |I| ≤ ⌊log₂ M⌋ with
M ≤ s·2^b, i.e. b + log₂ s. Also here the characters are characters of a group, so the
uncertainty principle gives **density of nonzeros ≥ 1/M**. Script C3: 1,497 sums.

## 3. A: the intermediate ranks

**Where exactly the gap is.** Low gates need rank ≤ b; added gates need residual rank
≥ h = ⌈log₂(8s)⌉ outside I, guaranteed when rank ≥ d + h with d = ⌊log_(3/2)(s·3^b)⌋ ≈ 2.71·b +
1.71·log₂ s. So the uncovered ranks are b < ρ < 2.71·b + O(log s) (for the other order:
b < ρ < b + 2·log₂ s + 3).

**Raising b does not help** (proved). The window is defined relative to b: moving the gates
of the window into the low part multiplies M by up to 3^(1.71b) and moves the window up. The
list size 2^(O(n)) allows any b = O(n/log n), but for each fixed list there is a b and so a
window, and polynomially many gates can occupy every window. No pigeonhole over scales is
available.

**What would close it** (my reading; unsure).
- A gate of rank ρ splits as ρ = ρ_I + ρ_out. If ρ_out ≥ h it is rare under the generator,
  robustly. Otherwise ρ_I ≥ ρ − h, and for each outside setting it fires on at most a
  2^(−ρ_I) fraction of the settings of I. So what is needed is a **density version of the
  fixed-set lemma**: for every outside setting, the low part is nonzero on at least a τ
  fraction of the settings of I, with τ > 8s²·2^(−ρ) for the gates in the window.
- The lemma gives only τ ≥ 2^(−|I|) = M^(−1.71), and τ ≤ 1/M is forced by examples (a flat). With
  τ = 1/M the requirement reads ρ > b + 3·log₂ s + O(1): an additive window of O(log n)
  would remain even then. So a density lemma alone narrows the window but cannot remove
  it; the last O(log n) ranks need an argument that treats low and window gates together.
- For the order MOD3∘AND∘MOD2 the density bound 1/M is available (section 2), so there the
  gap is already "additive O(log n) ranks above the threshold".

**The same gap after approximation** (paper). Replacing each AND by Razborov's probabilistic
product of K = O(log(s/ε)) random XORs turns f, pointwise with error ε, into an F_2-polynomial
of degree K in MOD3 tests, i.e. a sum of quasi-polynomially many characters. A list on
which every such sparse sum that is dense on the cube is also **dense** would then suffice
(for a fixed list an approximator exists that is good on the cube and on the list at once).
The low-weight list hits such sums but with no density. This is the mixed-modulus form of
the hypothesis of note 127, section 4; there CHLLTV supplied it because the whole class was
in AC⁰[2]. Here the class is degree-O(log n) polynomials over F_2 in MOD3 gates, for which
I know no generator.

## 4. A: literature (search result pages unless marked)

- CHLLTV (read): the generators are for one prime power; section 5 (open problems) does not
  mention composite moduli; the comparison paragraph notes that the earlier bounds of
  Bourgain, Green–Roy–Straubing and Chattopadhyay "worked for composite moduli as well".
- arXiv 2612.00841, Fu and Fu, 1 Dec 2026 (read, introduction): "Even Williams's separation
  of NEXP from ACC⁰ leaves open explicit superpolynomial lower bounds for very shallow
  circuits such as MOD2 ∘ MOD3 ∘ MOD2."
- Chattopadhyay–Wigderson (ECCC TR09-084) and Chattopadhyay–Lovett (ECCC TR11-048): the
  Boolean solution set of a system of generalized linear equations mod m has correlation
  2^(−Ω(n)) with MOD_q for q coprime to m; lower bounds for MAJ∘AND∘MOD_m. This is about one
  gate of our class under a majority, not an XOR of gates.
- Depth 2: MOD_m∘MOD_q circuits need size 2^(Ω(n)) for AND (Barrington–Straubing–Thérien and
  successors; an ICALP 2026 paper is listed for two distinct moduli). The constant degree
  hypothesis (MOD_q∘MOD_p∘AND_d cannot compute AND in polynomial size) is, from memory, open
  for d ≥ 2.
- Not found: a generator or hitting set for MOD2∘AND∘MOD3, for MOD2∘MOD3, or for
  low-degree F_2-polynomials in MOD3 gates; a lower bound for MOD2∘AND∘MOD3 with unbounded
  AND fan-in against an explicit function. A hitting list at density 2/3 would give such a
  lower bound for a function in E, so if that lower bound is open, the question is at least
  that hard. **I could not determine whether it is open** (four searches).

Intermediate subclasses, status:
- bounded rank per AND (b = O(n/log n)), arbitrary functions of the forms: done, no density
  needed (20336553);
- plus high-rank equality systems: done (20336601);
- MOD3∘AND∘MOD2: as above, window of O(log n) ranks;
- unbounded AND with "≢" tests, and the window: open to me.

## 5. A draft question (only if not already covered)

> Mixed moduli, the rank window. Let r = n^k, b = n/log n. A gate is the Boolean solution set of
> a linear system over F_3 in r Boolean variables; f is an XOR of at most n^c gates with
> density ≥ 2/3. Known: if every gate has rank ≤ b or rank ≥ 3b there is a 2^O(n) list meeting
> {f = 1} at every n (low-weight changes around an AC0[3] generator). Is there one when
> ranks between b and 3b occur? Enough: for every setting outside some O(b) coordinates, the
> low-rank part is nonzero on a 1/poly(3^b) fraction of the settings inside.

## Script

`chars.py`: C1/C2 the two lemmas over F_4; C3 the F_3 versions and the density bound; C4 the
rank bound for Boolean solutions.

## Sources

- https://arxiv.org/pdf/2612.00841 (read, introduction)
- https://eccc.weizmann.ac.il/report/2009/084 , https://eccc.weizmann.ac.il/report/2011/048/download ,
  https://www.math.princeton.edu/node/15542 , https://arxiv.org/pdf/2311.17440 ,
  https://dmtcs.episciences.org/289/pdf , https://cs.stanford.edu/~trevisan/cs254-10/lecture01.pdf
  (search result pages only)
