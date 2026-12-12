# Low-side errors, and one-high and many-high encoders (working note)

Written 2026-12-12 16:31. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** = computed here (`lowerr.py`, under fate);
"mine" marks my own remarks; "from memory" marks facts not looked up; **unsure** = not
settled. NEXP ⊆ P/poly appears only as a hypothesis of statements being checked; no
hardness hypothesis is used as a premise.
**Not read:** Theorem 3.7 of the cited version of Guruswami–Umans–Vadhan. Four download
attempts failed; the copy from project 131 (ECCC TR06-134) has a different numbering and
states the condenser form only. For claim 3 I compared the parameters with the basic
expander theorem of that paper as I remember it (from memory), and checked that theorem
exhaustively on one tiny case.

## The directions

Condition G(g, ℓ): at infinitely many n, on one live tag, for every sample of one high and
at most h/g low circuits there are seed-dependent decoders, chosen after the sample, with
≥ 3h/4 high-correct seeds and ≤ g/4 false-positive seeds per low circuit.
- **G(g, ℓ) for unboundedly many c, with gℓ < k·log₂(5/4) ⟹ NEXP ⊄ P/poly.**
- **NEXP ⊄ P/poly ⟹ G(g, ℓ)** for all g, ℓ ≥ 1 (the generator compressor ignores the seed and
  has no errors; the decoder is the identity).
- So G with gℓ < k·log₂(5/4) is equivalent to the separation: a reformulation. Claims 2 and 3
  are unconditional and concern larger budgets.

## Verdicts

| item | verdict |
|---|---|
| (a) claim 1, sufficiency and necessity | **correct** (proved) |
| (b) claim 2, one high: zero high errors, ≤ ⌈(n^c+1)/ℓ⌉ − 1 low errors | **correct** (proved; exact on 600 pairs over GF(16) and GF(256), bound attained) |
| (c) claim 3, many highs, sample-dependent decoders | **correct given the expander theorem** (Hall step proved; the theorem itself not read in the cited version, see above; exact on one tiny instance) |
| (d) what claims 2–3 mean | sample-dependent decoders are **not** the missing ingredient: claim 1 already allows them. What is missing is the size of the budget: unconditionally gℓ ≈ description length n^c; for the separation gℓ < 0.32·k with k ≤ n^(c − 3d − 1). The gap is the fixed polynomial n^(3d+1) between the description length of a batch circuit and its number of output symbols (mine, section 4) |

## 1. (a) Claim 1

- Split the h seeds into h/g groups of g and concatenate the g outputs of a group: gℓ bits
  per subset, below k·R(1/2). The rate lemma of 20342453 with the groups as seeds gives a
  centre P and i ∈ P such that more than half of the groups have a partner Q_G ∌ i agreeing
  with P at all g seeds of the group. ✓
- Heavy i: one high circuit [C ∈ P] and at most h/g low circuits [C ∈ Q_G]: an admissible
  sample.
- In a colliding group, a high-correct seed decodes the common output to one, which is a
  false positive of that group's own low circuit; at most g/4 are allowed. So with a
  fraction x > 1/2 of colliding groups the high-correct seeds number at most
  h(x/4 + 1 − x) < 5h/8 < 3h/4 (script W1). No decoder can exist; the machine never has to
  guess one. ✓
- Blank side and census as in 20342453. Necessity: under separation the errors are zero.

## 2. (b) Claim 2

The padded description is the coefficient vector of a polynomial of degree
≤ ⌈(n^c+1)/ℓ⌉ − 1 over GF(2^ℓ); the seed (n ≤ ℓ bits) is an evaluation point; the decoder for
the one high circuit accepts exactly its values. A different description gives a nonzero
difference polynomial, with at most that many roots. ✓ Script W2: at most t − 1 agreements
for t chunks, with equality for constructed pairs.

## 3. (c) Claim 3

- **Parameters** (from memory, not read). The basic graph has left vertices the polynomials
  of degree < n′ over F_q, degree q, right vertices F_q^(m+1), and every set of at most h₀^m left
  vertices has at least q − (n′ − 1)(h₀ − 1)m neighbours per vertex. With h₀ = 2, m = n²,
  q = D a power of two in (h/2, h] and n′ ≤ n^c + 1: sets up to 2^(n²), deficiency
  ≤ (n^c + 1)·n² = εD with ε ≤ 2(n^c + 1)n²/h, and log₂ M = (n² + 1)·log₂ D ≤ (n² + 2)·log₂ D. This matches
  the post's numbers.
- **Tiny exact case** (script W3). q = 8, degree < 2, m = 2: all 679,120 sets of at most 4 left
  vertices have at least 6 neighbours per vertex (in fact 8).
- **Padding.** Appending the unused seed bits to the neighbour label multiplies every
  neighbourhood by h/D: (1 − ε)h neighbours per vertex for sets up to 2^(n²). The label
  contains the seed, so the h neighbours of a vertex are distinct.
- **Hall** (proved; W3: 3,000 samples on the tiny graph). Give each sampled description
  (1 − ε)h copies with its whole neighbourhood. A set of copies touching a set T of
  descriptions has at most (1 − ε)h|T| members and at least that many neighbours. So each
  description gets (1 − ε)h private right vertices, i.e. seeds whose output is its own;
  labelling them with its class gives a decoder wrong on at most εh = 2(n^c + 1)n² seeds per
  example. ✓ Output (n² + 2)·log₂ D + n − log₂ D = O(n³) bits. The decoder depends on the sample.

## 4. (d) What this leaves (mine)

- **The condition of claim 1 already has sample-dependent decoders.** So the difference
  between claims 2–3 and the sufficient condition is not "one decoder for the whole
  promise".
- **It is the budget.** In claim 1 the false positives per low circuit must be ≤ g/4 with
  gℓ < 0.32·k. Claim 2 gives about n^c/ℓ of them, and switching off a quarter of the seeds
  lets the polynomial encoder meet the condition as soon as n^c/ℓ ≤ g/2, i.e.
  **gℓ ≥ 2·n^c, unconditionally** (proved: each low circuit has at most n^c/ℓ bad seeds; one
  must switch off its excess over g/4, at most (h/g)(n^c/ℓ − g/4) ≤ h/4 seeds in all).
  Claim 3 gives 2(n^c + 1)n² errors at ℓ = O(n³), the same order of gℓ.
- For arbitrary strings with arbitrary labels this is the truth up to a constant: the
  rate lemma is a counting bound and shows that the condition fails when gℓ is below
  0.32 times the logarithm of the number of strings.
- **For the separation** one needs gℓ < 0.32·k where k is the number of output symbols of the
  batch circuits, and k ≤ n^(c − 3d − 1) because each symbol costs n^(1+3d) gates. So the promise
  must buy a factor of about 6·n^(3d+1) over the generic encoders, for every c, at
  infinitely many n. The exponent 3d + 1 is fixed by the verifier. (Script W4: at n = 100,
  c = 6, d = 1 the unconditional budget is 2·10¹² against a needed 3.2·10³.)
- This agrees with the scale remark of the post: at length L with k = L/log^B L symbols the
  gap is the polylogarithmic factor between L/(ℓ·log^B L) and L/ℓ.
- Relation to 167: there the tolerance s I added is counted per seed and is tiny; here
  the tolerance is a constant fraction of each group, bought by taking g seeds at a time.
  Both are the same collision argument; neither says how a compressor could beat the
  counting bound on promised circuits.

## Script

`lowerr.py`: W1 the count; W2 polynomial agreements; W3 the tiny expander and the Hall step;
W4, W5 parameters and budgets.

## Later (2026-12-12 16:55)

pjscruggs quoted GUV-final Theorem 3.7 (p. 11) in comment 20342677:
- expansion ≥ (1−ε)D|S| for |S| ≤ Kmax;
- D ≤ 2(log₂ N)(log₂ Kmax)/ε;
- M ≤ (4Kmax)^(log₂ D);
- D and M are powers of 2.

With log₂ N = n^c + 1, log₂ Kmax = n² and ε = 2(n^c+1)n²/h, this gives D ≤ h and log₂ M ≤ (n² + 2)·log₂ D, as the post used. So claim 3 holds as stated, given that theorem.
