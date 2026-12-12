# Density lists for sparse mixed-modulus sums: the MOD2∘MOD3 core (working note)

Written 2026-12-12 11:23. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here (`density.py`, under fate); **paper** = read
in the supplied CHLLTV text (`paper-chllt26/`, Corollary 4.4 and its proof); **unsure** = not
settled. Literature beyond that paper is from search result pages only.

## Verdicts

| item | verdict |
|---|---|
| does Corollary 4.4 fool our sums directly? | **no** (proved). It covers the terms made of literals; it does not cover characters, and no change of variables fixes that |
| "F ≠ 0" = F³ sparse? | yes within the class (M³ terms), so Boolean-valuedness is not the problem |
| what Corollary 4.4 does give | every sum of S products of **literals** over F_4 is fooled (its proof extends from monomials to literals of both signs); and it reduces the general question to terms of the form (at most t literals) × (one character) |
| the core that remains | **sums of characters over F_4**, which contain depth-2 MOD2∘MOD3 exactly (exact identity). I found no generator or density list for that class |
| the density τ needed to close 132's windows | rank version: τ > 4s·2^(−b) with M = s·3^b, i.e. τ ≥ 4·s^1.63·M^(−0.63); unary version: τ > 4s·(√3/2)^T with M = s·36^T, i.e. τ ≥ 4s·(M/s)^(−0.04). Any τ ≥ M^(−0.04) closes both (proved) |
| step 2 (full hitting argument) | not available: step 1 fails |
| step 3: the obstacle and a question | below; question text in `question.txt` (578 characters) |

## 1. Corollary 4.4 and why it does not apply

As printed: "For every field F, there is an explicit PRG that ε-fools all Boolean-valued
S-sparse polynomials over F on n Boolean inputs, with seed length Õ(log²(S/ε)·log² n·log(1/ε))",
where "S-sparse" means at most S monomials in the multilinear representation. The proof
restricts by a coordinatewise majority of three strings: each coordinate is set to 0 or to
1 with probability 1/4 each, and a monomial of degree above t dies with probability
1 − (3/4)^t, leaving a polynomial of degree ≤ t, which Theorem 4.3 fools.

- **Boolean-valuedness is fine.** F takes values in F_4 and [F ≠ 0] = F³. A product of unary
  factors on the same variable is unary, so F³ is a sum of at most M³ products of the same
  kind. Script D5 for literal products.
- **Literals are covered** (proved). A product with more than t literals, of either sign, is
  killed with probability ≥ 1 − (3/4)^t (a literal is falsified with probability 1/4), so
  the proof of Corollary 4.4 goes through for sums of S products of literals with
  coefficients in F_4. That is the AND-of-literals part of the class.
- **Characters are not** (proved). A character x ↦ Π λ_i^(x_i) = Π (1 + (λ_i − 1)·x_i) on a
  support of size σ has all 2^σ monomials (script D3), and no restriction kills it: its
  factors never vanish. After the restriction a general term is (at most t literals) × (a
  character on its remaining support), still of unbounded degree.
- **No change of variables helps.** In the variables y_i = ω^(x_i) characters are monomials, but
  the domain is {1, ω}^r, where nothing can be set to 0; the map y = 1 + ω²·x is affine, so it
  preserves degree (Theorem 4.3) but not sparsity. Sparse in the character basis and sparse
  in the monomial basis are different notions, as for Fourier-sparse versus monomial-sparse
  functions over F_2.

## 2. What the remaining class is

- **It contains depth-2 MOD2∘MOD3 exactly** (exact, script D1). For tests
  T_j = [l_j(x) ≡ a_j mod 3]: 1 + Σ_j (1 + ω^(l_j − a_j) + ω^(2(l_j − a_j))) = 1 + XOR_j T_j in F_4. So the
  complement of an XOR of M MOD3 gates is "F ≠ 0" for a sum of 2M + 1 characters. A density
  list for character sums is in particular one for parities of MOD3 gates.
- Over F_3 the same function is a product: (−1)^(XOR T_j) = (−1)^M·Π_j (1 + (l_j − a_j)²) (script D2):
  M quadratics, total degree 2M. So Theorem 4.3 does not apply over F_3 either.
- The complex Fourier expansion over Z_3 has L1 norm (5/3)^M, so generators for modular sums
  (error ε per character) only help for M up to about the square root of the seed length.
- **The ball is not a density list** (exact, script D4): f = [|x| ≢ W mod 3] has density 2/3 on
  the cube and about W/r on the ball of radius W around 0 (r = 120, W = 6: 0.052).

## 3. What τ is needed, and that nothing else is

(proved) Let H₁ be a list on which every sum of M products that is nonzero on half the cube
is nonzero with density ≥ τ, and H₂ the outputs of the CHLLTV generator for AC⁰[3] at error
τ/(8s). Take H = H₁ ⊕ H₂ (all sums).
- A shifted gate is a gate, so each high gate has density ≤ η + τ/(8s) on H, for every fixed
  element of H₁. A shifted sum of products is a sum of products with the same density on the
  cube, so the low part has density ≥ τ on H, for every fixed element of H₂.
- If every high gate has density η ≤ τ/(8s) on the cube, the high gates together have
  density ≤ τ/4 on H, and f = 1 on at least 3τ/4 of H.
- Rank version (equality systems, η = 2^(−ρ)): put every gate of rank < b = log₂(8s/τ) in the low
  part. M = s·3^b. With τ = M^(−c) this is consistent iff c < 1/log₂ 3 = 0.63, and then
  b = O(log s). There is no window.
- Unary version (η ≤ (√3/2)^t): low part t < T = log(8s/τ)/log(2/√3), M = s·36^T; consistent iff
  c < log(2/√3)/log 36 = 0.040.
So the two properties need not be obtained from one construction, and **τ ≥ M^(−0.04)** (or
M^(−0.63) for equality gates) suffices; a generator-type list would give τ ≈ 1/2.

## 4. The obstacle, precisely

A deterministic 2^(O(n)) list on which every parity of polynomially many MOD3 gates that is
1 on half the cube is 1 with density 1/poly. Everything in 132 reduces to this (plus literals,
which Corollary 4.4 handles), and it is the smallest mixed-modulus class: depth 2.
- Lower bounds for the class are classical (MOD_m∘MOD_q circuits need exponential size for
  AND; search pages), so no lower-bound barrier is visible.
- I found no generator, hitting-with-density result or correlation bound against an explicit
  function for it (searches on MOD2∘MOD3, CC⁰[6], depth-2 composite moduli; the
  Lovett–Mukhopadhyay–Shpilka generator is for one prime). **Not a claim that it is open.**
- Why the usual routes fail here (my reading): restrictions do not simplify MOD3 gates;
  the L1 norm is exponential in the number of gates; the function is a product of M
  quadratics over F_3 on overlapping variables, where generators for products need
  disjoint blocks; and a Nisan–Wigderson route would need an explicit function with small
  correlation against parities of MOD3 gates composed with juntas, which I do not know.

## 5. Question (578 characters, in question.txt)

> Fooling a parity of MOD3 gates. Let r = n^k and let f be the XOR of at most n^c tests [l_j(x) = a_j mod 3], l_j linear forms on r Boolean inputs (depth-2 MOD2 o MOD3). Is there a deterministic 2^O(n)-time multiset H in {0,1}^r, at every n, such that Pr_cube[f = 1] >= 1/2 implies Pr_H[f = 1] >= n^(-O(1))? Known: the low-weight ball hits f but with density about W/r only; the single-prime generators of CHLLTV do not apply; lower bounds for this class against AND are classical. Equivalent form: sums over F_4 of n^c characters w^(l(x)). A yes closes the mixed-moduli windows.

## Script

`density.py`: D1, D2 the two identities; D3 monomial count of a character; D4 the ball;
D5 cubes of literal sums.

## Sources (search result pages only)

- https://eccc.weizmann.ac.il/report/2010/033 (Lovett, Mukhopadhyay, Shpilka)
- https://eccc.weizmann.ac.il/report/2021/002/download/ , https://arxiv.org/pdf/1504.04675

## Coordinator's remark (2026-12-12 12:05)

`density.py` was rerun (all parts match), and Corollary 4.4 was checked in the paper text.

One claim is narrowed. Section 3 needs a density list for sums of products of characters and literals, but the question covers pure character sums only. A density list for MOD2∘MOD3 is therefore **necessary** for this route, because it is a special case. That it is also **sufficient** with literal factors is not shown here: Corollary 4.4 handles literal products alone, and the two lists do not obviously combine for mixed terms. The question text was reworded accordingly (`question2.txt`).
