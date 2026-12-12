# Deep adaptive trees via phase polynomials, and mixing characteristics (working note)

Written 2026-12-12 11:33. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **checked** = computed here (`phases.py`, under fate; complex
arithmetic to 1e-9, so "numerical" rather than exact where phases are involved); **paper** =
their argument re-derived, or a statement read in a fetched paper; **unsure** = not settled.
Papers read: CHLLTV (`paper-chllt26/`, Theorem 3.3, Corollary 3.4 and its proof); the
abstract of Fu–Fu, arXiv 2611.02385 (`paper-2611.02385/`); the abstract page of ECCC
TR26-369 (`paper-tr26-369/`).

## Verdicts

| item | verdict |
|---|---|
| (a) the bound 2(t+w)η + p·3^(t+w)·2^(−⌊n/(wL)⌋), L = 64(p−1)²D² + 1 | **correct** (paper; the mass induction checked on random trees) |
| Corollary 3.4(3) applies to arbitrary degree-D phases over F_p with that L | yes; quoted below |
| the parameter choice (depth n/polylog for AC⁰[p^a] queries, relative error 2^(−w)) | correct |
| (b) mixing characteristics **side by side** (tests mod 2 and mod 3 at different nodes or in one system) | costs **no extra mass**; for linear tests the correlation bound is elementary: c_L^k with c_3 = 0.6495 (proved; constants checked). For degree ≥ 2 it needs a correlation bound for polynomials mod 6 against the table's hard function, which CHLLTV does not give (unsure) |
| (b) **composing** characteristics (a parity of M MOD3 tests) | exponential mass is **forced** in the degree-one dictionary: at least ρ^(−M) with ρ → 2/3, against (5/3)^M for the direct expansion (proved; constants checked). So the phase method reaches M ≈ n/polylog gates and not polynomially many. This is the MOD2∘MOD3 core of note 133 |
| literature | nothing found that removes the exponential mass; the most recent results on the neighbouring class give only polynomial lower bounds (below) |

## 1. (a) The steps

**Corollary 3.4(3), as printed** (under the conditions of Theorem 3.3: h a Boolean-valued
versatile function on ℓ = 2m + 1 bits, H the XOR of k copies on disjoint blocks, n = kℓ):
"Suppose that F = F_p is a prime field, and let ω = e^(2πi/p). For any polynomial
P : {0,1}^n → F_p of total degree at most d,
|E_x[ω^(P(x))·(−1)^(H(x))]| ≤ (p/2)·(√(2/π)·4(p−1)d/√ℓ)^k."
Majority is versatile over every field (stated after Lemma 3.1). With ℓ = L = 64(p−1)²D² + 1
the bracket is below 0.4, so the bound is at most (p/2)·0.4^k ≤ p·2^(−k). It holds for every
polynomial of degree ≤ D over F_p, with no other condition. **Applies as used.**

**Step 1 (true path).** For fixed x only the t nodes on its true path and the w output bits
of its leaf matter; if their approximants are right at x, the tree of frozen approximants
follows the same path and gives the same output. So the frozen tree differs from the real
one with probability ≤ (t + w)η at each x, and signs differ by at most twice that on
average. The tree may have 2^t nodes; that does not enter. Correct.

**Step 2 (mass).** 1[F = 0] is the average of ω^(λ·F) over λ, mass 1, and each λ·F has degree ≤ D;
the complement has mass ≤ 2. Phases multiply by adding their polynomials, so the degree
stays ≤ D along a path. For the tree: mass(node) ≤ mass(pass child) + 2·mass(fail child)
≤ 3·max, so 3^t over all paths, with unrelated queries in the two subtrees. A selected leaf
bit contributes 1 − 2·[Q = 1], mass ≤ 3; at most w of them. Correct.
Script P1: 120 random trees of depth ≤ 4 mixing tests mod 2 and mod 3: the expansion
reproduces the tree at every point and its mass is at most 3^depth.

**Step 3.** For a nonzero output character pick a selected block and fix the others: the
phase becomes a degree-≤D polynomial on that block, which is an XOR of ⌊n/(wL)⌋ majorities.
Sum the masses. Correct.

**Parameters.** w = ⌈log² n⌉, η = 2^(−4w), D = polylog n from the pointwise approximation
(CHLLTV use d = O(log^(Δ−1)(s)·log(1/ε)) in the proof of Theorem 4.5), L = polylog, k = n/polylog.
p·3^(t+w)·2^(−k) ≤ 2^(−2w−1) allows t = n/polylog; 2(t + w)·2^(−4w) is far below 2^(−2w). Then
|Pr[match] − 2^(−w)| ≤ 2^(−2w). Polynomial time, every length, explicit table. Correct.
As the post says, the statement is about the whole tree and says nothing about a rare leaf.

## 2. (b) Mixing characteristics

**Side by side: no mass is lost** (proved). If some nodes test systems over F_2 and others
over F_3 (or one node tests both kinds), each indicator is still an average of phases, and a
product of a phase (−1)^P and a phase ω^Q is the single phase e^(2πi·R/6) of a polynomial R mod 6
with the same degree bound. The 3^(t+w) count is unchanged (script P1 uses exactly such
trees). What is needed instead is a bound for |E[(−1)^H·e^(2πi·R/6)]|.
- *Degree one* (proved; constants checked). A linear phase is a product of unary factors, and
  H is an XOR of majorities on disjoint groups, so the expectation factorises over groups:
  the bound is c_L^k with c_L = max over unary sixth-root factors of |E[(−1)^(Maj_L)·Π u_i^(x_i)]|.
  Script P2: c_3 = 0.6495, c_5 = 0.6563, c_7 = 0.6484, c_9 = 0.6230, c_11 = 0.5903, c_13 = 0.5555;
  the maximum is at a genuinely mixed character (a primitive sixth root), and it is well
  above the pure-parity value. So **adaptive trees of depth n/O(w) whose nodes test
  systems of linear equations mod 2 and mod 3 on the input bits, with such tests at the
  leaves**, are handled by the same table with L = 3: correlation ≤ 3^(t+w)·0.65^(⌊n/(3w)⌋).
  The same works for any fixed set of moduli.
- *Degree ≥ 2* (unsure). One needs correlation bounds for polynomials mod 6 against the
  table's hard function. CHLLTV's theorem is for fields. They note that the earlier bounds
  of Bourgain, Green–Roy–Straubing and Chattopadhyay "worked for composite moduli as well",
  but those are for the MOD_q function as target and decay like exp(−n/c^d), so they would
  give constant degree at best, and with a different table. Not worked out.

**Composition: exponential mass is forced in the linear dictionary** (proved; checked).
Take the sign of a parity of M MOD3 tests on disjoint blocks of s bits.
- The direct expansion has mass (5/3)^M: each sign 1 − 2T is 1/3 minus (2/3)(χ + χ̄).
- Any expansion into characters Π u_i^(x_i) (sixth roots) has mass at least
  1/max_χ |E[f·χ̄]|, and for these characters the correlation factorises over blocks:
  max = ρ(s)^M. Script P3: ρ(2) = 0.661, ρ(3) = 0.650, ρ(6) = 0.672, ρ(12) = 0.6667, tending to 2/3
  (attained by the test's own character). So the mass is between 1.5^M and 1.667^M.
- Consequence: by phases, a parity of M MOD3 tests is handled for M up to about n/polylog
  (directly, or as a tree of depth M; only F_3 phases occur, so Corollary 3.4(3) with p = 3
  and d = 1 suffices), and not for M = n^c. With phases of higher degree the lower bound on
  mass needs an XOR lemma for mixed phases, which I do not have; so "forced" is proved only
  for linear phases.
- This is the same wall as in note 133: a parity of polynomially many MOD3 gates.

**Literature** (search pages and abstracts).
- Fu and Fu, arXiv 2611.02385 (Nov 2026), abstract: for MOD2 ∘ MOD3 ∘ MOD2[2] circuits
  computing a MOD_q predicate they obtain polynomial bounds only ("its gate count is
  Ω_q(n^(4/3)/log(2 + n))"), via exact product representations over F_3. Their sequel
  2612.00841 (read for 132) says explicit superpolynomial lower bounds for
  MOD2 ∘ MOD3 ∘ MOD2 are open.
- ECCC TR26-369 (Byramji, Dahiya, Lovett, Dec 2026): tight correlation of Majority with
  degree-d polynomials over F_2 under a special distribution; one prime, not relevant to
  mixing.
- Nothing found on correlation or generators for a parity of MOD3 gates, or on mixed phases
  of polylogarithmic degree. **Not a claim that these are open.**

## Script

`phases.py`: P1 the mass induction on mixed trees; P2 the constants c_L; P3 the constants
ρ(s).

## Sources

- https://arxiv.org/pdf/2611.02385 (abstract read) ; https://eccc.weizmann.ac.il/report/2026/369/ (abstract page read)
- search result pages only: https://www.ccs.neu.edu/home/viola/papers/corr-survey.pdf ,
  https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/ACAW09/ACAW09EEEC.pdf
