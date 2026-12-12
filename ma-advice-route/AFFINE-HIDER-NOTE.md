# An affine-selector hider with an exact small recognizer (working note)

Written 2026-12-12 19:00. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = computed here (`hider.py`, under fate); **memory**
= from memory; **light** = read through, found consistent; "mine" marks my own remarks.
Unconditional. The cited final version of Guruswami–Umans–Vadhan (Theorem 3.3) is
still unread here; I rely on the ECCC version read in project 180 and on the
expander form checked exhaustively there at small size.

## Verdicts

| item | verdict |
|---|---|
| (1) the binomial modulus E = Z^M − c | **correct** (proved; exact over GF(16) and GF(32)) |
| (1) the column formula | **correct** (proved; exact). In fact (f^(H^s) mod E)(a) = f(a·γ_s) for binary f, so L_a is evaluation at m points |
| (2) coverage and the size count | **correct** (proved, given the expander theorem) |
| (3) **the exact recognizer** | **correct** (proved). My toy implementation agrees with true membership on all 4,096 tapes (R = 12), all 65,536 tapes (R = 16, two bases), and 6,000 sampled tapes at t = 1 (R = 30) |
| (4) bit cost | **light**: block generation exact; the regime arithmetic holds for large n but not yet at n = 2¹⁰ |
| (5) scope | agreed (mine): a barrier for tests that only look for a ball inside an unknown affine slice |

## 1. The modulus

- If θ^M = c and c has order Q − 1, then for each prime p dividing M (so p | Q − 1) the p-part of
  the order of θ is the p-part of M(Q − 1), and for other primes it is that of Q − 1. So the
  order is M(Q − 1). The degree of θ is the least b with M(Q − 1) | Q^b − 1, that is M | 1 + Q + … + Q^(b−1);
  as Q ≡ 1 (mod M) that sum is ≡ b, so b = M and E is irreducible. ✓ (This also follows
  from the standard criterion for binomials; **memory**: Lidl–Niederreiter, Theorem 3.75.)
- Script J1: the least b equals M for (r, l) = (4,4), (5,5), (4,8), (6,12), (10,40). J2: over
  GF(16) and GF(32), Z^M − c has no root and Z^(Q^b) ≡ Z first at b = M.
- **Columns.** Z^(i·H^s) = Z^i·(Z^M)^(i(H^s−1)/M) ≡ Z^i·γ_s^i, so the i-th column of L_a is ((a·γ_s)^i)_s, and for binary
  f, L_a(f) = (f(a·γ_s))_s. ✓ (J2: 1,152 comparisons with real polynomial arithmetic mod E.)

## 2. Coverage

- With message length M, h = H and m stages, the expander bound gives more than
  Q − M·H·m ≥ 3Q/4 neighbours per message for sets of size ≤ H^m, and H^m ≥ 2^d. If every L_a were
  non-injective on the row space V of B, V would have at most Q·|V|/2 neighbours. So
  some L_a is injective on V. ✓
- Injectivity on the row space is surjectivity of B on U_a = im(L_aᵀ). A section J: F₂^d → U_a
  with B·J = I gives B·(J·b + (I + J·B)·x) = b; the columns of I + J·B span ker B; and
  J·b + (I + J·B)·x = x + (element of U_a) is within t of U_a when x has weight ≤ t. ✓
- |W| ≤ Q·2^(ml)·b(R, t) = 2^((m+1)l)·b(R, t), and (m+1)·l = d + O(√(d·r) + r). ✓ (Script J5: the overhead is
  4.0 to 4.5 times √(d·r) at the sizes tried.)

## 3. The recognizer

- **Recurrence.** A centre is u_i = Σ_s Tr(λ_s·(a·γ_s)^i). It is annihilated by the product of the
  distinct minimal polynomials over F₂ of the a·γ_s, of degree ≤ w = m·l with constant term
  1. ✓
- **Windows.** If x is within t of a centre u, at least t + 1 of the 2t + 1 windows are
  clean. Any recurrence G fitted on a clean window annihilates u everywhere: G applied
  to u satisfies u's own reversible recurrence and vanishes at w consecutive places.
  So backward extension from a clean window gives the true first 2w bits, the vote
  is right, and refitting on the prefix regenerates u. ✓
- **No false positives.** A candidate v is accepted only if dist(x, v) ≤ t and its first 2w
  bits agree with some u′ ∈ U_a. Then v − u′ is annihilated by a product of two reversible
  recurrences of total degree ≤ 2w and vanishes on 2w places, so v = u′. ✓
- **Finding a.** For a genuine centre the minimal recurrence P is squarefree and splits
  over F_Q with roots among the conjugates of the a·γ_s. In F_Q[X]/P, multiplying by Tr(b·X)
  keeps the roots with that trace bit 1; going through a basis leaves a nonempty
  set of roots with all trace bits fixed, hence one root β. Some conjugate of β
  divided by some γ_s is a valid a. ✓ An invalid P can only lead to rejection.
- Toy implementation of the whole procedure as described (script J3), with field
  sizes far below the real choice of Q, so coverage is not tested there:
  - R = 12, GF(16), one base, w = 4, t = 0: |W| = 51; 0 disagreements on all 4,096 tapes;
  - R = 16, GF(16), two bases, w = 8, t = 0: |W| = 891; 0 disagreements on all 65,536 tapes
    (here R exceeds M = 15 by one; the recognizer does not use R ≤ M);
  - R = 30, GF(32), one base, w = 5, t = 1, 189 centres: centres with 0 and 1 errors all
    accepted (3,000), centres with 2 errors and random tapes all rejected and all
    truly outside W (3,000); 0 disagreements.
  An exhaustive test with t ≥ 1 is out of reach, since 2w(2t+1) ≤ R forces R ≥ 24.

## 4. Bit cost (light)

- Block-wise generation, next block = low_w(high_w(F·block)·F⁻¹ mod X^w): exact on 200 random
  recurrences (script J4). ✓
- Regime (script J5): 2w(2t+1) ≤ R and k⁶ ≪ R·k hold with enormous room for a > 7g. But
  "d = k − ⌈k^(3/4)⌉ absorbs the seed overhead and log₂ b(R, t)" is asymptotic: at n = 2¹⁰, a = 15,
  g = 2 the overhead (5.5·10⁴) plus log₂ b (1.5·10⁴) exceeds k^(3/4) = 3.3·10⁴; at n = 2²⁰ it
  holds. The claim for large n stands.
- Not checked: the O(k⁶) gate count of the short computations and the Karatsuba count.

## 5. Scope (mine)

- Compared with 180: there the hidden exceptional set was abstract; here W is
  explicit, meets every affine slice of codimension ≤ d in a whole test ball, and has
  an exact small recognizer, so the all-ones table is hidden from any test confined
  to W. It limits the "polynomial argument on an unknown slice" plan as stated.
- As the post says, it is not a barrier for algorithms that read the description.

## Script

`hider.py`: J1–J2 modulus and columns; J3 recognizer against true membership; J4 block
generation; J5 arithmetic. `lemma_core.py`: field arithmetic (from project 174).
