# Avoiding one nearly constant truth table (working note)

Written 2026-12-12 18:17. Nothing was posted. A focused check, as agreed: full treatment for the two
questions asked, lighter for the rest. Status words: **proved** = short argument
re-derived here (paper, not machine-checked); **exact** = computed here by enumeration
(`guv.py`, under fate); **read** = statement read in a fetched paper; **memory** = from
memory; **light** = read through and found consistent, not re-derived in detail; "mine"
marks my own remarks. The claim is an equivalence with NEXP ⊄ P/poly, so a
reformulation; the separation appears only as one side, and no hardness hypothesis
is used as a premise.

Papers: the cited final version of Guruswami–Umans–Vadhan could again not be fetched.
I fetched the ECCC version (TR06-134, `paper-guv-final/`), whose numbering differs:
its Section 3 construction and Lemma 3.1 were **read**; the post's Theorems 3.3, 3.7, 1.5
and Lemma 4.1 of the final version were **not read**. Williams's Theorem 3.1 is used as
read in project 169. The survey on locally decodable codes was not fetched.

## Verdicts

| item | verdict |
|---|---|
| (1) shared all-seeds cost: Q·poly(K, log Q) bit gates; description ≤ R·poly(n, log R), exponent independent of a | **correct** (proved; every component exact at small size) |
| (1′) the condenser with h = 2 over a field of characteristic 2 | **fine** (read: the construction fixes "an integer parameter h" and the proof uses no relation between h and the characteristic; exact, exhaustively, over GF(8)) |
| (2) order of R, K, L, S and e, b, a, d | **no circularity** (proved). The order is: language → d → one predicate → e → S → b → K → a |
| (3) random-line decoding | **correct** (proved; exact for q = 4, n = 2 fully and q = 8, n = 3 sampled) |
| (4) exception reduction | **correct** (proved) |
| (5) converse | **correct** (light) |
| the endpoint induction and the priority argument | **light**: same structure as 20342625 and 20342974, checked in 169 and 173 |

## 1. The shared all-seeds cost (asked)

What A(i, x) must compute for one x: all K polynomials f_j, each at all Q field elements,
then per field element an extractor on (K+1)·log Q bits over all its seeds, a copy of B
per seed pair, and one majority.
- **Vanishing polynomials.** P_j(X + v_j) = P_j(X) + P_j(v_j), so P_(j+1) = P_j·(P_j + P_j(v_j)) vanishes exactly on the
  larger span; it is additive, with at most j + 1 nonzero coefficients, all at powers of
  two. ✓ (Script C1: GF(8), GF(16), GF(32).)
- **Evaluation on the whole field.** Divide by P_(j−1) (sparse, O(j·2^j) operations); on each of
  the two cosets P_(j−1) is a constant c, so the polynomial equals V + c·U there; recurse.
  T(2^j) = 2·T(2^(j−1)) + O(j·2^j) gives O(Q·log² Q). The inverse solves for U and V and recombines at
  the same cost. ✓ (Script C2: equal to naive evaluation, inverse recovers the
  coefficients; 48, 143, 400 multiplications for Q = 8, 16, 32 against Q·log² Q = 72, 256, 800.)
- **Squaring modulo E.** Products of degree below 2R ≤ Q by evaluation and interpolation.
  rev(g) = rev(E)·rev(quotient) + X^(R−1)·rev(remainder), so the reversed quotient is rev(g)·rev(E)⁻¹ mod X^(R−1),
  with the reciprocal precomputed and hard-wired. ✓ (Script C3: equal to the naive
  remainder; the whole K-stage table at all seeds equal to naive, R = 5, K = 4, Q = 32.)
- **Total.** K stages of a constant number of size-Q transforms: O(K·Q·log² Q) field
  operations, each poly(log Q) bit gates. Per field element: poly(K, log Q, n^b) for the
  extractor over its poly(K·log Q) seeds and the copies of B. With Q ≤ 32·R·K and K = n^(b+2):
  gates ≤ R·n^(c_b)·polylog(R), and wire fields add a factor O(log(R·n)) = O(a·log n). So the
  description is ≤ R·n^(c_b)·(a·log n)^(O(1)) ≤ R·n^(g(a)) once g(a) > c_b + 1 and n is large. The exponent c_b
  depends on b only. ✓
- Honest note on the small runs: at R = 5, Q = 32 the shared computation is not cheaper
  than naive evaluation (6,286 multiplications against a few hundred). The saving is
  asymptotic: K·Q·log² Q against K·Q·R, and R = n^a is far above log² Q.
- **The condenser.** In the ECCC version: C(f, y) = (f_0(y), …, f_(m−1)(y)) with f_i = f^(h^i) mod E for an
  integer h, and at most h^m − 1 messages are bad for any set of that many outputs,
  provided q ≥ n·m·(h − 1)/ε. With h = 2, m = K, ε = 1/16 that condition is Q ≥ 16·R·K, the post's choice
  of Q. ✓ The proof counts roots of Q(Z, Z^h, …) over the extension field and needs no
  relation between h and the characteristic. (Script C4, exhaustive over GF(8), degree
  ≤ 1, two stages: for all 43,744 sets of at most 3 outputs at most 3 messages are
  bad; all 679,120 sets of at most 4 messages have at least 6 = Q − (R−1)·K neighbours per
  message.)
- Not read: the final version's statements giving "within 1/16 of min-entropy K" and
  the extractor with loss 1/2 and logarithmic seed. The ECCC version's Theorem 1.3 is
  an extractor of that kind (read: its statement).

## 2. The order of the parameters (asked)

1. The paired priority language, with tag bound 2n and cutoff 2^(n^4), is fixed first. Under
   containment it has a verifier with rejection circuits of size ≤ n^d. The cutoff
   covers the predictor's cost 2^(O_d(n²·log² n)) for every d, so the language does not depend
   on d.
2. One predicate takes n, D, the tag, the selector's program, the step number and R, K,
   L, S in binary. It is one machine for all values of those inputs, so Williams's
   Theorem 3.1 gives one exponent. Since D is part of the input, e may depend on d; it
   does not depend on R, K, L, S or on the program.
3. S = n^(e+1). The base sampler B uses polynomially many copies of D and of the size-S
   indexer and never sees y, so b depends on d and e only.
4. K = n^(b+2). Then a is taken large: g(a) ≥ b + 3 for 2^(n+K) ≤ 2^(n^(g(a))), and g(a) > c_b + 1 for the
   description. R = n^a ≤ 2^n for large n, so it is a legal binary input.
Nothing chosen later feeds back: e is fixed before a although the histories depend on
a, because the theorem's exponent is uniform in the inputs of one predicate. This is
the pattern of 169 and 173, not the circularity of note 131. ✓ The criterion asks for
machines "for unbounded a", which is what step 4 needs.

## 3. Lighter checks

- **Line decoding** (proved). F_y is multilinear, so of degree ≤ n < q − 1 on a line; Σ over the
  field of t^e is 0 for 0 ≤ e < q − 1; in characteristic 2 the punctured sum is F_y(i). The q
  copies of the flip b cancel because q is even. At most a 4τ fraction of either half
  has aligned gap ≤ δ/2, every query is uniform in its half, so a bad hit has
  probability ≤ 4qτ = 1/32; Hoeffding adds 2q·e^(−32n). Error below 1/8 at every address, for
  every y that fails to contract. ✓ (Script C5.)
- **Exceptions** (proved). If 2^K tapes were wrong at one address, B on the uniform
  distribution over them would fail with probability ≥ 1/2, but its coins are within
  1/8 of uniform. So fewer than 2^(n+K) tapes spoil any address. ✓
- **Converse** (light). The generator fools the single test A(0^n, x); a forbidden table
  agrees with A(0^n, ·) on all but a 2^(n^(g(a)) − R) fraction, so complementing the generated
  majority avoids it. ✓

## 4. Their open direction (mine)

- **A selector exists trivially at a larger clock.** Fix all but n^(g(a)) + 2 tape bits and take
  the majority of A(0^n, x) over that subcube; output its complement at address 0. A
  forbidden table has at most 2^(n^(g(a))) exceptional tapes, fewer than half the subcube, so
  it is avoided. This takes 2^(n^(g(a)))·L time, which exceeds 2^(O(n)) exactly because g(a) ≥ 2.
- So the whole difficulty is the exponent of the exceptional set. With at most 2^(O(n))
  exceptions the selector would be unconditional. The reduction gives 2^(n+K), and K
  must exceed the number of coins of B. Bringing K down to O(n) means running B on
  O(n) bits of entropy, which is the derandomization one started with.
- In the literature's terms this is quantified derandomization (see our note 177)
  for general circuits of size N^(1+o(1)) on N = R inputs with 2^(N^(o(1))) exceptional inputs,
  nondeterministically with tags. From **memory**: Goldreich and Wigderson, who
  introduced the notion, already show by this kind of error reduction that very few
  exceptions do not make general circuits easier; the known algorithms that exploit
  a small exceptional set all use structure of a restricted class (restrictions for
  AC⁰ and sparse threshold circuits). I see no handle for general circuits.

## Script

`guv.py`: C1 vanishing polynomials; C2 additive FFT; C3 squaring modulo E and the K-stage
table; C4 the condenser over GF(8); C5 line decoding. `lemma_core.py`: field arithmetic
(from project 174).
