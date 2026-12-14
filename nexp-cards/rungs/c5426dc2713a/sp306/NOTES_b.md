# 306 (b): the census barrier, machine-checked, and the quantitative oracle theorem

Written 2026-12-14 22:20 local. The Lean part is compiled; the complexity-theoretic wrapping (sections 2-4) is
by hand.

## 1. What is machine-checked (lean/CensusBarrier.lean, 252 lines, Mathlib only, standard axioms)

Model. An oracle is a finite set S of pairs (index, free part), index a natural number, free part in a finite
type Phi. For an advice value a (finite type alpha) and an input p, `Acc a p S` is ANY predicate with
certificates of size at most Q:
  hcert: Acc a p S -> exists C, |C| <= Q and for all S', (for all w in C, w in S' iff w in S) -> Acc a p S'.
`TopBit code S p`: some element of S has the largest index in S and `code index p` holds.

`SP306.census_barrier (T m Q) (code)`: if any two indices i != i' below T have a position p < m with
code i p and not code i' p, if |alpha| < T and |alpha| * T * m * Q < |Phi|, then there is a nonempty S with
one element per index, all indices below T, such that every a has an input p < m with
not (Acc a p S iff TopBit code S p).
`SP306.census_barrier_top`: code i p := (i = p), m = T. The language "p is the largest index present".
`SP306.census_barrier_bits (d Q)`: code = binary numeral of the index followed by its complement, T = 2^d,
m = 2d: fewer than 2^d advice values fail on a language with 2d inputs, if |alpha| 2^d 2d Q < |Phi|.
`handin/census_barrier_bits.lean` (253 lines, 13,777 bytes) ends with `theorem X` whose statement
(`stmt_bits.txt`) has all definitions inlined; 1.40 s, peak RSS 6,685,880 kB (bare import: 6,680,600 kB).

Proof (deterministic; it replaces the probabilistic argument of the 304 notes). Fix a certificate for every
accepting triple. Choose free parts f(0), f(1), ... greedily: f(j) avoids every free part that occurs with
index j in a certificate of any (a, p, S_i) with i < j, where S_i = {(k, f(k)) : k <= i}. At most
|alpha| * T * m * Q free parts are excluded. If a is right on S_i and on S_i' with i < i', take p with
code i p and not code i' p: a accepts p on S_i; S_i' agrees with S_i on the certificate (the new elements were
chosen outside it), so a accepts p on S_i'; but the top index of S_i' is i' and code i' p fails. So each a is
right on at most one level, and T > |alpha| levels leave one on which no a is right.

Why the model covers nondeterministic oracle machines: `Acc a p S` = "N with advice a accepts p with oracle
B + S". An accepting computation asks at most Q = running time questions, and any oracle giving the same
answers to them has the same accepting computation. Questions about strings that are not chain elements are
answered NO under every S.

## 2. One round: Buhrman's census advice is optimal up to one bit, relative to an oracle

Strings of length 2^n are read as (first n bits = index, rest = free part). TOP_A = {x in {0,1}^n : x is the
largest index occurring in A at length 2^n}. One round of 2^n parallel questions "is there an element with
index v" decides it, so TOP_A is in EXP^(NP^A) with parallel queries, and by Buhrman's theorem (census = number
of indices present, n+1 bits; the argument relativizes) it is in NEXP^A/(n+1).
With `census_barrier_top` for alpha = {0,1}^(n-1), T = 2^(n-1) + 1 <= 2^n, Q = 2^(n^k),
Phi = {0,1}^(2^n - n) (the hypothesis 2^(n-1) T^2 Q < 2^(2^n - n) holds for large n) and the usual stage
construction (section 4): there is an oracle A with TOP_A not in NEXP^A/(n-1).

## 3. r rounds: about r n / 2 advice bits are needed, relative to an oracle

Let r(n) <= 2^n/(4n) and d = floor(r(n) n / 2). Strings of length 2^n are read as (first 2d bits = key, rest =
free part); index i < 2^d has the key "numeral of i, most significant bit first, followed by its complement",
so lexicographic order of keys is the order of indices. BITS_A = {x < 2d : bit x of the key of the
lexicographically largest element of A at length 2^n is 1}.
- Upper bound: prefix search, n key bits per round (2^n parallel questions "is there an element with prefix
  p v", all v of length n). ceil(2d/n) <= r(n) rounds, time 2^O(n). By the round-by-round census argument
  BITS_A is in NEXP^A/(r(n)(n+1)).
- Lower bound: `census_barrier_bits` with alpha = {0,1}^(d-1), Q = 2^(n^k), Phi = {0,1}^(2^n - 2d); the
  hypothesis 2^(d-1) 2^d 2d 2^(n^k) < 2^(2^n - 2d) holds for large n because 4d <= 2^(n-1). (The positions of
  the machine-checked code are a fixed permutation of the key positions.) So there is an oracle A with BITS_A
  not in NEXP^A/(floor(r(n) n / 2) - 1).
Consequences. (i) r(n) = 2^n/(4n): advice 2^n/8 - 1 is not enough; in particular E^(NP^A) is not inside
NEXP^A/poly. This is Theorem 5 of the 304 notes with a simpler proof. (ii) r(n) = n^c: advice below n^(c+1)/2
is not enough, while r(n)(n+1) suffices: the census is incompressible up to the factor 2 + o(1), level by level.
The "r n / 10" remark of the 304 notes is superseded by this.

## 4. The stage construction (by hand, standard)

Fix the advice bound b(n) (n-1 in section 2, d-1 in section 3). List the nondeterministic oracle machines N_e
with clocks 2^(n^k), each pair (e, k) once. At stage s take the s-th pair and n_s so large that the hypothesis
of the lemma holds with Q = 2^(n_s^k) and that 2^(n_s) exceeds every string length that an earlier stage's
machine can ask about at its length; let B be the union of the earlier sets; apply the lemma to
Acc a p S := "N_e with advice a accepts p with oracle B + (strings encoded by S)" and add the strings of the S
it returns. Later stages add only longer strings than N_e can ask about at length n_s, so N_e fails with every
advice of length b(n_s) at length n_s relative to the final oracle.
Not machine-checked: this section, and the identification of oracle machines with the predicate Acc.

## 5. Status of the pieces

| statement | status |
|---|---|
| census_barrier, _top, _bits | Lean, compiled, standard axioms |
| oracle with TOP_A in NEXP^A/(n+1) but not NEXP^A/(n-1) | by hand from the lemma |
| oracle with BITS_A (r rounds) not in NEXP^A/(r n/2 - 1) | by hand from the lemma |
| E^(NP^A) not inside NEXP^A/poly | by hand from the lemma; the statement is listed in the Complexity Zoology |
