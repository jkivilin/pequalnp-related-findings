# Wedge emptiness versus Max-IP: a characterisation and a partial barrier (working note)

Written 2026-12-13 19:04. Nothing was posted. Status words: **proved** = short argument
given here, not machine-checked; **cited** = literature, with the mark
[abs] (abstract or search summary seen today) or [mem] (from memory);
**exact** = `pieces.py`, `pieces2.py` (self-contained, `python3 -I` under fate,
both passed on the first run); **open**.

## Outcome

Neither a reduction (R) nor a full barrier (S). What I have:
1. **A characterisation (proved):** a non-adaptive reduction whose encodings
   act separately on points and wedges exists if and only if the membership
   matrix is a union of polylog many one-sided pieces, each the sign pattern
   of a bilinear form in polylog dimension, realizable with Boolean vectors and polylog-bit weights. So the card is exactly a
   question about that matrix class.
2. **A barrier for one piece (cited):** already for K = 2 a single piece
   needs dimension (log N)^(Ω(log log N)), which is not polylog.
3. **No barrier for several pieces, and a warning:** unions of pieces are
   far stronger than one piece. The Hadamard matrix, of sign-rank ≥ √N, is a
   union of O(log N) pieces of dimension O(log² N). So sign-rank lower bounds alone cannot
   give (S).
4. **A weak bound for low-degree pieces (proved)** and small experiments
   that show no sign of a barrier at toy sizes.

## 1. Literature

| item | content | mark |
|---|---|---|
| Bun–Mande–Thaler, "Sign-rank can increase under intersection" (ICALP 2019) | intersections of two majorities on n bits have sign-rank n^(Ω(log n)); matches the Klivans–O'Donnell–Servedio upper bound | [abs] |
| Razborov–Sherstov, "The sign-rank of AC⁰" | AND_m of ORs of m² ANDs has sign-rank 2^(Ω(m)) | [mem] |
| Forster | Hadamard N × N has sign-rank ≥ √N | [mem] |
| Chen–Williams, "An equivalence class for orthogonal vectors" (SODA 2019) | Max-IP, Min-IP, Exact-IP, OV equivalent in O(log n) dimensions; reductions to OV from Σ₂ communication protocols and from hashing | [abs] |
| dominance: equivalent to OV; rank bucketing (Chan and others) | the known reductions bucket coordinates by rank, i.e. they are **not** separate encodings | [mem] |
| Chen 2018 | THR as a disjoint OR of exact thresholds (Hansen–Podolskii): K = O(1) at cost D^(O(K)) | read in project 255 |

I found nothing on intersections of polylog many halfspaces against
inner-product problems (three searches; a miss is possible).

## 2. The characterisation

Model: q calls fixed in advance. In call c every point p is sent to at
most L Boolean vectors φ^c_j(p) and every wedge x to at most L vectors ψ^c_i(x), by maps that
see only that point or that wedge; the call returns the maximum weighted
inner product over all pairs; the answer is any function g of the q numbers.

**Lemma 1 (proved).** Let 𝒳, 𝒫 be any sets of wedges and points of
the allowed format (for example all of them), and v_c(x, p) = max_(i,j) ⟨ψ^c_i(x), φ^c_j(p)⟩_w. With T_c(p) = max of v_c(x′, p) over x′ ∈ 𝒳 not containing p:
**p ∈ x if and only if v_c(x, p) > T_c(p) for some c.**
- "If": by definition of T_c.
- "Only if": for each c pick x_c ∈ 𝒳 not containing p with v_c(x_c, p) = T_c(p). If v_c(x, p) ≤ T_c(p) for all c, the instances ({x_1..x_q}, {p}) (answer no) and the same with x added
  (answer yes) have q + 1 and q + 2 objects and return the same q numbers.
So the membership matrix on 𝒳 × 𝒫 is a union of q·L² matrices [⟨ψ(x), φ(p)⟩_w > T(p)], each contained in it
and each of sign-rank ≤ D′ + 1.

**Converse (proved).** A union of m′ pieces [⟨ψ_s(x), φ_s(p)⟩_w ≥ θ_s] with Boolean vectors and
bounded weights gives a reduction with m′ calls.

**Limits of the model.**
- Adaptive calls: the encodings then depend on earlier answers, and the
  same argument gives a union over transcripts, 2^(polylog N) pieces. No barrier
  below would survive that.
- Instance-dependent encodings (sorting, rank bucketing) are outside
  the model; the known dominance reductions use them.

## 3. One piece is not enough (cited)

Two majorities on n = log₂ N bits, as a wedge with K = 2 over the points {0,1}^n: sign-rank
n^(Ω(log n)) = (log N)^(Ω(log log N)) [abs], so no single piece of polylog dimension. With K ≈ log^(1/3) N the
Razborov–Sherstov function gives 2^(Ω(log^(1/3) N)) [mem]. Since K = 2 does reduce through
poly(D) pieces, this only shows that several pieces are necessary.

## 4. Why sign-rank cannot finish the job (proved; exact)

Over {0,1}^n × {0,1}^n the set [⟨x,p⟩ odd] is the union of the level sets [⟨x,p⟩ = e], e odd, and [⟨x,p⟩ = e] is the sign
pattern of 1/2 − (⟨x,p⟩ − e)², of rank ≤ C(n,2) + n + 1. Script E1: n = 6, 8: union exact, ranks 22 and 37, against
Forster's 8 and 16 for the whole matrix. At these sizes the pieces are larger; O(n²) beats 2^(n/2) from n = 14 on. The
same lifting turns any condition "a bilinear value lies in a small set"
into few pieces. A barrier must use one-sidedness, not sign-rank.

## 5. Low-degree pieces on the Minsky–Papert shape (proved; exact)

Take the counts case: wedge condition c_i ≥ 1 for all i ≤ m, c_i = ⟨x_i, p_i⟩ ∈ [0, b] (a block of
non-disjointness tests; a WE instance with K = m). A piece that is a
polynomial condition Q(c) > 0 of degree q has sign-rank ≤ (mb)^q.
- **Bound (proved).** On the curve c_i(t) = (t − (2i−1))², t = 0..2m, some c_i vanishes at every odd t.
  Q∘c has degree 2q and is ≤ 0 at the m odd points, so it is positive at
  no more than q + 1 even points: **at least (m+1)/(q+1) pieces**, when b ≥ (2m−1)².
  Script E2: the bound q + 1 is attained for all (m, q) tried.
- This is linear in m, so it is no barrier against polylog many
  pieces, and it says nothing about pieces that are not polynomials in
  the counts.
- **Experiments (exact, greedy with an LP at each step; upper bounds
  only).** Quadric pieces covering [1,b]^m while avoiding every grid point with a
  zero coordinate: m = 3: 2, 3, 3, 5, 6, 7 pieces for b = 4, 6, 8, 12, 16, 25; m = 4, b = 6: 8; m = 5, b = 4: 7.
  Degree 1 cannot cover at all (15 of 36 points at m = 2, b = 6). So few
  quadrics suffice at these sizes, with growth about log b at m = 3. I
  cannot tell from this whether the number stays polynomial in m.
- General wedges are harder than this case: with signed values the
  forbidden set is a slab, not a hyperplane.

## 6. Status of the card

- (R): **open.** A route worth trying: prove that [1,b]^m has a cover by poly(m, log b) pieces
  of constant degree (the experiments do not contradict it), then
  handle signed values.
- (S): **open** beyond one piece. It is equivalent to showing that
  "unions of polylog halfspace matrices of polylog dimension" does not
  contain "intersections of polylog halfspace matrices", i.e. that this
  class is not closed under complement. I know no technique for
  one-sided unions of low-sign-rank pieces.

`hub-answer.txt` is a draft answer for the card (under 2000 characters).
