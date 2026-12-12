# Fermionic rank against every Clifford frame and under norm error (working note)

Written 2026-12-12 19:04. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = computed exactly here; **numeric** =
floating-point linear algebra with explicit matrices (`clifford.py`, `enumer.py`, under
fate); **memory** = from memory; "mine" marks my own remarks. Unconditional. Wei et al.,
Lemma 13 as read in project 183. Carlet's book (the Weil bound, Theorem 11) was not
fetched; the bound is used from memory and checked on small fields.

## Verdicts

| item | verdict |
|---|---|
| the withdrawal of 2^n/poly(n) (20345858) | **right to withdraw** (proved): with n flips B·ε² is of order B/2^n, which is huge |
| (B1) the two properties of the list | **correct** (proved; exact for n = 5..9) |
| (B2) the ball probability in any binary basis | **correct** (proved) |
| (B3) **the shift counting for a general Clifford** | **correct** (proved; numeric with explicit Cliffords on 6 and 8 qubits, every inequality in the chain checked per row) |
| (B4) the projection step | **correct** (proved; numeric) |
| (B5) version 1 (both variants) and version 2 | **correct** (proved). Version 2's margin is thin: B/2^n ≤ 2^(−0.000168·n) |
| (C1) the collision count L₀ | **correct** (proved; exact with explicit Cliffords, 16 runs) |
| (C2) the short differences | **correct** (proved; exact for l = 1, 2, 3 at small size) |
| (C3) the exponent 0.14 for stretched R | **correct** (proved): M/C = 2^(t(1+o(1))), and 0.14·log₂ 3 = 0.2219 < 1 − 2·H₂(0.07) = 0.2682 |
| (B6) scope | all Clifford frames and constant error are now covered for the list state itself; arbitrary extra amplitudes are not (only 20345569 handles those) |

## 1. (B1), (B2) The list

- A parity of the tape is Tr of a polynomial in x of odd degree ≤ 2⌈R/n⌉ − 1, so the sum is at
  most (degree − 1)·√N (**memory**: Weil). ✓ Script K1 (n = 5..9, two and three blocks): the
  largest sums are 8, 16, 16, 32, 16, 32, 32, 32, within (deg − 1)·√N and attaining it
  for even n.
- Differences: x + y = d ≠ 0 and x³ + y³ = d·x² + d²·x + d³ fix x up to two values. ✓ (K1: at most 2 ordered
  representations in every case.)
- Ball: a point of a radius-n ball agrees with the centre on n random coordinates with
  probability ≥ 1 − n²/R; for fixed coordinates the agreement probability of Δ is
  2^(−n)·Σ over the 2^n characters of bias², at most 2^(−n) + ε². The coordinates are independent
  linear forms in any basis. ✓

## 2. (B3) Shift counting for a general Clifford

- ⟨γ_S·Uψ, γ_T·Uψ⟩ = ⟨ψ| U†γ_S†γ_T U |ψ⟩, and U†γ_S†γ_T U is, up to a phase, the product of the pulled-back
  generators over S △ T: a Pauli with flip mask v = Σ of their flip masks. The 2R
  pulled-back generators are independent, so their flips span F₂^R. ✓
- v = 0 and S ≠ T: a nonidentity diagonal Pauli; the phases of ψ cancel; modulus ≤ ε.
  v ≠ 0: modulus ≤ r(v)/N, and (r(v)/N)² ≤ 2·Pr[Δ = v]. ✓
- Fix R generators whose flips are a basis. Columns T with the same set of redundant
  generators have distinct flips, all within radius p of one centre in that basis.
  So each part contributes at most ε² + 2·p_ball, and there are at most B parts:
  row sum of squares ≤ 1 + B·(ε² + 2·p_ball). ✓
- Script K2 (list (x, x³) over GF(8) and GF(16) with random phases; Cliffords: identity,
  all-Hadamard, and random products of 40·R gates H, S, CNOT; columns of degree p = 2, 3;
  15 runs). For every row checked (all rows except 25 sampled rows at 8 qubits, p = 3):
  - the pulled-back generators are Paulis and their flips span the space;
  - each off-diagonal Gram entry obeys its bound (ε or r(v)/N);
  - flips are distinct within every part; parts ≤ B; zero-flip terms ≤ B (observed ≤ 13);
  - row sum ≤ entrywise bound ≤ 1 + B·(ε² + 2·p_ball), with p_ball the exact maximum over all
    centres in the chosen flip basis.
  Example: 8 qubits, p = 3, random Clifford: M = 560, B = 93, largest row sum 3.73 ≤ 6.91 ≤ 105.6.
  At these sizes the final bound is very loose; what is tested is that every step of
  the chain holds for general Cliffords.

## 3. (B4) Projection

‖F(Uψ) − F(φ)‖_F² = M·δ² since each column is a unitary applied to the difference. With Π the
projector on the columns of F(φ): tr(Π·F·F†) ≥ M(1 − δ²), and tr(Π·F·F†) ≤ √rank·‖F†F‖_F. So
rank F(φ) ≥ M²(1 − δ²)²/‖Γ‖_F² ≥ M(1 − δ²)²/(largest row sum). Dividing by C = Σ_j C(R, p − 2j) gives the
border Gaussian rank. ✓ (K2: rank ≥ M/row sum in every run; the Cauchy–Schwarz step
on a perturbed vector.)

## 4. (B5) The corrected versions

- **Version 1.** t = ⌊n/(a·log₂ n)⌋: B ≤ (eR/t)^t = 2^((1 − 1/a + o(1))n), ε² = poly(n)/2^n, p_ball ≈ 2^(−n) + ε², so
  B·(ε² + 2p) = o(1); M/C = (1 + o(1))·2^t. ✓ The o(1) in the exponent is slow: log₂ B ≤ 0.875n at
  n = 2¹⁰, a = 3 (script K3), still giving B·ε² ≤ 2^(−0.08n).
- **Variant.** t = ⌊n/((a+1)·log₂ n)⌋: M = 2^(((a−1)/(a+1) + o(1))n), every off-diagonal squared entry is
  ≤ max(ε², 4/N²), so the row sum is 1 + M·poly(n)/2^n = 1 + o(1) with no counting at all. ✓
- **Version 2.** R = 2n, t = ⌊0.11R⌋: zero-flip terms ≤ B·4/2^n with B ≤ 2^(H₂(0.11)·R) = 2^(0.999832·n);
  nonzero flips ≤ M·4/2^(2n) with M = 2^(0.614537·R); exponent 0.614537 − 0.499916 = 0.11462. ✓
  (K3.) The first term decays like 2^(−0.000168·n), so "1 + o(1)" needs n in the tens of
  thousands; the statement is asymptotic.

## 5. (C) The repair for stretched R

- **Frobenius form.** ‖Γ‖_F²/M ≤ 1 + (L₀/M)·(ε² + 2p), p = Pr[Δ ∈ A(Ball_2t)]: the pairs with flip v number
  L_v ≤ L₀ (Cauchy on the multiplicities of A·S), zero-flip pairs give ≤ ε², and
  Σ over v ≠ 0 of L_v·2·Pr[Δ = v] ≤ 2·L₀·p. ✓
- **(C1) Self-orthogonality.** For u, u′ ∈ ker A of even weight the pulled-back products are
  diagonal Paulis, so they commute; Majorana products of even size commute exactly
  when |u ∩ u′| is even; conjugation preserves commutation. So u·u′ = 0. ✓
- **Enumerator.** With an information set I for K, the projection to the complement is
  also injective (a word supported in I is orthogonal to every pattern on I). Cauchy
  over the two projections: Σ_K w^|u| ≤ (1 + w²)^(|I|/2)·(1 + w²)^((2R−|I|)/2) = (1 + w²)^R. ✓
- **Pairs.** For fixed u = S + T the pairs are counted by (2z)^|u|·(1 + z²)^(2R−|u|); with w = 2z/(1 + z²):
  L₀·z^(2t) ≤ (1 + z²)^(2R)·(1 + w²)^R = (1 + 6z² + z⁴)^R. With z² = t/(6R): L₀ ≤ (6eR/t)^t·(1 + o(1)), and M ≥ (2eR/t)^t/poly(t),
  so L₀/M ≤ 3^t·poly(t). ✓
- **(C2)** l independent differences in A(Ball_2t) sum into A(Ball_2tl), of size ≤ 2^(2R·H₂(tl/R)) with
  tl/R → 0.07. The sum has Fourier coefficients bias^(2l), so squared ℓ₂ norm ≤ 2^(−R) + ε^(4l) = 2^(−R + o(R)).
  Cauchy: p^l ≤ 2^((H₂(0.07) − 1/2 + o(1))R), so p ≤ 2^(−(1 − 2H₂(0.07) − o(1))n). ✓
- **(C3)** (L₀/M)·ε² ≤ 2^(0.222n)·poly/2^n and (L₀/M)·2p ≤ 2^((0.2219 − 0.2682 + o(1))n), both o(1).
  M/C = C(2R, t)/((1 + o(1))·C(R, t)) = 2^(t(1 + o(1))) (script: log₂ ratio = 0.14000·n). ✓ The method's
  limit is c ≈ 0.148 in t = c·n (script L5).
- Script `enumer.py` (same lists and Cliffords, t = 2, 3, 16 runs): K is self-orthogonal;
  the enumerator bound at w = 0.2, 0.5, 1, 2; L_v ≤ L₀ for every v; L₀ within the pair
  bound; ‖Γ‖_F²/M ≤ 1 + (L₀/M)(ε² + 2p) with p exact (for instance 3.08 ≤ 6.68 at 8 qubits, t = 3);
  the l-fold bounds for l = 1, 2, 3. Observed L₀/M between 1.25 and 9.2, below 3^t.
- One slip of mine: I first named the script after a standard-library module, which
  broke the import; renamed, no effect on results.

## 6. Scope (mine)

- Covered now: every Clifford frame (which includes a second affine map after a
  partial Walsh transform, the gap I noted in 183) and constant Euclidean error,
  for the uniform list state with arbitrary phases.
- Not covered: a vector with arbitrary extra amplitudes on other tapes. That is
  what 20345569's pivot argument handled, but only for affine-then-Walsh frames
  and without error. The two results do not combine as they stand.
- The rank obtained is 2^(0.14n) (stretched R) or 2^(0.1146·R) (R = 2n), not the tight 2^(n − o(n)).

## Scripts

`clifford.py`: K1 list; K2 Gram row sums with explicit Cliffords; K3 numbers.
`enumer.py`: L1–L5 for part C.
