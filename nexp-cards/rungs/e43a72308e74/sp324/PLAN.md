# PLAN 324: the pair-plane chain in Lean, and C2 for the polynomial basis (time-capped)

Planner: Fable, 2026-12-15. Executor: Opus subagent. Protocol: `pnp-tools/RESEARCH-PROTOCOL.md`.
Jobs capped at 8 GB (`fate run --mem 8G --name sp324 -- nice ...`; fate does not hold the cap, watch it).
Sources: `side-project321_workdir/NOTES.md` (L1-L9, C2), `side-project321_workdir/REVIEW.md` (subset-sum form),
`side-project321_workdir/lean/plane_identity.lean` (style), `side-project320_workdir/lean/build.sh` (build).

## 1. Goal

Part A (certain): machine-check the chain that reduces "heavy pair planes of an aligned image" to the conjecture
C2, so others can use it: L1, L2, L3, L5 (simple form), L6, L8, L9 of 321 and the subset-sum form of R(t).
Part B (uncertain, capped at 2 hours): C2 for the polynomial basis {1, x, ..., x^(n-1)} of
K = F2[x]/(x^n + x^k + 1) (irreducible trinomial), or the strongest partial statement provable.

## 2. Setting for Lean (one file, Mathlib only, no sorry, no native_decide, standard axioms)

    variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ} (e : K ≃+ (Fin n → ZMod 2))
    def wt (x : K) : ℕ := (Finset.univ.filter fun i => e x i ≠ 0).card
    def Disj (x y : K) : Prop := ∀ i, e x i * e y i = 0
    def R (t : K) : ℚ := ∑ x : K, if Disj e x (t * x) then (1/2 : ℚ) ^ (wt e x + wt e (t * x)) else 0
    def L (t : K) : ℕ := (Finset.univ.filter fun x : K => Disj e x (t * x)).card
    def Q (c : K) : ℚ := ∑ x : K, ∑ y : K,
      if x ≠ 0 ∧ y ≠ 0 ∧ Disj e x y ∧ Disj e (c * x) (c * y)
      then (1/2 : ℚ) ^ (wt e x + wt e y + wt e (c * x) + wt e (c * y)) else 0
`e` plays the role of the coordinates in a basis; nothing else about the basis is used. The executor may change
names or use `K ≃ₗ[ZMod 2] _`; every change of a statement must be listed in DONE.md with the reason.

Targets (statements as intended; all for every K, n, e as above):
  A1 (L2, sum rule).      ∑ t : K, R e t = 2 ^ (n + 1) - (3/2 : ℚ) ^ n
                          and R e 0 = (3/2) ^ n, R e 1 = 1.
  A2 (L2, unweighted).    ∑ t ∈ univ.erase 0, (L e t : ℚ) = 3 ^ n - 2 ^ n.
  A3 (subset-sum form).   R e t = (1/2 : ℚ) ^ n * ∑ A : Finset (Fin n),
                            ((Finset.univ.filter fun x : K =>
                               (∀ i ∈ A, e x i = 0) ∧ (∀ i, i ∉ A → e (t * x) i = 0)).card : ℚ)
  A4 (L3, second moment). ∑ t ∈ univ.erase 0, R e t ^ 2
                            = 3 * 2 ^ n + 1 - 4 * (3/2 : ℚ) ^ n + ∑ c ∈ univ.erase 0, Q e c
                          and Q e 1 = (3/2) ^ n - 2 * (5/4) ^ n + 1.
  A5 (L1, pair plane).    ((Finset.univ.filter fun p : K × K × K =>
                              Disj e p.1 p.2.1 ∧ Disj e p.1 p.2.2 ∧ Disj e p.2.1 p.2.2 ∧ p.2.1 = t * p.2.2).card : ℚ)
                            = 2 ^ n * R e t
  A6 (L5, no chains).     for U : Finset (Fin n) and σ : Fin n → Fin n with
                            (∀ k ∈ U, t * e.symm (Pi.single k 1) = e.symm (Pi.single (σ k) 1)) and
                            (∀ k ∈ U, σ k ∉ U):   (5/4 : ℚ) ^ U.card ≤ R e t.
  A7 (L6, counting).      ∑ t ∈ (univ.erase 0).erase 1,
                            (Finset.univ.filter fun k : Fin n =>
                               ∃ j, t * e.symm (Pi.single k 1) = e.symm (Pi.single j 1)).card = n * (n - 1)
  A8 (L8, Markov).        for T > 0: ∑ t ∈ (univ.erase 0).filter (fun t => T ≤ R e t), R e t
                            ≤ (∑ t ∈ univ.erase 0, R e t ^ 2) / T
  A9 (L9, low weight).    with R_le w t the same sum as R restricted to wt x + wt (t * x) ≤ w:
                          ∑ t ∈ univ.erase 0, (R_le e w t - 1)
                            = ∑ j ∈ Finset.Icc 2 w, (n.choose j : ℚ) * (2 ^ j - 2) / 2 ^ j
Optional: the chain form of L5 (paths and cycles, bound 1.2^|U|), only after A1-A9.
Order of work: A8, A6, A7, A1, A2, A3, A9, A5, A4 (A4 is the longest: a three-way split of a double sum and the
change of variables c = y/x, v = t x). Hand proofs of all of them are in 321 NOTES.md; A3 is in 321 REVIEW.md
(the weight of a coordinate with bits (a, b) is ([a = 0] + [b = 0])/2; expand the product over coordinates).
Success test for part A: the file compiles under `lake env lean` in `pequalnp-proofs/lean`; a twin file with
`#print axioms` for A1-A9 shows only propext, Classical.choice, Quot.sound; lines, bytes, compile time and peak
RSS measured with `/usr/bin/time -v` and recorded. Partial success (a subset of A1-A9) is acceptable; list what
is missing.

## 3. Part B: C2 for the polynomial basis with a trinomial modulus (cap: 2 hours)

Statement aimed at: there is an absolute C such that for every n and every irreducible x^n + x^k + 1,
with e the coefficient coordinates, ∑_{t ≠ 0} R(t)^2 ≤ C 2^n. Measured: 2.96 to 4.12 times 2^n, n = 6..20 (321).
Steps:
  B1. Exact values for t = x^j: the unit-column graph is a union of paths; compute R(x^j) by transfer matrices,
      including the wrap-around columns, and prove a closed form or two-sided bound. Check against direct
      computation for n <= 20 (scripts self-contained, `python3 -I`, or C).
  B2. An upper bound for R(t) in terms of the structure of t: use A3 (R(t) = average over A of
      2^dim(t B_(A^c) ∩ B_A), B_J = polynomials with exponents in J). For t with k nonzero coefficients try to
      prove R(t) ≤ exp(c n 2^-k) or similar, and a matching statement for 1/t (R(t) = R(1/t)).
  B3. Assemble: split the sum over t by a structural parameter (number of terms of t or of 1/t, or the
      minimum of |u| + |M_t u| over u != 0) and bound each part. The dense part (most t) is the obstacle:
      state exactly what is needed there (for example "sum over the t outside the structured classes of
      (R(t) - 1)^2 ≤ C 2^n") and whether any tool gives it.
  Success test: a proved theorem, or a precise list: which classes of t are controlled, by which lemma, and
  the exact remaining statement, with numerics for n <= 20 showing each class's share of M2.
  Stop after 2 hours on part B whatever the state; do not let part B delay part A.

## 4. Risks and stop conditions

- A4 and A5 may take long in Lean; they may be delivered last or reported as not done.
- Part B is expected to end with a partial result. A wrong "proof" is worse than none: every inequality used
  for the dense part must be either proved or labelled as an assumption.
- Standing rules: own code only, no hub writes, write only inside `side-project324_workdir`, PROGRESS.md
  current (times from `date`), DONE.md at the end with measured facts, limits, and what was not done.

## 5. Estimates

Part A: 400-700 lines of Lean, 3-4 hours. Part B: 2 hours, capped. Total 5-6 hours.
