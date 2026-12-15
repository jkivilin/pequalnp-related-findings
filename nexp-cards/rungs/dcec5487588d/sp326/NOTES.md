# NOTES 326: Lean statements fixed before proving

Scope: independent check of the reply of 2026-12-15 09:12Z by anItalianGeek on card dcec5487588d.
The construction is theirs; these statements verify it.

File: `lean/Sp326.lean` (namespace `Sp326`), Mathlib only. Check twin: `lean/Sp326Check.lean`.

## Definitions

```lean
def Q (n : ℕ) (y : Fin n → ZMod 2) : ZMod 2 :=
  ∑ j : Fin (n / 2), y ⟨2 * j, _⟩ * y ⟨2 * j + 1, _⟩      -- 0-indexed form of sum_{j=1..m} y_{2j-1} y_{2j}
def F (n : ℕ) (x y : Fin n → ZMod 2) : Fin n → ZMod 2 := fun i => x i * Q n y
def dot (u v : Fin n → ZMod 2) : ZMod 2 := ∑ i, u i * v i
def chi (c : ZMod 2) : ℝ := if c = 0 then 1 else -1                 -- (-1)^c
-- normalized Walsh absolute sum of the sign of a.G, for any G : F2^n x F2^n -> F2^n
def walshL1 (G : (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)) (a : Fin n → ZMod 2) : ℝ :=
  ∑ α, ∑ β, |(4 ^ n : ℝ)⁻¹ * ∑ x, ∑ y, chi (dot a (G x y) + dot α x + dot β y)|
-- multilinear F2 polynomial of degree <= d computing coordinate / graph indicator
def CoordDegLe (G) (d : ℕ) : Prop := ∀ i, ∃ p : MvPolynomial (Fin n ⊕ Fin n) (ZMod 2),
  (∀ v, p.degreeOf v ≤ 1) ∧ p.totalDegree ≤ d ∧ ∀ x y, MvPolynomial.eval (Sum.elim x y) p = G x y i
def GraphDegLe (G) (d : ℕ) : Prop := ∃ p : MvPolynomial (Fin n ⊕ Fin n ⊕ Fin n) (ZMod 2),
  (∀ v, p.degreeOf v ≤ 1) ∧ p.totalDegree ≤ d ∧
  ∀ x y z, MvPolynomial.eval (Sum.elim x (Sum.elim y z)) p = if z = G x y then 1 else 0
```

Multilinear representations over F2 are unique, so `GraphDegLe G d` says exactly "graph indicator degree <= d"
and `CoordDegLe G 3` says "every coordinate is cubic or lower" (uniqueness is standard and not formalized;
the multilinearity clause is included so that the hypothesis is the card's, not a weaker one).
If multilinearity costs too much time, it is dropped and this is listed as a deviation in DONE.md
(then "exists a polynomial of degree <= d", which is equivalent by multilinear reduction).

## Theorems

- T0 `coord_cubic (n) : CoordDegLe (F n) 3`.
- T1 `graph_degree (n) : GraphDegLe (F n) (n + 2)`.
- T2 `walshL1_eq (n) (a) (ha : a ≠ 0) : walshL1 (F n) a = 1 + 2 ^ (n / 2) - (2 ^ (n / 2) : ℝ)⁻¹`
  and `walshL1_ge (n) (a) (ha : a ≠ 0) : (2 : ℝ) ^ (n / 2) ≤ walshL1 (F n) a`.
- T3a `hyp_degree (n) (hn : 4 ≤ n) : GraphDegLe (F n) (n + Nat.log 2 n)`.
- T3b `beats_every_C (C : ℝ) : ∃ N, ∀ n ≥ N, ∀ a : Fin n → ZMod 2, a ≠ 0 → (n : ℝ) ^ C < walshL1 (F n) a`.
- T3c `card_answer_no : ¬ CardYes`, where
  ```lean
  def CardYes : Prop := ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ G, CoordDegLe G 3 → GraphDegLe G (n + Nat.log 2 n) →
    ∃ a b : Fin n → ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      walshL1 G a ≤ (n : ℝ) ^ C ∧ walshL1 G b ≤ (n : ℝ) ^ C ∧ walshL1 G (a + b) ≤ (n : ℝ) ^ C
  ```
  (two vectors over F2 are linearly independent iff both are nonzero and distinct; n^C is Real.rpow.)

## Proof route (planned)

T1: p = prod_i (1 + Z_i) + Qpoly * (prod_i (1 + Z_i + X_i) - prod_i (1 + Z_i)); prod (1+Z_i) = [z = 0],
prod (1 + Z_i + X_i) = [z = x], Q in {0,1} selects F = 0 or F = x.
T2: chi(s q) = (1 + chi s)/2 + (1 - chi s) chi(q)/2; orthogonality sum_x chi(g.x) = 2^n [g = 0];
W(n, b) := sum_y chi(Q y + b.y) satisfies W(n+2, cons b0 (cons b1 b)) = P(b0,b1) W(n, b) with |P| = 2,
P(0,0) = 2, so sum_b |W(n,b)| = 2^(n + n/2) and W(n,0) = 2^(n - n/2). Walsh coefficient at alpha = 0 is
(d + h)/2, at alpha = a is (d - h)/2, else 0 (d = [beta = 0], h = 2^-n W).
