import SP300.Main
import SP300.Weil284

/-- **Card 6be784f8be1c, the yes-direction for every `k ≥ 11`.** For every field `K` with `2^k` elements, `k ≥ 11`,
there is a ratio `lam ≠ 0` for which the plain vote test with `h = 1` and `d = lam` is invariant under `x + h` and
`v + d`, accepts at most a third of all pairs, and accepts more than half of the points of every line
`v = (a^2 + a) x`. The character-sum bound is theorem `X` of `SP300.Weil284` (hub statement d98ada269fa2). -/
theorem SP300.vote_test :
    open Finset Classical in
∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (k : ℕ),
  Fintype.card K = 2^k → 11 ≤ k →
  ∃ lam : K, lam ≠ 0 ∧
  (let q := Fintype.card K
  let tr := fun x : K => ∑ i ∈ range k, x^((2 : ℕ)^i)
  let h : K := 1
  let d : K := lam
  let vote := fun (s v : K) => if tr (v/s) = 0 then (1 : ℕ) else 0
  let test := fun (x v : K) => x ≠ 0 ∧ x ≠ h ∧
    3 ≤ vote x v + vote x (v+d) + vote (x+h) v + vote (x+h) (v+d)
  (∀ x v, (test (x+h) v ↔ test x v) ∧ (test x (v+d) ↔ test x v)) ∧
  3 * (univ.filter fun z : K × K => test z.1 z.2).card ≤ q^2 ∧
  ∀ a : K, q < 2 * (univ.filter fun x : K => test x ((a^2+a)*x)).card) :=
  SP300.vote_of_weil X

#print axioms SP300.vote_test
