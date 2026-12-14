import SP312.Final5
import SP312.Label

/-!
# The label of a circuit is the label of its regular form
-/

namespace SP312

open PEqualNP.CircuitLowerBounds

/-- With `c = 2^(n - r') * c'` and `r' ≤ n`: `2 c > 2^n` exactly when `2 c' > 2^r'`. -/
theorem label_scale (n r' c c' : ℕ) (hr : r' ≤ n) (hc : c = 2 ^ (n - r') * c') :
    2 ^ n < 2 * c ↔ 2 ^ r' < 2 * c' := by
  have hn : 2 ^ n = 2 ^ (n - r') * 2 ^ r' := by rw [← pow_add]; congr 1; omega
  have hp : 0 < 2 ^ (n - r') := by positivity
  rw [hc, hn, show 2 * (2 ^ (n - r') * c') = 2 ^ (n - r') * (2 * c') by ring]
  exact Nat.mul_lt_mul_left hp

/-- **The majority label of every circuit of fan-in at most two is the majority label of a regular circuit
with three more gates.** No factor has to be applied to the count that the machine outputs. -/
theorem label_regular (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (r' : ℕ) (C' : Circuit), 1 ≤ r' ∧ r' ≤ n ∧ Reg C' r' ∧ C'.size = C.size + 3 ∧
      (2 ^ n < 2 * Fintype.card {x : Fin n → Bool // C.eval (List.ofFn x) = true} ↔
        2 ^ r' < 2 * Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true}) := by
  obtain ⟨r', C', h1, h2, h3, h4, h5⟩ := regular_form C hC n hn
  exact ⟨r', C', h1, h2, h3, h4, label_scale n r' _ _ h2 h5⟩

end SP312

#print axioms SP312.label_regular
