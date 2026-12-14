import SP312.Final4
import SP312.Len

/-!
# The combined theorem: small circuits are counted in `2^(O(eps n))` steps
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP271 SP271.Machines Turing

/-- **Small circuits are counted in `2^((5K+2) eps n)` steps, given the counting theorem.** One machine `M'`
and one constant `K`; for every `eps > 0` there is `n0` such that for every `n ≥ n0` and every circuit `C` on
`n` inputs with gates reading at most two wires and `4 * C.size + 13 ≤ eps * n * sqrt (log2 n)`, there are a
regular circuit `C'` on `r' ≤ n` inputs with `count C = 2^(n - r') * count C'` and a number of steps
`t ≤ 2^((5K+2) eps n)` within which `M'`, started on the word `encC C' r'`, outputs `count C'`. -/
theorem small_circuits_fast (hMain : MainResults.MainTheorem) :
    ∃ (M' : TM2ComputableAux Bool Bool) (K : ℕ), ∀ eps : ℝ, 0 < eps → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ C : Circuit, (∀ g ∈ C.gates, g.inputs.length ≤ 2) →
      ((4 * C.size + 13 : ℕ) : ℝ) ≤ eps * n * Real.sqrt (MainResults.lg n) →
      ∃ (r' : ℕ) (C' : Circuit) (t : ℕ), 1 ≤ r' ∧ r' ≤ n ∧ Reg C' r' ∧ C'.size = C.size + 3 ∧
        Fintype.card {x : Fin n → Bool // C.eval (List.ofFn x) = true} =
          2 ^ (n - r') * Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true} ∧
        Nonempty (TM2OutputsInTime M'.tm ((encC C' r').map M'.inputAlphabet.invFun)
          (some ((MainResults.binary (r' + (C.size + 3))
            (Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true})).map
              M'.outputAlphabet.invFun)) t) ∧
        (t : ℝ) ≤ (2 : ℝ) ^ ((5 * K + 2 : ℝ) * eps * n) := by
  obtain ⟨M', K, P, h⟩ := circuit_counter_all hMain
  refine ⟨M', K, fun eps heps => ?_⟩
  obtain ⟨n1, h1⟩ := timeMin_small' K eps heps
  obtain ⟨n2, h2⟩ := poly_small P eps heps
  obtain ⟨n3, h3⟩ := size_small eps heps
  refine ⟨max (max n1 n2) (max n3 (max 1 ⌈1 / eps⌉₊)), fun n hn C hC hle => ?_⟩
  have hn1 : n1 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 : n2 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 : n3 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn4 : max 1 ⌈1 / eps⌉₊ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hnpos : 1 ≤ n := (le_max_left _ _).trans hn4
  have hx : 1 ≤ eps * n := by
    have : 1 / eps ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn4)
    rw [div_le_iff₀ heps] at this
    linarith
  have hg : C.size ≤ n ^ 2 := h3 n hn3 C.size hle
  obtain ⟨r', C', hr1, hr2, hreg, hsize, hcount, hrun⟩ := h C n hC hnpos
  refine ⟨r', C', _, hr1, hr2, hreg, hsize, hcount, hrun, ?_⟩
  have hm : 4 * (C.size + 3) + 1 = 4 * C.size + 13 := by ring
  have b1 : (MainResults.timeMin K 3 (4 * (C.size + 3) + 1) (r' + (C.size + 3)) : ℝ) ≤
      (2 : ℝ) ^ ((5 * K : ℝ) * eps * n) :=
    h1 n hn1 _ _ (by omega) (by rw [hm]; exact hle)
  have b2 : ((P.eval (encC C' r').length : ℕ) : ℝ) ≤ (2 : ℝ) ^ (eps * n) :=
    h2 n hn2 _ (r' + C'.size) (by rw [hsize]; omega) (encC_length C' r')
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have e1 : (2 : ℝ) ^ (eps * n) ≤ (2 : ℝ) ^ ((5 * K + 1 : ℝ) * (eps * n)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have e2 : (2 : ℝ) ^ ((5 * K : ℝ) * eps * n) ≤ (2 : ℝ) ^ ((5 * K + 1 : ℝ) * (eps * n)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have e3 : (2 : ℝ) * (2 : ℝ) ^ ((5 * K + 1 : ℝ) * (eps * n)) = (2 : ℝ) ^ (1 + (5 * K + 1 : ℝ) * (eps * n)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have e4 : (2 : ℝ) ^ (1 + (5 * K + 1 : ℝ) * (eps * n)) ≤ (2 : ℝ) ^ ((5 * K + 2 : ℝ) * eps * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  push_cast
  linarith

end SP312

#print axioms SP312.small_circuits_fast
