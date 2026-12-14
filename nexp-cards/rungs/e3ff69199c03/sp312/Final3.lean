import SP312.Final
import SP312.Reduce

/-!
# The conditional circuit counter for every circuit of fan-in at most two
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP271 SP271.Machines Turing

/-- **From the counting theorem to every hub circuit of fan-in at most two.** One machine `M'`, one constant
`K`, one polynomial `P`: every circuit `C` on `r ≥ 1` inputs with gates reading at most two wires has a
regular circuit `C'` on `r'` inputs (`1 ≤ r' ≤ r`, three more gates) with
`count C = 2^(r - r') * count C'`, and `M'`, started on the word `encC C' r'`, outputs `count C'` within
`P(|word|) + timeMin K 3 (4 * (C.size + 3) + 1) (r' + (C.size + 3))` steps. -/
theorem circuit_counter_all (hMain : MainResults.MainTheorem) :
    ∃ (M' : TM2ComputableAux Bool Bool) (K : ℕ) (P : Polynomial ℕ), ∀ (C : Circuit) (r : ℕ),
      (∀ g ∈ C.gates, g.inputs.length ≤ 2) → 1 ≤ r →
      ∃ (r' : ℕ) (C' : Circuit), 1 ≤ r' ∧ r' ≤ r ∧ Reg C' r' ∧ C'.size = C.size + 3 ∧
        Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} =
          2 ^ (r - r') * Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true} ∧
        Nonempty (TM2OutputsInTime M'.tm ((encC C' r').map M'.inputAlphabet.invFun)
          (some ((MainResults.binary (r' + (C.size + 3))
            (Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true})).map
              M'.outputAlphabet.invFun))
          (P.eval (encC C' r').length +
            MainResults.timeMin K 3 (4 * (C.size + 3) + 1) (r' + (C.size + 3)))) := by
  obtain ⟨M', K, P, h⟩ := circuit_counter hMain
  refine ⟨M', K, P, fun C r hC hr => ?_⟩
  obtain ⟨r', C', h1, h2, hreg, hsize, hcount⟩ := regular_form C hC r hr
  have := h C' r' hreg (by rw [hsize]; omega) (by rw [hsize]; omega)
  rw [hsize] at this
  exact ⟨r', C', h1, h2, hreg, hsize, hcount, this⟩

end SP312

#print axioms SP312.circuit_counter_all
