import SP312.Final
import SP312.Normal

/-!
# The conditional circuit counter for circuits of fan-in at most two (all inputs read)
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP271 SP271.Machines Turing

/-- **From the counting theorem to every circuit of fan-in at most two whose inputs are all read.** One machine
`M'`, one constant `K`, one polynomial `P`: for every hub circuit `C` on `r ≥ 1` inputs with gates reading at
most two wires, every input read by some gate, and at least two wires, `M'`, started on the circuit word of
the normal form `norm C r` (two more gates), outputs the number of accepting inputs of `C` within
`P(|word|) + timeMin K 3 (4 * (C.size + 2) + 1) (r + (C.size + 2))` steps. -/
theorem circuit_counter_fanin2 (hMain : MainResults.MainTheorem) :
    ∃ (M' : TM2ComputableAux Bool Bool) (K : ℕ) (P : Polynomial ℕ), ∀ (C : Circuit) (r : ℕ),
      (∀ g ∈ C.gates, g.inputs.length ≤ 2) → 1 ≤ r → (∀ v < r, ∃ g ∈ C.gates, v ∈ g.inputs) →
      2 ≤ r + C.size →
      Nonempty (TM2OutputsInTime M'.tm ((encC (norm C r) r).map M'.inputAlphabet.invFun)
        (some ((MainResults.binary (r + (C.size + 2))
          (Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true})).map M'.outputAlphabet.invFun))
        (P.eval (encC (norm C r) r).length +
          MainResults.timeMin K 3 (4 * (C.size + 2) + 1) (r + (C.size + 2)))) := by
  obtain ⟨M', K, P, h⟩ := circuit_counter hMain
  refine ⟨M', K, P, fun C r hC hr hread hw => ?_⟩
  obtain ⟨hreg, hsize, -, hcount⟩ := normal_form C hC r hr hread
  have := h (norm C r) r hreg (by rw [hsize]; omega) (by rw [hsize]; omega)
  rw [hsize, hcount] at this
  exact this

end SP312

#print axioms SP312.circuit_counter_fanin2
