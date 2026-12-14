import SP312.StageA
import SP312.PlainMain

/-!
# The conditional classifier: from the counting theorem to a machine on circuit words

This module imports the outside statement file through `SP312.StageA`.
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP271 SP271.Machines Turing

/-- **From the counting theorem (hypothesis, verbatim statement of the outside file) to circuits.** One machine
`M'`, one constant `K` and one polynomial `P`: for every regular circuit `C` on `r` inputs with at least one
gate and at least four wires, `M'`, started on the circuit word `encC C r`, outputs the number of accepting
inputs of `C` (in `r + C.size + 1` bits, lowest first) within
`P(|encC C r|) + timeMin K 3 (4 * C.size + 1) (r + C.size)` steps. -/
theorem circuit_counter (hMain : MainResults.MainTheorem) :
    ∃ (M' : TM2ComputableAux Bool Bool) (K : ℕ) (P : Polynomial ℕ), ∀ (C : Circuit) (r : ℕ), Reg C r →
      1 ≤ C.size → 4 ≤ r + C.size →
      Nonempty (TM2OutputsInTime M'.tm ((encC C r).map M'.inputAlphabet.invFun)
        (some ((MainResults.binary (r + C.size)
          (Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true})).map M'.outputAlphabet.invFun))
        (P.eval (encC C r).length + MainResults.timeMin K 3 (4 * C.size + 1) (r + C.size))) := by
  obtain ⟨M, K, -, hM⟩ := stageA hMain
  obtain ⟨M', P, hM'⟩ := counts_circuit M
    (fun C r => MainResults.timeMin K 3 (4 * C.size + 1) (r + C.size))
    (fun C r h hg hn => (hM C r h hg hn).2)
  exact ⟨M', K, P, hM'⟩

/-- The hypothesis in own definitions is the outside statement. -/
theorem hyp_iff : CountingHyp ↔ MainResults.MainTheorem := Iff.rfl

end SP312

#print axioms SP312.circuit_counter
#print axioms SP312.hyp_iff
