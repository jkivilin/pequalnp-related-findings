import SP312.Compose

/-!
# The conditional classifier with the hypothesis stated in this project's own definitions

`CountingHyp` restates, with the definitions of `SP312.Plain`, the counting theorem as the paper prints it
(Appendix E of "A 2^o(n) time algorithm for 3-SAT"): one machine and one constant `K` such that for every
`k ≥ 1`, `n ≥ 4` and every formula on `n` variables with clauses of at most `k` literals, none repeated, at
least two clauses and every variable occurring, the machine, started on `encInputF k φ`, outputs the number
of satisfying assignments in `n + 1` bits within `timeMinF K k m n` steps. No outside file is imported; that
this statement coincides with the outside Lean statement is checked separately (module `SP312.Final`).
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP271 SP271.Machines Turing

/-- Logarithm to base 2. -/
noncomputable def lgF (x : ℝ) : ℝ := Real.logb 2 x

/-- `k m / sqrt (log m)`. -/
noncomputable def expMF (k m : ℕ) : ℝ := (k : ℝ) * m / Real.sqrt (lgF m)

/-- `k^2 n log log n / sqrt (log n)`. -/
noncomputable def expNF (k n : ℕ) : ℝ := (k : ℝ) ^ 2 * n * lgF (lgF n) / Real.sqrt (lgF n)

/-- `2^(K min{k m / sqrt (log m), k^2 n log log n / sqrt (log n)})`, rounded down. -/
noncomputable def timeMinF (K k m n : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ ((K : ℝ) * min (expMF k m) (expNF k n))⌋₊

/-- The counting theorem, as a hypothesis in own definitions. -/
def CountingHyp : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (K : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ (k n : ℕ) (φ : List (List (Fin n × Bool))), 1 ≤ k →
      ((∀ C ∈ φ, C.length ≤ k) ∧ φ.Nodup) → 2 ≤ φ.length → 4 ≤ n →
      (∀ i : Fin n, ∃ C ∈ φ, ∃ l ∈ C, l.1 = i) →
      Nonempty (TM2OutputsInTime M.tm ((encInputF k φ).map M.inputAlphabet.invFun)
        (some ((binaryF n (Finset.univ.filter fun a : Fin n → Bool =>
          ∀ C ∈ φ, ∃ l ∈ C, a l.1 = l.2).card).map M.outputAlphabet.invFun))
        (timeMinF K k φ.length n))

/-- **The conditional circuit counter.** Under the counting hypothesis there are one machine `M'`, one
constant `K` and one polynomial `P` such that for every regular circuit `C` on `r` inputs with at least one
gate and at least four wires, `M'`, started on the circuit word `encC C r`, outputs the number of accepting
inputs of `C` in `r + C.size + 1` bits within `P(|encC C r|) + timeMinF K 3 (4 * C.size + 1) (r + C.size)`
steps. -/
theorem circuit_counterF (hMain : CountingHyp) :
    ∃ (M' : TM2ComputableAux Bool Bool) (K : ℕ) (P : Polynomial ℕ), ∀ (C : Circuit) (r : ℕ), Reg C r →
      1 ≤ C.size → 4 ≤ r + C.size →
      Nonempty (TM2OutputsInTime M'.tm ((encC C r).map M'.inputAlphabet.invFun)
        (some ((binaryF (r + C.size)
          (Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true})).map M'.outputAlphabet.invFun))
        (P.eval (encC C r).length + timeMinF K 3 (4 * C.size + 1) (r + C.size))) := by
  obtain ⟨M, K, -, hM⟩ := hMain
  obtain ⟨M', P, hM'⟩ := counts_circuit M (fun C r => timeMinF K 3 (4 * C.size + 1) (r + C.size))
    (fun C r h hg hn => by
      obtain ⟨f1, f2, f3, -⟩ := phiP_facts C r h
      have := hM 3 (r + C.size) (phiP C r h) (by norm_num) f2 (by rw [f1]; omega) hn f3
      rw [f1] at this
      exact this)
  exact ⟨M', K, P, hM'⟩

end SP312

#print axioms SP312.circuit_counterF
