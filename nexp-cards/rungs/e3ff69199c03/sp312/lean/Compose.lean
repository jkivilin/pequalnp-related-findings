import SP312.Plain

/-!
# Stage C: running a machine after the writer

`comp_partial`: a polynomial-time function `f` followed by any machine `M`. Whenever `M`, started on `f a`,
outputs `o` within `t` steps, the composite machine, started on `a`, outputs `o` within `P(|a|) + t` steps,
for one polynomial `P`. `M` need not compute a total function.
-/

namespace SP271.Machines

open Turing

theorem comp_partial {f : List Bool → List Bool}
    (c1 : TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f)
    (M : TM2ComputableAux Bool Bool) :
    ∃ (M' : TM2ComputableAux Bool Bool) (P : Polynomial ℕ), ∀ (a o : List Bool) (t : ℕ),
      Nonempty (TM2OutputsInTime M.tm ((f a).map M.inputAlphabet.invFun)
        (some (o.map M.outputAlphabet.invFun)) t) →
      Nonempty (TM2OutputsInTime M'.tm (a.map M'.inputAlphabet.invFun)
        (some (o.map M'.outputAlphabet.invFun)) (P.eval a.length + t)) := by
  classical
  let φ : c1.tm.Γ c1.tm.k₁ → M.tm.Γ M.tm.k₀ := fun x => M.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (M.tm.Γ M.tm.k₀) :=
    if h : Nonempty (M.tm.Γ M.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (M.tm.Γ M.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (M.tm.Γ M.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  let P : Polynomial ℕ :=
    c1.time + (Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time) + Polynomial.C 2)
  refine ⟨{ tm := comp c1.tm M.tm φ d
            inputAlphabet := c1.inputAlphabet
            outputAlphabet := M.outputAlphabet }, P, ?_⟩
  rintro a o t ⟨r2⟩
  have r1 := c1.outputsFun a
  have hφ : (List.map c1.outputAlphabet.invFun (f a)).map φ = List.map M.inputAlphabet.invFun (f a) := by
    rw [List.map_map]
    refine List.map_congr_left fun y _ => ?_
    show M.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
    exact congrArg _ (c1.outputAlphabet.right_inv y)
  have h2 : (flip bind (TM2.step M.tm.m))^[r2.steps]
      (some (initList M.tm ((List.map c1.outputAlphabet.invFun (f a)).map φ))) =
      some (haltList M.tm (List.map M.outputAlphabet.invFun o)) := by
    rw [hφ]; exact r2.evals_in_steps
  obtain ⟨n, hn, hlen, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
  have b1 := r1.steps_le_m
  have b2 := r2.steps_le_m
  simp only [List.length_map] at hlen b1
  have hmul : maxPush c1.tm * r1.steps ≤ maxPush c1.tm * Polynomial.eval a.length c1.time :=
    Nat.mul_le_mul_left _ b1
  refine ⟨⟨⟨n, hrun⟩, ?_⟩⟩
  refine hn.trans ?_
  simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    List.length_map]
  omega

end SP271.Machines

namespace SP312

open PEqualNP.CircuitLowerBounds SP271 SP271.Machines Turing

/-- **Stage C, plain form.** Let `M` be any machine that, for every regular circuit with at least one gate
and at least four wires, started on the input word of its formula, outputs the number of satisfying
assignments (in `n + 1` bits) within `t C r` steps. Then one machine `M'` and one polynomial `P` exist such
that `M'`, started on the circuit word `encC C r`, outputs the number of accepting inputs of `C` within
`P(|encC C r|) + t C r` steps. -/
theorem counts_circuit (M : TM2ComputableAux Bool Bool) (t : Circuit → ℕ → ℕ)
    (hM : ∀ (C : Circuit) (r : ℕ) (h : Reg C r), 1 ≤ C.size → 4 ≤ r + C.size →
      Nonempty (TM2OutputsInTime M.tm ((encInputF 3 (phiP C r h)).map M.inputAlphabet.invFun)
        (some ((binaryF (r + C.size) (Finset.univ.filter fun a : Fin (r + C.size) → Bool =>
          ∀ cl ∈ phiP C r h, ∃ l ∈ cl, a l.1 = l.2).card).map M.outputAlphabet.invFun)) (t C r))) :
    ∃ (M' : TM2ComputableAux Bool Bool) (P : Polynomial ℕ), ∀ (C : Circuit) (r : ℕ), Reg C r →
      1 ≤ C.size → 4 ≤ r + C.size →
      Nonempty (TM2OutputsInTime M'.tm ((encC C r).map M'.inputAlphabet.invFun)
        (some ((binaryF (r + C.size)
          (Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true})).map M'.outputAlphabet.invFun))
        (P.eval (encC C r).length + t C r)) := by
  obtain ⟨c1⟩ := PT_Tf
  obtain ⟨M', P, hM'⟩ := comp_partial c1 M
  refine ⟨M', P, fun C r h hg hn => ?_⟩
  have h1 := hM C r h hg hn
  rw [(phiP_facts C r h).2.2.2, ← encInputF_phiP C r h (by omega)] at h1
  exact hM' _ _ _ h1

end SP312

#print axioms SP271.Machines.comp_partial
#print axioms SP312.counts_circuit
