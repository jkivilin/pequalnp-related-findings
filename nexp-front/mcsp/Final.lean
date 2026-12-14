import SP294F.Bridge
import SP294H.MetaComplexity.L034

/-- **If MCSP is in P, some NEXP language is outside P/poly**, given the statement of EW-TOP (250adfa58a66,
verbatim). The hub lemma `L-meta-034` is used as proved in the merged module `PEqualNP.MetaComplexity.L034`. -/
theorem SP294.mcsp_nexp
    (hEW : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ (R : Set (List Bool × List Bool)) (k : ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R → ∃ p : Polynomial ℕ, ∀ x : List Bool, (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ (x, w) ∈ R) → ∃ (m l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), m ≤ p.eval x.length ∧ l ≤ 2 ^ m ∧ C.size ≤ p.eval x.length ∧ (∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ g.inputs.length ≤ 2) ∧ (x, List.ofFn (fun i : Fin l => C.eval ((List.range m).map (fun b => Nat.testBit i.val b)))) ∈ R) :
    PEqualNP.MetaComplexity.MCSP ∈ PEqualNP.Library.P →
      ∃ L : Language Bool, L ∈ PEqualNP.Library.NEXP ∧ L ∉ PEqualNP.CircuitLowerBounds.PPoly :=
  SP294.mcsp_front hEW PEqualNP.MetaComplexity.L034

#print axioms SP294.mcsp_nexp
