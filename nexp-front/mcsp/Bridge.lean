import SP294F.Front

/-!
# Side project 294: if MCSP is in P, some NEXP language is outside P/poly (given EW-TOP)

The bridge from the hub lemma `L-meta-034` (MCSP in P gives a large polynomial-time property useful against every
polynomial size) to the advice form of the NEXP front (`SP272.front_iff_ewtop`).
-/

namespace SP294

open PEqualNP.Library PEqualNP.MetaComplexity SP271 SP272

/-- **A large polynomial-time property useful against every polynomial size gives the hard-table verifier.**
The verifier accepts `(x, T)` when `T` has the property and length `2 ^ (|x| ^ 2 + 2)`. -/
theorem verifier_of_property (Q : Language Bool) (hL : Large Q) (hP : Q ∈ PEqualNP.Library.P)
    (hU : ∀ k : ℕ, UsefulAgainst Q (fun n : ℕ => n ^ k + k)) :
    ∃ R' : Set (List Bool × List Bool),
      PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R' ∧
      ∀ j N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ x : List Bool, x.length ≤ m ∧
        (∃ T : List Bool, (x, T) ∈ R') ∧
        ∀ T : List Bool, (x, T) ∈ R' → T.length = 2 ^ m ∧
          ¬ PEqualNP.MetaComplexity.HasCircuitSize m (PEqualNP.MetaComplexity.tableFun m T) (m ^ j) := by
  obtain ⟨fQ, hfQ, hcpt⟩ := hP
  have hPT : PT (fun z => [fQ (sndS z)]) := PT.comp (g := fun a => [fQ a]) (cpt_of_bool hcpt) PT.snd
  have hdec := pair_dec_of_PT (b := fun z => fQ (sndS z) && lenS 0 z) (PT.and hPT (PT.lenS 0))
  refine ⟨_, hdec, ?_⟩
  have hmem : ∀ (x T : List Bool),
      (x, T) ∈ {p : List Bool × List Bool | (fQ (sndS (pr p.1 p.2)) && lenS 0 (pr p.1 p.2)) = true} ↔
        T ∈ Q ∧ T.length = 2 ^ (x.length ^ (0 + 2) + (0 + 2)) := by
    intro x T
    show (fQ (sndS (pr x T)) && lenS 0 (pr x T)) = true ↔ _
    rw [Bool.and_eq_true, lenS_iff, sndS_pr, ← hfQ]
    exact ⟨fun h => h, fun h => h⟩
  intro j N
  obtain ⟨n₀, hn₀⟩ := hU j
  obtain ⟨c, hc⟩ := hL
  have hx : (List.replicate (N + n₀) false).length = N + n₀ := List.length_replicate
  have hm : (N + n₀) ^ (0 + 2) + (0 + 2) = (N + n₀) ^ 2 + 2 := rfl
  refine ⟨(N + n₀) ^ 2 + 2, by nlinarith, List.replicate (N + n₀) false, by rw [hx]; nlinarith, ?_, ?_⟩
  · have h := hc ((N + n₀) ^ 2 + 2)
    have hne : {T : List Bool | T.length = 2 ^ ((N + n₀) ^ 2 + 2) ∧ T ∈ Q}.ncard ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h
      exact absurd h (Nat.not_le.mpr (by positivity))
    obtain ⟨T, hT⟩ := Set.nonempty_of_ncard_ne_zero hne
    exact ⟨T, (hmem _ T).mpr ⟨hT.2, by rw [hx, hm]; exact hT.1⟩⟩
  · intro T hT
    obtain ⟨hTQ, hlen⟩ := (hmem _ T).mp hT
    rw [hx, hm] at hlen
    exact ⟨hlen, fun hcs => hn₀ ((N + n₀) ^ 2 + 2) (by nlinarith) T hlen hTQ
      (hcs_mono hcs (Nat.le_add_right _ _))⟩

/-- **If MCSP is in P, some NEXP language is outside P/poly.** Hypotheses: the statement of EW-TOP
(250adfa58a66), verbatim, and the statement of the hub lemma `L-meta-034`, verbatim. -/
theorem mcsp_front
    (hEW : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ (R : Set (List Bool × List Bool)) (k : ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R → ∃ p : Polynomial ℕ, ∀ x : List Bool, (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ (x, w) ∈ R) → ∃ (m l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), m ≤ p.eval x.length ∧ l ≤ 2 ^ m ∧ C.size ≤ p.eval x.length ∧ (∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ g.inputs.length ≤ 2) ∧ (x, List.ofFn (fun i : Fin l => C.eval ((List.range m).map (fun b => Nat.testBit i.val b)))) ∈ R)
    (h034 : PEqualNP.MetaComplexity.MCSP ∈ PEqualNP.Library.P → ∃ Q : Language Bool, PEqualNP.MetaComplexity.Large Q ∧ Q ∈ PEqualNP.Library.P ∧ ∀ k : ℕ, PEqualNP.MetaComplexity.UsefulAgainst Q (fun n : ℕ => n ^ k + k)) :
    PEqualNP.MetaComplexity.MCSP ∈ PEqualNP.Library.P →
      ∃ L : Language Bool, L ∈ PEqualNP.Library.NEXP ∧ L ∉ PEqualNP.CircuitLowerBounds.PPoly := by
  intro h
  obtain ⟨Q, hL, hP, hU⟩ := h034 h
  exact (SP272.front_iff_ewtop hEW).mpr (verifier_of_property Q hL hP hU)

end SP294

#print axioms SP294.verifier_of_property
#print axioms SP294.mcsp_front
