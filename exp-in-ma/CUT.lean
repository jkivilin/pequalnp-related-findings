import Mathlib
import PEqualNP.Defs.Classes
import PEqualNP.Defs.TimeAlt
import PEqualNP.Defs.CircuitLowerBounds

/-!
# A cut of EXP ⊆ MA when NEXP ⊆ P/poly (hub 19f700f5b349) into four statements

`cut1` to `cut4` are stated with `sorry`. `target` is the hub's statement, proved from the four
without `sorry` in the glue. The three definitions only abbreviate; unfolded, each statement
is closed and uses house names only (`EXP`, `NEXP`, `PPoly`, `Alt`, `DecidableInPolyTime`,
`ComputableInPolyTime`, `encodePair`).
-/

namespace SP83

open PEqualNP.Library PEqualNP.CircuitLowerBounds

/-- Second level in the verifier form of `Defs/TimeAlt`. -/
def Sigma2Form (L : Language Bool) : Prop :=
  ∃ (R : Set (List Bool × List Bool)) (p : Polynomial ℕ), DecidableInPolyTime encodePair R ∧
    ∀ x : List Bool, x ∈ L ↔ Alt 2 (p.eval x.length) (fun w => (x, w) ∈ R)

/-- Merlin-Arthur, in the form of the hub's statement 19f700f5b349. -/
def InMA (L : Language Bool) : Prop :=
  ∃ (V : Set (List Bool × List Bool)) (q : Polynomial ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair V ∧ ∀ x : List Bool, (x ∈ L → ∃ w : Fin (q.eval x.length) → Bool, ∃ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) ∧ 2 * 2 ^ q.eval x.length ≤ 3 * S.card) ∧ (x ∉ L → ∀ w : Fin (q.eval x.length) → Bool, ∀ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) → 3 * S.card ≤ 2 ^ q.eval x.length)

open Classical in
/-- The prover's answers to the `m` queries the verifier asks on input `x` with random string
`r`: query number `i` is `Qf (x, 1^i 0 r)`, answered by membership in `O`. -/
noncomputable def answers (O : Language Bool) (Qf : List Bool × List Bool → List Bool)
    (x r : List Bool) (m : ℕ) : List Bool :=
  (List.range m).map (fun i => decide (Qf (x, List.replicate i true ++ false :: r) ∈ O))

/-- A public-coin proof system with the prover given as a language: polynomial-time queries
`Qf` and decision `V0`, an honest prover `O` in EXP, completeness 2/3 with `O`, soundness 1/3
against every prover `A`. The queries do not depend on earlier answers; a query carries what
the prover may see (the input and a prefix of the random string). -/
def HasProtocol (L : Language Bool) : Prop :=
  ∃ (Qf : List Bool × List Bool → List Bool) (V0 : Set (List Bool × List Bool))
    (q : Polynomial ℕ) (O : Language Bool),
    ComputableInPolyTime encodePair (fun x : List Bool => x) Qf ∧
    DecidableInPolyTime encodePair V0 ∧ O ∈ EXP ∧
    ∀ x : List Bool,
      (x ∈ L → ∃ S : Finset (Fin (q.eval x.length) → Bool),
        (∀ r ∈ S, (x, List.ofFn r ++ answers O Qf x (List.ofFn r) (q.eval x.length)) ∈ V0) ∧
          2 * 2 ^ q.eval x.length ≤ 3 * S.card) ∧
      (x ∉ L → ∀ (A : Language Bool) (S : Finset (Fin (q.eval x.length) → Bool)),
        (∀ r ∈ S, (x, List.ofFn r ++ answers A Qf x (List.ofFn r) (q.eval x.length)) ∈ V0) →
          3 * S.card ≤ 2 ^ q.eval x.length)

/-- Cut 1: deterministic exponential time is inside nondeterministic exponential time. -/
theorem cut1 : EXP ⊆ NEXP := by
  sorry

/-- Cut 2 (Meyer): with polynomial-size circuits, exponential time is in the second level. -/
theorem cut2 : EXP ⊆ PPoly → ∀ L : Language Bool, L ∈ EXP → Sigma2Form L := by
  sorry

/-- Cut 3 (Shamir; Lund, Fortnow, Karloff, Nisan): a second-level language has a public-coin
proof system whose honest prover is in EXP. -/
theorem cut3 : ∀ L : Language Bool, Sigma2Form L → HasProtocol L := by
  sorry

/-- Cut 4 (the Merlin guess): with polynomial-size circuits for EXP, Merlin sends circuits for
the honest prover and Arthur runs the proof system against them. -/
theorem cut4 : EXP ⊆ PPoly → ∀ L : Language Bool, HasProtocol L → InMA L := by
  sorry

/-- The hub's statement 19f700f5b349, from the four cuts. -/
theorem target : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ (R : Set (List Bool × List Bool)) (k : ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R → ∀ L : Language Bool, L ∈ PEqualNP.Library.EXP → (∃ (V : Set (List Bool × List Bool)) (q : Polynomial ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair V ∧ ∀ x : List Bool, (x ∈ L → ∃ w : Fin (q.eval x.length) → Bool, ∃ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) ∧ 2 * 2 ^ q.eval x.length ≤ 3 * S.card) ∧ (x ∉ L → ∀ w : Fin (q.eval x.length) → Bool, ∀ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) → 3 * S.card ≤ 2 ^ q.eval x.length)) := by
  intro h _ _ _ L hL
  have hE : EXP ⊆ PPoly := cut1.trans h
  exact cut4 hE L (cut3 L (cut2 hE L hL))

end SP83
