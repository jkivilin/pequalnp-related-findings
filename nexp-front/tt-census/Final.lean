import SP307.Equiv
import SP307.Gen4

/-!
# Final statements with all definitions written out (hub Defs and Mathlib only)
-/

theorem SP307.mem_iff (L : Language Bool) :
    L ∈ SP307.EXPttNP ↔ (∃ B : Language Bool, B ∈ PEqualNP.Library.NEXP ∧ ∃ (p : Polynomial ℕ) (E : Set (List Bool × List Bool)), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair E ∧ ∀ x T : List Bool, T.length = 2 ^ (p.eval x.length) → (∀ y : Fin (p.eval x.length) → Bool, (PEqualNP.MetaComplexity.tableFun (p.eval x.length) T y = true ↔ List.ofFn y ∈ B)) → (x ∈ L ↔ (x, T) ∈ E)) := by
  constructor
  · rintro ⟨B, hB, p, E, hE, h⟩
    exact ⟨B, hB, p, E, hE, fun x T h1 h2 => h x T ⟨h1, h2⟩⟩
  · rintro ⟨B, hB, p, E, hE, h⟩
    exact ⟨B, hB, p, E, hE, fun x T hT => h x T hT.1 hT.2⟩

/-- **If NEXP has polynomial-size circuits, so does every language decided by a polynomial-time evaluator from
the full truth table, at a polynomially longer length, of an NEXP language** (EXP^NP with parallel queries in
truth-table form). -/
theorem SP307.nexp_ppoly_imp : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ L : Language Bool, (∃ B : Language Bool, B ∈ PEqualNP.Library.NEXP ∧ ∃ (p : Polynomial ℕ) (E : Set (List Bool × List Bool)), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair E ∧ ∀ x T : List Bool, T.length = 2 ^ (p.eval x.length) → (∀ y : Fin (p.eval x.length) → Bool, (PEqualNP.MetaComplexity.tableFun (p.eval x.length) T y = true ↔ List.ofFn y ∈ B)) → (x ∈ L ↔ (x, T) ∈ E)) → L ∈ PEqualNP.CircuitLowerBounds.PPoly := by
  intro h L hL
  exact SP307.main h ((SP307.mem_iff L).mpr hL)

/-- **The two lower bounds are equivalent.** -/
theorem SP307.nexp_iff_tt : (∃ L : Language Bool, L ∈ PEqualNP.Library.NEXP ∧ L ∉ PEqualNP.CircuitLowerBounds.PPoly) ↔ ∃ L : Language Bool, (∃ B : Language Bool, B ∈ PEqualNP.Library.NEXP ∧ ∃ (p : Polynomial ℕ) (E : Set (List Bool × List Bool)), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair E ∧ ∀ x T : List Bool, T.length = 2 ^ (p.eval x.length) → (∀ y : Fin (p.eval x.length) → Bool, (PEqualNP.MetaComplexity.tableFun (p.eval x.length) T y = true ↔ List.ofFn y ∈ B)) → (x ∈ L ↔ (x, T) ∈ E)) ∧ L ∉ PEqualNP.CircuitLowerBounds.PPoly := by
  rw [SP307.lower_bound_iff]
  constructor
  · rintro ⟨L, hL, hn⟩
    exact ⟨L, (SP307.mem_iff L).mp hL, hn⟩
  · rintro ⟨L, hL, hn⟩
    exact ⟨L, (SP307.mem_iff L).mpr hL, hn⟩

/-- **If NEXP has polynomial-size circuits, so does every language decided by an exponential-time evaluator from
the answers to the parallel queries of an exponential-time query generator to an NP oracle.** -/
theorem SP307.nexp_ppoly_gen : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ L : Language Bool, (∃ A : Language Bool, A ∈ PEqualNP.Library.NP ∧ ∃ (k : ℕ) (q : List Bool × List Bool → List Bool) (D : Set (List Bool × List Bool)), PEqualNP.Library.ComputableInTime PEqualNP.Library.encodePair (fun x : List Bool => x) q (fun m => 2 ^ (m ^ k) + k) ∧ PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair D ∧ ∀ x T : List Bool, T.length = 2 ^ (x.length ^ k) → (∀ j : Fin (x.length ^ k) → Bool, (PEqualNP.MetaComplexity.tableFun (x.length ^ k) T j = true ↔ q (x, List.ofFn j) ∈ A)) → (x ∈ L ↔ (x, T) ∈ D)) → L ∈ PEqualNP.CircuitLowerBounds.PPoly :=
  fun h _ hL => SP307.main_gen h hL

#print axioms SP307.nexp_ppoly_imp
#print axioms SP307.nexp_iff_tt
#print axioms SP307.nexp_ppoly_gen
