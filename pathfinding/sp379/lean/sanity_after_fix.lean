import PEqualNP.Defs.Base
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.DeMorganFormula

/-!
# Frontier D of Chen-Hirahara-Oliveira-Pich-Rajgopal-Santhanam (ECCC TR19-168) as statements

MCSP[2^sqrt n] against one-sided-error randomized formulas (a GapAND of De Morgan formulas).
The three literature results are stated as propositions without proof; the small theorems at
the end pin the definitions. `N = 2 ^ n` is the input length (a truth table).
-/

namespace SP379

open PEqualNP.MetaComplexity

/-- MCSP with size bound `s` on truth tables of `n`-input functions, as a Boolean function of
the `2 ^ n` table bits: true when the function has a circuit with at most `s` gates. -/
noncomputable def mcspFun (n s : ℕ) : (Fin (2 ^ n) → Bool) → Bool :=
  fun T => @decide (HasCircuitSize n (tableFun n (List.ofFn T)) s) (Classical.propDecidable _)

/-- A list of formulas computes `f` in the GapAND sense: all accept where `f` is true, and at
most a tenth of them accept where `f` is false. -/
def GapAndComputes {N : ℕ} (F : List (DMFormula N)) (f : (Fin N → Bool) → Bool) : Prop :=
  ∀ x : Fin N → Bool,
    (f x = true → ∀ φ ∈ F, φ.eval x = true) ∧
    (f x = false → 10 * (F.filter fun φ => φ.eval x).length ≤ F.length)

/-- `f` is computed by a GapAND of at most `m` De Morgan formulas (at least one), each with at
most `s` leaves. -/
def HasGapAndSize (N : ℕ) (f : (Fin N → Bool) → Bool) (m s : ℕ) : Prop :=
  ∃ F : List (DMFormula N), 0 < F.length ∧ F.length ≤ m ∧ (∀ φ ∈ F, φ.leaves ≤ s) ∧
    GapAndComputes F f

/-- MCSP[2^sqrt n] is in GapAND_{O(N)}-Formula[size]: for some constant `c` and all large `n`,
a GapAND of at most `c * N` formulas with at most `size n` leaves each computes it. Membership
is asymptotic: De Morgan formulas here have no constant leaves, so small `n` (where the function
is constant) must not decide it. "Not in the class" is then hardness at infinitely many `n`. -/
def MCSPsqrtInGapAnd (size : ℕ → ℕ) : Prop :=
  ∃ c n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    HasGapAndSize (2 ^ n) (mcspFun n (2 ^ Nat.sqrt n)) (c * 2 ^ n) (size n)

/-- Non-uniform NC1: polynomial leaf size at every input length `n ≥ 1`. This is the same as
"for all large `n`": finitely many exceptional lengths are absorbed into the polynomial. -/
def NC1 : Set (Language Bool) :=
  {L | ∃ p : Polynomial ℕ, ∀ n : ℕ, 1 ≤ n →
    HasLeafSize n (fun x => @decide (List.ofFn x ∈ L) (Classical.propDecidable _)) (p.eval n)}

/-- NQP by verifiers: as `PEqualNP.Library.NP`, with witnesses of quasi-polynomial length
`2 ^ ((log2 n + 1) ^ c)`. -/
def NQP : Set (Language Bool) :=
  {L | ∃ (R : Set (List Bool × List Bool)) (c : ℕ),
    PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R ∧
      ∀ x : List Bool, x ∈ L ↔
        ∃ w : List Bool, w.length ≤ 2 ^ ((Nat.log2 x.length + 1) ^ c) ∧ (x, w) ∈ R}

/-- De Morgan formulas with oracle gates: an oracle gate applies the oracle to the values of
its `k` subformulas. An oracle gate with `k = 0` has no leaves and is the constant `O []`. -/
inductive OFormula (N : ℕ) : Type
  | lit : Fin N → Bool → OFormula N
  | and : OFormula N → OFormula N → OFormula N
  | or : OFormula N → OFormula N → OFormula N
  | orc : (k : ℕ) → (Fin k → OFormula N) → OFormula N

/-- The value of an oracle formula relative to the oracle `O`. -/
def OFormula.eval {N : ℕ} (O : List Bool → Bool) : OFormula N → (Fin N → Bool) → Bool
  | OFormula.lit i b, x => if b then x i else !x i
  | OFormula.and φ ψ, x => φ.eval O x && ψ.eval O x
  | OFormula.or φ ψ, x => φ.eval O x || ψ.eval O x
  | OFormula.orc _ args, x => O (List.ofFn fun i => (args i).eval O x)

/-- The number of leaves of an oracle formula. -/
def OFormula.leaves {N : ℕ} : OFormula N → ℕ
  | OFormula.lit _ _ => 1
  | OFormula.and φ ψ => φ.leaves + ψ.leaves
  | OFormula.or φ ψ => φ.leaves + ψ.leaves
  | OFormula.orc _ args => Finset.univ.sum fun i => (args i).leaves

/-- Every oracle gate has fan-in at most `l`. -/
def OFormula.FanInLe {N : ℕ} (l : ℕ) : OFormula N → Prop
  | OFormula.lit _ _ => True
  | OFormula.and φ ψ => φ.FanInLe l ∧ ψ.FanInLe l
  | OFormula.or φ ψ => φ.FanInLe l ∧ ψ.FanInLe l
  | OFormula.orc k args => k ≤ l ∧ ∀ i, (args i).FanInLe l

/-- **Statement (CHOPRS frontier D4; Chen-Jin-Williams 2019b, building on Hirahara-Santhanam and
Oliveira-Pich-Santhanam).** MCSP[2^sqrt n] is not in GapAND_{O(N)}-Formula[N^1.99]. The exponent
is rounded down: `2 ^ (199 * n / 100) ≤ N ^ 1.99`. Not proved here. -/
def frontierD_lower : Prop :=
  ¬ MCSPsqrtInGapAnd fun n => 2 ^ (199 * n / 100)

/-- **Statement.** The same for every exponent `2 - 1/k` (CHOPRS describe the gap as
"N^(2-eps) versus N^(2+eps)"). Not proved here. -/
def frontierD_lower_eps : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ MCSPsqrtInGapAnd fun n => 2 ^ ((2 * k - 1) * n / k)

/-- **Statement (CHOPRS frontier D1, the magnification threshold).** If MCSP[2^sqrt n] is not in
GapAND_{O(N)}-Formula[N^2.01] then NQP is not contained in NC1. The exponent is rounded up.
One-way. Not proved here. -/
def frontierD_threshold : Prop :=
  (¬ MCSPsqrtInGapAnd fun n => 2 ^ ((201 * n + 99) / 100)) → ¬ (NQP ⊆ NC1)

/-- **Statement (CHOPRS Theorem 47, item D1_O).** For some oracle and some constant `c`: for
every `k` and all large `n`, a GapAND of at most `c * N` oracle formulas, each with at most
`N ^ 2` leaves and oracle gates of fan-in `l` with `l ^ k ≤ N` (fan-in `N ^ o(1)`), computes
MCSP[2^sqrt n]. The family may depend on `k`; the paper's single family with fan-in `N ^ o(1)`
implies this weaker form, which is the right direction for an upper bound. Not proved here. -/
def frontierD_oracle_upper : Prop :=
  ∃ (O : List Bool → Bool) (c : ℕ), ∀ k : ℕ, 1 ≤ k → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (F : List (OFormula (2 ^ n))) (l : ℕ), 0 < F.length ∧ F.length ≤ c * 2 ^ n ∧ l ^ k ≤ 2 ^ n ∧
      (∀ φ ∈ F, φ.leaves ≤ (2 ^ n) ^ 2 ∧ φ.FanInLe l) ∧
      ∀ x : Fin (2 ^ n) → Bool,
        (mcspFun n (2 ^ Nat.sqrt n) x = true → ∀ φ ∈ F, φ.eval O x = true) ∧
        (mcspFun n (2 ^ Nat.sqrt n) x = false →
          10 * (F.filter fun φ => φ.eval O x).length ≤ F.length)

/-! ## Small theorems pinning the definitions -/

theorem HasGapAndSize.mono {N : ℕ} {f : (Fin N → Bool) → Bool} {m m' s s' : ℕ}
    (hm : m ≤ m') (hs : s ≤ s') (h : HasGapAndSize N f m s) : HasGapAndSize N f m' s' := by
  obtain ⟨F, h0, h1, h2, h3⟩ := h
  exact ⟨F, h0, h1.trans hm, fun φ hφ => (h2 φ hφ).trans hs, h3⟩

/-- A De Morgan formula is a GapAND of one formula. -/
theorem hasGapAndSize_of_hasLeafSize {N : ℕ} {f : (Fin N → Bool) → Bool} {s : ℕ}
    (h : HasLeafSize N f s) : HasGapAndSize N f 1 s := by
  obtain ⟨φ, hl, he⟩ := h
  refine ⟨[φ], by simp, by simp, by simpa using hl, ?_⟩
  intro x
  constructor
  · intro hx ψ hψ
    have : ψ = φ := by simpa using hψ
    rw [this, he, hx]
  · intro hx
    have : φ.eval x = false := by rw [he, hx]
    simp [List.filter, this]

theorem MCSPsqrtInGapAnd.mono {s₁ s₂ : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n)
    (hin : MCSPsqrtInGapAnd s₁) : MCSPsqrtInGapAnd s₂ := by
  obtain ⟨c, n₀, hc⟩ := hin
  exact ⟨c, n₀, fun n hn => (hc n hn).mono le_rfl (h n)⟩

/-- The hypothesis of the threshold statement implies the lower bound at exponent 1.99: the
class with the larger size bound contains the class with the smaller one. -/
theorem lower_of_threshold_hypothesis
    (h : ¬ MCSPsqrtInGapAnd fun n => 2 ^ ((201 * n + 99) / 100)) : frontierD_lower := by
  intro hin
  apply h
  refine hin.mono fun n => Nat.pow_le_pow_right (by norm_num) ?_
  omega

/-- A De Morgan formula as an oracle formula without oracle gates. -/
def OFormula.ofDM {N : ℕ} : DMFormula N → OFormula N
  | DMFormula.lit i b => OFormula.lit i b
  | DMFormula.and φ ψ => OFormula.and (OFormula.ofDM φ) (OFormula.ofDM ψ)
  | DMFormula.or φ ψ => OFormula.or (OFormula.ofDM φ) (OFormula.ofDM ψ)

theorem OFormula.ofDM_eval {N : ℕ} (O : List Bool → Bool) (φ : DMFormula N) (x : Fin N → Bool) :
    (OFormula.ofDM φ).eval O x = φ.eval x := by
  induction φ with
  | lit i b => rfl
  | and φ ψ ih₁ ih₂ => simp [OFormula.ofDM, OFormula.eval, DMFormula.eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [OFormula.ofDM, OFormula.eval, DMFormula.eval, ih₁, ih₂]

theorem OFormula.ofDM_leaves {N : ℕ} (φ : DMFormula N) : (OFormula.ofDM φ).leaves = φ.leaves := by
  induction φ with
  | lit i b => rfl
  | and φ ψ ih₁ ih₂ => simp [OFormula.ofDM, OFormula.leaves, DMFormula.leaves, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [OFormula.ofDM, OFormula.leaves, DMFormula.leaves, ih₁, ih₂]

theorem OFormula.ofDM_fanInLe {N : ℕ} (l : ℕ) (φ : DMFormula N) : (OFormula.ofDM φ).FanInLe l := by
  induction φ with
  | lit i b => trivial
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩


-- reviewer's trivialisation lemmas, unchanged, against the fixed definitions
end SP379


namespace SP379
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

theorem leaves_pos {N : ℕ} (φ : DMFormula N) : 1 ≤ φ.leaves := by
  induction φ with
  | lit => simp [DMFormula.leaves]
  | and φ ψ ih _ => simp [DMFormula.leaves]; omega
  | or φ ψ ih _ => simp [DMFormula.leaves]; omega

/-- At n = 0, MCSP[1] is constant true on its 1-bit table. -/
theorem mcspFun_zero (T : Fin (2 ^ 0) → Bool) : mcspFun 0 (2 ^ Nat.sqrt 0) T = true := by
  unfold mcspFun
  refine @decide_eq_true _ (Classical.propDecidable _) ?_
  have hT : ∀ x : Fin 0 → Bool, tableFun 0 (List.ofFn T) x = T ⟨0, by simp⟩ := by
    intro x
    simp [tableFun, tableIndex]
  cases h : T ⟨0, by simp⟩
  · refine ⟨⟨[], 0⟩, by simp [FanInTwo], by simp [Circuit.size], ?_⟩
    intro x; rw [hT, h]; rfl
  · refine ⟨⟨[⟨GateOp.and, []⟩], 0⟩, ?_, by simp [Circuit.size], ?_⟩
    · intro g hg; simp at hg; subst hg; simp
    · intro x; rw [hT, h]; rfl

theorem not_in_of_size_zero_le_one (size : ℕ → ℕ) (h0 : size 0 ≤ 1) :
    ¬ MCSPsqrtInGapAnd size := by
  rintro ⟨c, hc⟩
  obtain ⟨F, hpos, -, hleaf, hcomp⟩ := hc 0
  obtain ⟨φ, hφ⟩ := List.exists_mem_of_length_pos hpos
  have hl := (hleaf φ hφ).trans h0
  cases φ with
  | lit i b =>
    have h1 := (hcomp (fun _ => true)).1 (mcspFun_zero _) _ hφ
    have h2 := (hcomp (fun _ => false)).1 (mcspFun_zero _) _ hφ
    cases b <;> simp [DMFormula.eval] at h1 h2
  | and φ ψ =>
    have := leaves_pos φ; have := leaves_pos ψ
    simp [DMFormula.leaves] at hl; omega
  | or φ ψ =>
    have := leaves_pos φ; have := leaves_pos ψ
    simp [DMFormula.leaves] at hl; omega

/-- frontierD_lower is provable outright from the n = 0 artifact. -/
theorem frontierD_lower_trivial : frontierD_lower :=
  not_in_of_size_zero_le_one _ (by simp)

theorem frontierD_lower_eps_trivial : frontierD_lower_eps :=
  fun _ _ => not_in_of_size_zero_le_one _ (by simp)

/-- frontierD_threshold is equivalent to NQP ⊄ NC1 itself. -/
theorem frontierD_threshold_iff : frontierD_threshold ↔ ¬ (NQP ⊆ NC1) :=
  ⟨fun h => h (not_in_of_size_zero_le_one _ (by simp)), fun h _ => h⟩

end SP379

#print axioms SP379.frontierD_lower_trivial
#print axioms SP379.frontierD_lower_eps_trivial
#print axioms SP379.frontierD_threshold_iff

