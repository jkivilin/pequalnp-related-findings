import Mathlib
import PEqualNP.Defs.Classes
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexity

/-
  nexp-cards/rungs/80983c565651/sp341/lean/EWBridge.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_5fe7a5ab.
-/

/-!
Side project 341, card 80983c565651 (easy witnesses on the record).

The record's easy-witness statement is the prove card og-250adfa58a66 (EW-TOP), concluded as a
certified split of og-4b4ad19b09b9, og-19f700f5b349 and og-654ef60bb0e3.  This file does NOT
reprove it.  `EWTop` below is its statement, copied.  Two bridges:

* `ew_bounded`: EW-TOP's witness is a table prefix of some length `l ≤ 2 ^ m`, with no bound from
  the verifier.  If capping the witness length keeps a relation polynomial-time decidable
  (`CapClosed`), the same statement holds with `l ≤ 2 ^ (|x| ^ k) + k`.
* `table_form`: the witness of EW-TOP is the length-`l` prefix of a table `T` of length `2 ^ m`
  with `HasCircuitSize m (tableFun m T) (size of the circuit)`, in the conventions of
  `Defs/MetaComplexity` (`tableIndex`, `tableFun`).
-/

namespace SP341

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The table of `C` on `m` address bits, entries `0 .. l-1`, as written in og-250adfa58a66. -/
def tab (C : Circuit) (m l : ℕ) : List Bool :=
  List.ofFn (fun i : Fin l => C.eval ((List.range m).map (fun b => Nat.testBit i.val b)))

/-- The statement of og-250adfa58a66 (EW-TOP). -/
def EWTop : Prop :=
  NEXP ⊆ PPoly → ∀ (R : Set (List Bool × List Bool)) (k : ℕ), DecidableInPolyTime encodePair R →
    ∃ p : Polynomial ℕ, ∀ x : List Bool,
      (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ (x, w) ∈ R) →
      ∃ (m l : ℕ) (C : Circuit), m ≤ p.eval x.length ∧ l ≤ 2 ^ m ∧ C.size ≤ p.eval x.length ∧
        (∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
          g.inputs.length ≤ 2) ∧
        (x, List.ofFn (fun i : Fin l => C.eval ((List.range m).map (fun b => Nat.testBit i.val b))))
          ∈ R

/-- Capping the witness at the NEXP bound keeps a relation polynomial-time decidable. -/
def CapClosed : Prop :=
  ∀ (R : Set (List Bool × List Bool)) (k : ℕ), DecidableInPolyTime encodePair R →
    DecidableInPolyTime encodePair
      {q : List Bool × List Bool | q ∈ R ∧ q.2.length ≤ 2 ^ (q.1.length ^ k) + k}

/-- EW-TOP with the witness inside the verifier's own length bound. -/
def EWTopBounded : Prop :=
  NEXP ⊆ PPoly → ∀ (R : Set (List Bool × List Bool)) (k : ℕ), DecidableInPolyTime encodePair R →
    ∃ p : Polynomial ℕ, ∀ x : List Bool,
      (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ (x, w) ∈ R) →
      ∃ (m l : ℕ) (C : Circuit), m ≤ p.eval x.length ∧ l ≤ 2 ^ m ∧
        l ≤ 2 ^ (x.length ^ k) + k ∧ C.size ≤ p.eval x.length ∧
        (∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
          g.inputs.length ≤ 2) ∧
        (x, List.ofFn (fun i : Fin l => C.eval ((List.range m).map (fun b => Nat.testBit i.val b))))
          ∈ R

theorem ew_bounded (hcap : CapClosed) (hew : EWTop) : EWTopBounded := by
  intro hN R k hR
  obtain ⟨p, hp⟩ := hew hN _ k (hcap R k hR)
  refine ⟨p, fun x ⟨w, hw, hxw⟩ => ?_⟩
  obtain ⟨m, l, C, hm, hl, hs, hg, hmem⟩ := hp x ⟨w, hw, ⟨hxw, hw⟩⟩
  refine ⟨m, l, C, hm, hl, ?_, hs, hg, hmem.1⟩
  have := hmem.2
  simpa using this

/-- Binary digits: the sum of `2 ^ b` over the set bits `b < m` of `i` is `i % 2 ^ m`. -/
theorem sum_testBit (m i : ℕ) :
    (∑ b : Fin m, if i.testBit b = true then 2 ^ (b : ℕ) else 0) = i % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Nat.mod_pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ m) with h | h <;> simp [h]

theorem tableIndex_testBit (m i : ℕ) (h : i < 2 ^ m) :
    tableIndex (fun b : Fin m => i.testBit b) = i := by
  unfold tableIndex
  rw [sum_testBit, Nat.mod_eq_of_lt h]

theorem range_map_testBit (m i : ℕ) :
    (List.range m).map (fun b => Nat.testBit i b) = List.ofFn (fun b : Fin m => i.testBit b) := by
  apply List.ext_getElem <;> simp

/-- Every assignment is the digit pattern of some `i < 2 ^ m`. -/
theorem exists_bits (m : ℕ) (x : Fin m → Bool) :
    ∃ i : Fin (2 ^ m), (fun b : Fin m => i.val.testBit b) = x := by
  let bits : Fin (2 ^ m) → (Fin m → Bool) := fun i b => i.val.testBit b
  have hinj : Function.Injective bits := by
    intro i j hij
    have hi := tableIndex_testBit m i.val i.isLt
    have hj := tableIndex_testBit m j.val j.isLt
    have : tableIndex (bits i) = tableIndex (bits j) := by rw [hij]
    exact Fin.ext (by simpa [bits, hi, hj] using this)
  have hbij : Function.Bijective bits :=
    (Fintype.bijective_iff_injective_and_card bits).mpr ⟨hinj, by simp⟩
  exact hbij.2 x

theorem tableIndex_lt (m : ℕ) (x : Fin m → Bool) : tableIndex x < 2 ^ m := by
  obtain ⟨i, hi⟩ := exists_bits m x
  rw [← hi, tableIndex_testBit m i.val i.isLt]; exact i.isLt

theorem testBit_tableIndex (m : ℕ) (x : Fin m → Bool) :
    (fun b : Fin m => (tableIndex x).testBit b) = x := by
  obtain ⟨i, hi⟩ := exists_bits m x
  have hidx : tableIndex x = i.val := by
    rw [← hi]; exact tableIndex_testBit m i.val i.isLt
  rw [hidx]; exact hi

/-- The witness of EW-TOP in the conventions of `Defs/MetaComplexity`: it is the length-`l`
prefix of the full table `T` (length `2 ^ m`), and the function with table `T` has circuit size
at most `C.size`. -/
theorem table_form (C : Circuit) (hC : FanInTwo C) (m l : ℕ) (hl : l ≤ 2 ^ m) :
    (tab C m (2 ^ m)).length = 2 ^ m ∧ tab C m l = (tab C m (2 ^ m)).take l ∧
      HasCircuitSize m (tableFun m (tab C m (2 ^ m))) C.size := by
  refine ⟨by simp [tab], ?_, ⟨C, hC, le_rfl, ?_⟩⟩
  · apply List.ext_getElem
    · simp [tab, hl]
    · intro j h1 h2
      simp [tab]
  · intro x
    have hlt : tableIndex x < 2 ^ m := tableIndex_lt m x
    unfold tableFun
    have hget : (tab C m (2 ^ m)).getD (tableIndex x) false =
        C.eval ((List.range m).map (fun b => Nat.testBit (tableIndex x) b)) := by
      simp [tab, List.getD_eq_getElem?_getD, hlt]
    rw [hget, range_map_testBit, testBit_tableIndex]

end SP341

#print axioms SP341.ew_bounded
#print axioms SP341.table_form

-- End of nexp-cards/rungs/80983c565651/sp341/lean/EWBridge.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_5fe7a5ab
