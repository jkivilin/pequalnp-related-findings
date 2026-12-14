import SP271.Bits
import PEqualNP.Defs.MetaComplexity

/-
  machine-kit/SP271/Table.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_4d70b7c1.
-/

/-!
# Row indices of a truth table as binary counters

`tableIndex y` (of `PEqualNP.Defs.MetaComplexity`) is the value of `List.ofFn y` read least significant bit
first; the row counter of the scan reaches `List.ofFn y` after `tableIndex y` increments from zero; and the
rows with a `true` entry are counted by `List.count`.
-/

namespace SP271

open PEqualNP.MetaComplexity

theorem val_ofFn : ∀ (n : ℕ) (y : Fin n → Bool), val (List.ofFn y) = tableIndex y
  | 0, y => by simp [val, tableIndex]
  | n + 1, y => by
      rw [List.ofFn_succ, val, val_ofFn n (fun i => y i.succ)]
      unfold tableIndex
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : y i.succ = true <;> simp [h, pow_succ, Nat.mul_comm]

theorem val_inj : ∀ a b : List Bool, a.length = b.length → val a = val b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, hv => by
      have hl : a.length = b.length := by simpa using h
      simp only [val] at hv
      have h2 : val a = val b := by cases x <;> cases y <;> simp at hv <;> omega
      have h1 : x = y := by cases x <;> cases y <;> simp at hv ⊢ <;> omega
      rw [h1, val_inj a b hl h2]

theorem incS_iter (y : List Bool) (i : ℕ) :
    (incS^[i] y).length = y.length ∧ val (incS^[i] y) = (val y + i) % 2 ^ y.length := by
  induction i with
  | zero => exact ⟨rfl, by simp [Nat.mod_eq_of_lt (val_lt y)]⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [incS_length, ih.1], ?_⟩
    rw [val_incS, ih.1, ih.2, Nat.mod_add_mod]
    rfl

theorem tableIndex_lt {n : ℕ} (y : Fin n → Bool) : tableIndex y < 2 ^ n := by
  have := val_lt (List.ofFn y)
  rwa [val_ofFn, List.length_ofFn] at this

/-- The row counter, started at zero, reaches the row `y` after `tableIndex y` increments. -/
theorem incS_iter_tableIndex {n : ℕ} (y : Fin n → Bool) :
    incS^[tableIndex y] (List.replicate n false) = List.ofFn y := by
  obtain ⟨h1, h2⟩ := incS_iter (List.replicate n false) (tableIndex y)
  refine val_inj _ _ (by simp [h1]) ?_
  rw [h2, val_ofFn]
  have hz : ∀ m : ℕ, val (List.replicate m false) = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, val, ih]
  rw [hz n, List.length_replicate, Nat.zero_add, Nat.mod_eq_of_lt (tableIndex_lt y)]

theorem tableIndex_injective (n : ℕ) : Function.Injective (tableIndex (n := n)) := by
  intro y y' h
  have : List.ofFn y = List.ofFn y' := val_inj _ _ (by simp) (by rw [val_ofFn, val_ofFn, h])
  exact List.ofFn_injective this

theorem image_tableIndex (n : ℕ) :
    (Finset.univ : Finset (Fin n → Bool)).image tableIndex = Finset.range (2 ^ n) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (tableIndex_lt y)
  · rw [Finset.card_image_of_injective _ (tableIndex_injective n)]
    simp

theorem count_eq_sum : ∀ T : List Bool,
    T.count true = ∑ i ∈ Finset.range T.length, if T.getD i false = true then 1 else 0
  | [] => by simp
  | b :: T => by
      rw [List.length_cons, Finset.sum_range_succ', List.count_cons, count_eq_sum T]
      simp

/-- The number of rows with a `true` entry. -/
theorem card_rows (n : ℕ) (T : List Bool) (hT : T.length = 2 ^ n) :
    (Finset.univ.filter fun y : Fin n → Bool => T.getD (tableIndex y) false = true).card =
      T.count true := by
  rw [count_eq_sum, hT, ← image_tableIndex n,
    Finset.sum_image (fun a _ b _ h => tableIndex_injective n h), Finset.card_filter]

/-- Every number below `2 ^ m` is written by some string of `m` bits. -/
theorem exists_val : ∀ (m v : ℕ), v < 2 ^ m → ∃ l : List Bool, l.length = m ∧ val l = v
  | 0, v, h => ⟨[], rfl, by simp at h; simp [val, h]⟩
  | m + 1, v, h => by
      obtain ⟨l, hl, hv⟩ := exists_val m (v / 2) (by rw [pow_succ] at h; omega)
      refine ⟨decide (v % 2 = 1) :: l, by simp [hl], ?_⟩
      simp only [val, hv, decide_eq_true_eq]
      split_ifs <;> omega

end SP271

#print axioms SP271.card_rows
#print axioms SP271.incS_iter_tableIndex
#print axioms SP271.exists_val

-- End of machine-kit/SP271/Table.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_4d70b7c1
