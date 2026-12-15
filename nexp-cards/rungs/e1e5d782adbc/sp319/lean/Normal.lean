import Mathlib

/-
  e1e5d782adbc/sp319/lean/Normal.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_7d0fb765.
-/

/-!
# Multipliers that respect the bitwise product (cards e1e5d782adbc, 27718ce34332)

`K` is a commutative ring and `g ^ (n + 1) = 1`. A vector of `F_2^n` is given by its support `x : Finset (Fin n)`
and stands for the element `Φ x = ∑ i ∈ x, g ^ (i + 1)`; the bitwise product of `x` and `y` is `x ∩ y`.
`shift_works`: if position `k` is outside `x` and `y`, then multiplication by `g ^ (n - k)` sends
`Φ x`, `Φ y`, `Φ (x ∩ y)` to `Φ x'`, `Φ y'`, `Φ (x' ∩ y')` for the shifted supports `x'`, `y'`.
So the point `(x, y, x ∩ y)` of the product graph stays on the graph under this multiplier.
`multipliers_distinct`: for different `k` these multipliers are different and none is `1`, if the powers
`g^0, ..., g^n` are distinct. Hence at least `1 + #{k : k ∉ x ∪ y}` multipliers work for `(x, y)`.
-/

namespace SP319

open Finset

variable {K : Type*} [CommRing K]

/-- The element with support `x`. -/
def Phi (n : ℕ) (g : K) (x : Finset (Fin n)) : K := ∑ i ∈ x, g ^ (i.val + 1)

/-- The shift of positions caused by multiplication by `g ^ (n - k)`. -/
def sig (n : ℕ) (k i : Fin n) : Fin n :=
  if h : i.val < k.val then ⟨i.val + (n - k.val), by have := k.isLt; omega⟩
  else if h' : k.val < i.val then ⟨i.val - k.val - 1, by have := i.isLt; omega⟩
  else i

theorem sig_pow (n : ℕ) (g : K) (hg : g ^ (n + 1) = 1) (k i : Fin n) (hik : i ≠ k) :
    g ^ (n - k.val) * g ^ (i.val + 1) = g ^ ((sig n k i).val + 1) := by
  have hk := k.isLt
  have hi := i.isLt
  unfold sig
  by_cases h : i.val < k.val
  · rw [dif_pos h, ← pow_add]
    congr 1
    show n - k.val + (i.val + 1) = i.val + (n - k.val) + 1
    omega
  · have h' : k.val < i.val := by
      rcases Nat.lt_or_ge k.val i.val with h1 | h1
      · exact h1
      · exact absurd (Fin.ext (by omega)) hik
    rw [dif_neg h, dif_pos h', ← pow_add]
    have e : n - k.val + (i.val + 1) = (n + 1) + (i.val - k.val - 1 + 1) := by omega
    show g ^ (n - k.val + (i.val + 1)) = g ^ (i.val - k.val - 1 + 1)
    rw [e, pow_add, hg, one_mul]

theorem sig_inj (n : ℕ) (k : Fin n) (s : Finset (Fin n)) (hk : k ∉ s) : Set.InjOn (sig n k) (s : Set (Fin n)) := by
  intro i hi j hj hij
  have hik : i ≠ k := fun h => hk (h ▸ hi)
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  have hkl := k.isLt
  have hil := i.isLt
  have hjl := j.isLt
  have hv := congrArg Fin.val hij
  unfold sig at hv
  have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
  have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  apply Fin.ext
  by_cases h1 : i.val < k.val <;> by_cases h2 : j.val < k.val
  · rw [dif_pos h1, dif_pos h2] at hv
    simp only at hv
    omega
  · have h2' : k.val < j.val := by omega
    rw [dif_pos h1, dif_neg h2, dif_pos h2'] at hv
    simp only at hv
    omega
  · have h1' : k.val < i.val := by omega
    rw [dif_neg h1, dif_pos h1', dif_pos h2] at hv
    simp only at hv
    omega
  · have h1' : k.val < i.val := by omega
    have h2' : k.val < j.val := by omega
    rw [dif_neg h1, dif_pos h1', dif_neg h2, dif_pos h2'] at hv
    simp only at hv
    omega

theorem mul_Phi (n : ℕ) (g : K) (hg : g ^ (n + 1) = 1) (k : Fin n) (s : Finset (Fin n)) (hk : k ∉ s) :
    g ^ (n - k.val) * Phi n g s = Phi n g (s.image (sig n k)) := by
  unfold Phi
  rw [Finset.sum_image (sig_inj n k s hk), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact sig_pow n g hg k i (fun h => hk (h ▸ hi))

/-- **The multiplier `g ^ (n - k)` respects the bitwise product at every point with a zero at position `k` in
both coordinates.** -/
theorem shift_works (n : ℕ) (g : K) (hg : g ^ (n + 1) = 1) (x y : Finset (Fin n)) (k : Fin n)
    (hkx : k ∉ x) (hky : k ∉ y) :
    ∃ x' y' : Finset (Fin n),
      g ^ (n - k.val) * Phi n g x = Phi n g x' ∧ g ^ (n - k.val) * Phi n g y = Phi n g y' ∧
      g ^ (n - k.val) * Phi n g (x ∩ y) = Phi n g (x' ∩ y') := by
  classical
  refine ⟨x.image (sig n k), y.image (sig n k), mul_Phi n g hg k x hkx, mul_Phi n g hg k y hky, ?_⟩
  have hkxy : k ∉ x ∪ y := by
    rw [Finset.mem_union]; exact fun h => h.elim hkx hky
  have hinj : Set.InjOn (sig n k) (↑(x ∪ y) : Set (Fin n)) := sig_inj n k (x ∪ y) hkxy
  rw [← Finset.image_inter_of_injOn x y (by rwa [Finset.coe_union] at hinj)]
  exact mul_Phi n g hg k (x ∩ y) (fun h => hkx (Finset.mem_inter.mp h).1)

/-- The multipliers are pairwise different and different from `1` when `g^0, ..., g^n` are distinct. -/
theorem multipliers_distinct (n : ℕ) (g : K) (hd : ∀ i j : ℕ, i ≤ n → j ≤ n → g ^ i = g ^ j → i = j) :
    Function.Injective (fun k : Fin n => g ^ (n - k.val)) ∧ ∀ k : Fin n, g ^ (n - k.val) ≠ 1 := by
  refine ⟨fun k l h => ?_, fun k h => ?_⟩
  · have := hd (n - k.val) (n - l.val) (Nat.sub_le _ _) (Nat.sub_le _ _) h
    have hk := k.isLt
    have hl := l.isLt
    exact Fin.ext (by omega)
  · have := hd (n - k.val) 0 (Nat.sub_le _ _) (Nat.zero_le _) (by rw [h, pow_zero])
    have hk := k.isLt
    omega

end SP319

#print axioms SP319.shift_works
#print axioms SP319.multipliers_distinct

-- End of e1e5d782adbc/sp319/lean/Normal.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_7d0fb765
