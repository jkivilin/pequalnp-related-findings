import SP276.Rows

/-!
# The bound for every nonzero mask

`main_bound`: over a field `F` with two elements, for every mask `1 ≤ cm < 64` and every `k`, the
polynomial-side character sum `sC Q N k` with `N = toPoly (pc NB cm)` satisfies `sC² ≤ 400 · 2^k` (or `k = 0`).
-/

namespace SP276

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

theorem not_dvd_of_mm {m : ℕ} (hm : m < 1024) (h : mm m 273 10 ≠ 0) :
    ¬ Qm F ∣ toPoly F m * derivative (Qm F) := by
  intro hdvd
  have hQ' : toPoly F 273 = derivative (Qm F) := by
    rw [← der_Q]; exact toPoly_der (by norm_num)
  rw [← hQ'] at hdvd
  obtain ⟨-, hs⟩ := mm_spec (F := F) hm 10 273 (by norm_num)
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd Qm_monic).mpr hdvd] at hs
  exact h (toPoly_injective (F := F) (by rw [hs, toPoly_zero]))

theorem main_bound (h2 : ∀ z : F, z = 0 ∨ z = 1) (hcard : Fintype.card F = 2) (cm : ℕ) (h1 : 1 ≤ cm)
    (hlt : cm < 64) (k : ℕ) :
    (sC (Qm F) (toPoly F (pc NB cm)) k) ^ 2 ≤ 400 * 2 ^ k ∨ k = 0 := by
  have hck := rows_ok cm hlt h1
  unfold rowCheck at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨hrowEq, hcert⟩, hmm⟩ := hck
  have hm : pc NB cm < 1024 := pc_lt NB cm NB_lt
  have hND := not_dvd_of_mm (F := F) hm hmm
  have hlen : (rowOf cm).length = 20 := by rw [← hrowEq]; simp
  refine cert_bound (fun n => aC (Qm F) (toPoly F (pc NB cm)) n) (fun m => sC (Qm F) (toPoly F (pc NB cm)) m)
    (rowOf cm) (certOf cm) ?_ (fun n => logderiv h2 Qm_monic n) hcert k
  intro n
  by_cases hn : n < 20
  · rw [aC_table h2 hcard cm n hn, ← hrowEq]
    simp [List.getD_eq_getElem?_getD, hn]
  · rw [aC_vanish h2 hcard Qm_monic hND (by rw [Qm_natDegree]; omega),
      List.getD_eq_default _ _ (by omega)]

end SP276

#print axioms SP276.main_bound
