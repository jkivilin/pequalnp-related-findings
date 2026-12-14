import Mathlib

/-
  nexp-cards/c21348faccb25.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_b8aa9a44.
-/

/-- Card 21348faccb25: for `2 ≤ n ≤ 2^h` and `b + r ≥ 2n + 10h`, the cumulative charge `Σ_{i ≤ n} 4 i³ 4^i` is
strictly below one sixth of `2^(b+r)`. -/
theorem X (n h b r : ℕ) (hn : 2 ≤ n) (hh : n ≤ 2 ^ h) (hb : 2 * n + 10 * h ≤ b + r) :
    6 * ∑ i ∈ Finset.range (n + 1), 4 * i ^ 3 * 4 ^ i < 2 ^ (b + r) := by
  have hS : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), 4 * i ^ 3 * 4 ^ i ≤ 8 * m ^ 3 * 4 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 : 8 * m ^ 3 ≤ 16 * (m + 1) ^ 3 := by
        have : m ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ m) 3
        omega
      calc ∑ i ∈ Finset.range (m + 1), 4 * i ^ 3 * 4 ^ i + 4 * (m + 1) ^ 3 * 4 ^ (m + 1)
          ≤ 8 * m ^ 3 * 4 ^ m + 4 * (m + 1) ^ 3 * 4 ^ (m + 1) := Nat.add_le_add_right ih _
        _ = (8 * m ^ 3 + 16 * (m + 1) ^ 3) * 4 ^ m := by ring
        _ ≤ (16 * (m + 1) ^ 3 + 16 * (m + 1) ^ 3) * 4 ^ m :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_right h1 _)
        _ = 8 * (m + 1) ^ 3 * 4 ^ (m + 1) := by ring
  have h7 : 128 ≤ n ^ 7 := by
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ n ^ 7 := Nat.pow_le_pow_left hn 7
  have h48 : 48 * n ^ 3 < n ^ 10 := by
    have hpos : 0 < n ^ 3 := by positivity
    calc 48 * n ^ 3 < 128 * n ^ 3 := by omega
      _ ≤ n ^ 7 * n ^ 3 := Nat.mul_le_mul_right _ h7
      _ = n ^ 10 := by ring
  have h10 : n ^ 10 ≤ 2 ^ (10 * h) := by
    calc n ^ 10 ≤ (2 ^ h) ^ 10 := Nat.pow_le_pow_left hh 10
      _ = 2 ^ (10 * h) := by rw [← pow_mul, mul_comm]
  have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have hp4 : 0 < (4 : ℕ) ^ n := by positivity
  calc 6 * ∑ i ∈ Finset.range (n + 1), 4 * i ^ 3 * 4 ^ i
      ≤ 6 * (8 * n ^ 3 * 4 ^ n) := Nat.mul_le_mul_left _ (hS n)
    _ = 48 * n ^ 3 * 4 ^ n := by ring
    _ < n ^ 10 * 4 ^ n := Nat.mul_lt_mul_of_pos_right h48 hp4
    _ ≤ 2 ^ (10 * h) * 4 ^ n := Nat.mul_le_mul_right _ h10
    _ = 2 ^ (2 * n + 10 * h) := by rw [h4, ← pow_add, add_comm]
    _ ≤ 2 ^ (b + r) := Nat.pow_le_pow_right (by norm_num) hb

#print axioms X

-- End of nexp-cards/c21348faccb25.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_b8aa9a44
