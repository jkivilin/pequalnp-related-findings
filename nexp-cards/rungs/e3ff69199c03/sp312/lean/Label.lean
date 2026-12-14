import Mathlib

/-!
# The label is a function of the count

With `c` accepting inputs among `2^r` and `n ≥ 2`: if at most a `2^-n` fraction is rejected then `2 c > 2^r`,
and if at most a `2^-n` fraction is accepted then `2 c ≤ 2^r`. So comparing twice the count with `2^r`
gives the label of a circuit of the game.
-/

namespace SP312

theorem label_one (r n c : ℕ) (hn : 2 ≤ n) (hc : c ≤ 2 ^ r) (h : (2 ^ r - c) * 2 ^ n ≤ 2 ^ r) :
    2 ^ r < 2 * c := by
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hpos : 0 < 2 ^ r := by positivity
  have h1 : (2 ^ r - c) * 4 ≤ 2 ^ r := (Nat.mul_le_mul_left _ h4).trans h
  omega

theorem label_zero (r n c : ℕ) (hn : 1 ≤ n) (h : c * 2 ^ n ≤ 2 ^ r) : 2 * c ≤ 2 ^ r := by
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h1 : c * 2 ≤ 2 ^ r := (Nat.mul_le_mul_left _ h2).trans h
  omega

end SP312

#print axioms SP312.label_one
