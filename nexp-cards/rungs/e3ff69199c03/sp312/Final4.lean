import SP312.Final3
import SP312.Arith

/-!
# The time bound on the outside file's `timeMin`
-/

namespace SP312

/-- For every `K` and `eps > 0` there is `n0` such that for all `n ≥ n0`, all `m ≥ 2` with
`m ≤ eps * n * sqrt (log2 n)` and all `N`: `MainResults.timeMin K 3 m N ≤ 2^(5 K eps n)`. With
`m = 4 * (g + 3) + 1` this is the time of `circuit_counter_all` up to its polynomial term. -/
theorem timeMin_small' (K : ℕ) (eps : ℝ) (heps : 0 < eps) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ m N : ℕ, 2 ≤ m →
    (m : ℝ) ≤ eps * n * Real.sqrt (MainResults.lg n) →
    (MainResults.timeMin K 3 m N : ℝ) ≤ (2 : ℝ) ^ ((5 * K : ℝ) * eps * n) :=
  timeMin_small K eps heps

end SP312

#print axioms SP312.timeMin_small'
