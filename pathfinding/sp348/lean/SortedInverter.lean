import Mathlib.Tactic

/-
  pathfinding/sp348/lean/SortedInverter.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_c5d71de7.
-/

/-!
# Inverting a sorted sequence of `2 ^ r - 1` bits with `r` negations

`inv r s` uses exactly one Boolean negation per level of the recursion (the `!s mid` below), so
`r` in total; everything else is built from `&&` and `||`. `SP348i.inv_spec`: on a non-increasing
sequence `s`, `inv r s i = !s i` for every `i < 2 ^ r - 1`. This is the core of Fischer's
inverter; sorting the inputs by threshold functions and the gate count are not formalized here.
-/

namespace SP348i

/-- Non-increasing Boolean sequence. -/
def Sorted (s : ℕ → Bool) : Prop := ∀ i j, i ≤ j → s j = true → s i = true

def inv : ℕ → (ℕ → Bool) → ℕ → Bool
  | 0, _ => fun _ => true
  | r + 1, s =>
    let mid := 2 ^ r - 1
    let nu := !s mid
    let nt := inv r (fun i => (s i && nu) || s (mid + 1 + i))
    fun i => if i < mid then nu && nt i else if i = mid then nu else nu || nt (i - mid - 1)

theorem inv_spec : ∀ (r : ℕ) (s : ℕ → Bool), Sorted s → ∀ i, i < 2 ^ r - 1 → inv r s i = !s i := by
  intro r
  induction r with
  | zero => intro s _ i hi; simp at hi
  | succ r ih =>
    intro s hs i hi
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    simp only [inv]
    cases hm : s (2 ^ r - 1) with
    | true =>
      -- the boundary lies in the upper half
      have ht : Sorted (fun i => (s i && !true) || s (2 ^ r - 1 + 1 + i)) := by
        intro a b hab h
        simp only [Bool.not_true, Bool.and_false, Bool.false_or] at h ⊢
        exact hs _ _ (by omega) h
      have hrec := ih _ ht
      by_cases h1 : i < 2 ^ r - 1
      · have : s i = true := hs i (2 ^ r - 1) (by omega) hm
        simp [h1, this]
      · by_cases h2 : i = 2 ^ r - 1
        · subst h2; simp [hm]
        · have h3 := hrec (i - (2 ^ r - 1) - 1) (by omega)
          have e : 2 ^ r - 1 + 1 + (i - (2 ^ r - 1) - 1) = i := by omega
          simp only [Bool.not_true, Bool.and_false, Bool.false_or, e] at h3
          simp [h1, h2, h3]
    | false =>
      -- the boundary lies in the lower half
      have hz : ∀ j, s (2 ^ r - 1 + 1 + j) = false := by
        intro j
        by_contra hc
        have := hs (2 ^ r - 1) (2 ^ r - 1 + 1 + j) (by omega) (by simpa using hc)
        rw [hm] at this
        exact absurd this (by decide)
      by_cases h1 : i < 2 ^ r - 1
      · have h3 : inv r s i = !s i := ih s hs i h1
        have hfun : (fun j => s j || s (2 ^ r - 1 + 1 + j)) = s := by
          funext j; simp [hz]
        simp [h1, hfun, h3]
      · by_cases h2 : i = 2 ^ r - 1
        · subst h2; simp [hm]
        · have : s i = false := by
            have := hz (i - (2 ^ r - 1) - 1)
            have e : 2 ^ r - 1 + 1 + (i - (2 ^ r - 1) - 1) = i := by omega
            rwa [e] at this
          simp [h1, h2, this]

end SP348i

#print axioms SP348i.inv_spec

-- End of pathfinding/sp348/lean/SortedInverter.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_c5d71de7
