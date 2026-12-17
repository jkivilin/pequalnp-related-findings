import Mathlib.Order.Monotone.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-
  pathfinding/sp348/lean/LexChain.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_598bc45b.
-/

/-!
# The NOT-gate outputs of a circuit are lexicographically non-increasing

Sequential form of a computation with `r` negations: `g i x z` is the (monotone) input of the
`i`-th NOT gate, as a function of the input `x` and of the outputs `z` of the NOT gates; when the `i`-th
gate is evaluated only the earlier outputs are set (later positions read `false`). `nots g r x` is the vector of the first `r` NOT
outputs. `SP348l.lex_antitone`: for `x ≤ y` the vectors agree, or at the first place where they
differ `x` has `true` and `y` has `false`. So the vector, read as a binary number, is
non-increasing in `x`, and the sets `{x | nots g r x = t}` are the levels of a monotone map onto
at most `2 ^ r` values (Theorem A of NOTES.md, the level structure; sizes are not formalized).
`SP348l.fibre`: on a level the output is a monotone function of `x` with the NOT outputs fixed.
-/

namespace SP348l

variable {α : Type*} [Preorder α]

/-- The outputs of the first `r` NOT gates on input `x` (`false` from position `r` on). -/
def nots (g : ℕ → α → (ℕ → Bool) → Bool) : ℕ → α → ℕ → Bool
  | 0, _ => fun _ => false
  | r + 1, x => Function.update (nots g r x) r (!g r x (nots g r x))

omit [Preorder α] in
theorem nots_of_ge (g : ℕ → α → (ℕ → Bool) → Bool) :
    ∀ (r : ℕ) (x : α) (j : ℕ), r ≤ j → nots g r x j = false
  | 0, _, _, _ => rfl
  | r + 1, x, j, h => by
    rw [nots, Function.update_of_ne (by omega)]
    exact nots_of_ge g r x j (by omega)

omit [Preorder α] in
theorem nots_succ_of_lt (g : ℕ → α → (ℕ → Bool) → Bool) (r : ℕ) (x : α) (j : ℕ) (h : j < r) :
    nots g (r + 1) x j = nots g r x j := by
  rw [nots, Function.update_of_ne (by omega)]

theorem lex_antitone (g : ℕ → α → (ℕ → Bool) → Bool)
    (hm : ∀ i z, Monotone fun x => g i x z) {x y : α} (hxy : x ≤ y) :
    ∀ r : ℕ, (∀ j, nots g r x j = nots g r y j) ∨
      ∃ i, i < r ∧ (∀ j, j < i → nots g r x j = nots g r y j) ∧
        nots g r x i = true ∧ nots g r y i = false := by
  intro r
  induction r with
  | zero => left; intro j; rfl
  | succ r ih =>
    rcases ih with heq | ⟨i, hi, hpre, hx, hy⟩
    · -- equal so far: the next NOT input is monotone in the input
      have hfun : nots g r x = nots g r y := funext heq
      have hle : g r x (nots g r x) ≤ g r y (nots g r y) := by
        rw [hfun]; exact hm r _ hxy
      by_cases hsame : g r x (nots g r x) = g r y (nots g r y)
      · left
        intro j
        simp only [nots, hfun]
        rw [hfun] at hsame
        simp [hsame]
      · right
        refine ⟨r, by omega, ?_, ?_, ?_⟩
        · intro j hj
          rw [nots_succ_of_lt g r x j hj, nots_succ_of_lt g r y j hj]
          exact heq j
        · have hgx : g r x (nots g r x) = false := by
            cases h1 : g r x (nots g r x) with
            | false => rfl
            | true =>
              rw [h1] at hle hsame
              have := Bool.eq_true_of_true_le hle
              exact absurd this.symm hsame
          simp [nots, hgx]
        · have hgy : g r y (nots g r y) = true := by
            cases h1 : g r y (nots g r y) with
            | true => rfl
            | false =>
              rw [h1] at hle hsame
              cases h2 : g r x (nots g r x) with
              | false => exact absurd h2 hsame
              | true => rw [h2] at hle; exact absurd hle (by decide)
          simp [nots, hgy]
    · right
      refine ⟨i, by omega, ?_, ?_, ?_⟩
      · intro j hj
        rw [nots_succ_of_lt g r x j (by omega), nots_succ_of_lt g r y j (by omega)]
        exact hpre j hj
      · rw [nots_succ_of_lt g r x i hi]; exact hx
      · rw [nots_succ_of_lt g r y i hi]; exact hy

omit [Preorder α] in
/-- On a level set the function is the output map with the NOT outputs fixed. -/
theorem fibre (g : ℕ → α → (ℕ → Bool) → Bool) (o : α → (ℕ → Bool) → Bool) (r : ℕ)
    (t : ℕ → Bool) (x : α) (h : nots g r x = t) : o x (nots g r x) = o x t := by
  rw [h]

end SP348l

#print axioms SP348l.lex_antitone

-- End of pathfinding/sp348/lean/LexChain.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_598bc45b
