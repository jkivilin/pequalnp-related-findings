import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-
  pathfinding/sp348/lean/Markov.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_1b8c66c1.
-/

/-!
# Markov's bound for computations with `r` negations (abstract form)

`NegComp r f`: `f` is computed with at most `r` negations, in the "first NOT gate" form: either
`f` is monotone (`r = 0`), or `f x = F (!g x) x` with `g` monotone (the input of the first NOT
gate) and both `F true`, `F false` computed with one negation fewer. Every Boolean circuit with
`r` NOT gates has this form (cut at the first NOT gate in topological order); that step is not
formalized here.

Main result `SP348.decreases_lt`: along any monotone sequence, such an `f` drops from `true` to
`false` fewer than `2 ^ r` times.
-/

namespace SP348

variable {α : Type*} [Preorder α]

def NegComp : ℕ → (α → Bool) → Prop
  | 0, f => Monotone f
  | r + 1, f => ∃ g : α → Bool, Monotone g ∧ ∃ F : Bool → α → Bool,
      (∀ b, NegComp r (F b)) ∧ ∀ x, f x = F (!g x) x

/-- The positions in `[a, b)` where `f` drops along the sequence `c`. -/
def drops (f : α → Bool) (c : ℕ → α) (a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter (fun i => f (c i) = true ∧ f (c (i + 1)) = false)

omit [Preorder α] in
theorem drops_subset_of_eq {f f' : α → Bool} {c : ℕ → α} {a b a' b' : ℕ}
    (hab : ∀ i, a ≤ i → i < b → a' ≤ i ∧ i < b')
    (h : ∀ i, a ≤ i → i ≤ b → f (c i) = f' (c i)) :
    drops f c a b ⊆ drops f' c a' b' := by
  intro i hi
  simp only [drops, Finset.mem_filter, Finset.mem_Ico] at hi ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hi
  refine ⟨hab i h1 h2, ?_, ?_⟩
  · rw [← h i h1 (by omega)]; exact h3
  · rw [← h (i + 1) (by omega) (by omega)]; exact h4

theorem decreases_lt : ∀ (r : ℕ) (f : α → Bool), NegComp r f →
    ∀ (c : ℕ → α), Monotone c → ∀ a b : ℕ, (drops f c a b).card < 2 ^ r := by
  intro r
  induction r with
  | zero =>
    intro f hf c hc a b
    have : drops f c a b = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      simp only [drops, Finset.mem_filter, Finset.mem_Ico] at hi
      have hm : f (c i) ≤ f (c (i + 1)) := hf (hc (Nat.le_succ i))
      rw [hi.2.1, hi.2.2] at hm
      exact absurd hm (by decide)
    simp [this]
  | succ r ih =>
    intro f hf c hc a b
    obtain ⟨g, hg, F, hF, hfF⟩ := hf
    have hgc : Monotone (fun i => g (c i)) := fun i j hij => hg (hc hij)
    have up : ∀ i j, i ≤ j → g (c i) = true → g (c j) = true := by
      intro i j hij h
      have := hgc hij
      simp only [h] at this
      exact Bool.eq_true_of_true_le this
    by_cases hex : ∃ i, g (c i) = true
    · classical
      let T := Nat.find hex
      have hT : g (c T) = true := Nat.find_spec hex
      have hlt : ∀ i, i < T → g (c i) = false := by
        intro i hi
        have := Nat.find_min hex hi
        simpa using this
      have hge : ∀ i, T ≤ i → g (c i) = true := fun i hi => up T i hi hT
      have h1 := ih (F true) (hF true) c hc a (T - 1)
      have h2 := ih (F false) (hF false) c hc T b
      have hsub : drops f c a b ⊆
          drops (F true) c a (T - 1) ∪ ({T - 1} ∪ drops (F false) c (max a T) b) := by
        intro i hi
        have hi' := hi
        simp only [drops, Finset.mem_filter, Finset.mem_Ico] at hi'
        obtain ⟨⟨hai, hib⟩, h3, h4⟩ := hi'
        simp only [Finset.mem_union, Finset.mem_singleton]
        rcases Nat.lt_trichotomy (i + 1) T with h | h | h
        · left
          simp only [drops, Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨hai, by omega⟩, ?_, ?_⟩
          · have := hfF (c i); rw [hlt i (by omega)] at this; simpa [this] using h3
          · have := hfF (c (i + 1)); rw [hlt (i + 1) h] at this; simpa [this] using h4
        · right; left; omega
        · right; right
          simp only [drops, Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, hib⟩, ?_, ?_⟩
          · have := hfF (c i); rw [hge i (by omega)] at this; simpa [this] using h3
          · have := hfF (c (i + 1)); rw [hge (i + 1) (by omega)] at this; simpa [this] using h4
      have h2' : (drops (F false) c (max a T) b).card < 2 ^ r :=
        ih (F false) (hF false) c hc (max a T) b
      have hcard := Finset.card_le_card hsub
      have hu1 := Finset.card_union_le (drops (F true) c a (T - 1))
        ({T - 1} ∪ drops (F false) c (max a T) b)
      have hu2 := Finset.card_union_le ({T - 1} : Finset ℕ) (drops (F false) c (max a T) b)
      have hs : ({T - 1} : Finset ℕ).card = 1 := Finset.card_singleton _
      have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega
    · have hall : ∀ i, g (c i) = false := by
        intro i
        by_contra h
        exact hex ⟨i, by simpa using h⟩
      have hsub : drops f c a b ⊆ drops (F true) c a b := by
        apply drops_subset_of_eq (fun i h1 h2 => ⟨h1, h2⟩)
        intro i _ _
        have := hfF (c i); rw [hall i] at this; simpa using this
      have h1 := ih (F true) (hF true) c hc a b
      have hcard := Finset.card_le_card hsub
      have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega

end SP348

#print axioms SP348.decreases_lt

-- End of pathfinding/sp348/lean/Markov.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_1b8c66c1
