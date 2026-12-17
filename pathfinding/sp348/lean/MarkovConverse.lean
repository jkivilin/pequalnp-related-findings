import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-
  pathfinding/sp348/lean/MarkovConverse.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_5fd0089f.
-/

/-!
# Markov's theorem, converse half (abstract form)

`HasDrops f k x`: there is an increasing chain ending below `x` along which `f` drops from `true`
to `false` at least `k` times. `SP348c.negComp_of_noDrops`: if no chain has `2 ^ r` drops, then
`f` is in `NegComp r` (first-NOT-gate form, as in `Markov.lean`; the definition is repeated here
so that the file stands alone).
-/

namespace SP348c

variable {α : Type*} [Preorder α]

def NegComp : ℕ → (α → Bool) → Prop
  | 0, f => Monotone f
  | r + 1, f => ∃ g : α → Bool, Monotone g ∧ ∃ F : Bool → α → Bool,
      (∀ b, NegComp r (F b)) ∧ ∀ x, f x = F (!g x) x

def HasDrops (f : α → Bool) : ℕ → α → Prop
  | 0, _ => True
  | k + 1, x => ∃ u v, u ≤ v ∧ v ≤ x ∧ f u = true ∧ f v = false ∧ HasDrops f k u

theorem hasDrops_mono (f : α → Bool) : ∀ (k : ℕ) {x y : α}, x ≤ y → HasDrops f k x → HasDrops f k y
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, hxy, ⟨u, v, huv, hvx, hu, hv, h⟩ => ⟨u, v, huv, le_trans hvx hxy, hu, hv, h⟩

theorem negComp_of_noDrops : ∀ (r : ℕ) (f : α → Bool), (∀ x, ¬ HasDrops f (2 ^ r) x) →
    NegComp r f := by
  intro r
  induction r with
  | zero =>
    intro f h u v huv
    by_contra hc
    have hu : f u = true := by
      cases hfu : f u with
      | true => rfl
      | false => exact absurd (by rw [hfu]; exact Bool.false_le _) hc
    have hv : f v = false := by
      cases hfv : f v with
      | false => rfl
      | true => exact absurd (by rw [hfv]; exact Bool.le_true _) hc
    exact h v ⟨u, v, huv, le_refl v, hu, hv, trivial⟩
  | succ r ih =>
    intro f h
    classical
    let R : α → Prop := fun x => HasDrops f (2 ^ r) x
    have Rmono : ∀ {x y : α}, x ≤ y → R x → R y := fun hxy hx => hasDrops_mono f _ hxy hx
    let g : α → Bool := fun x => decide (R x)
    let F : Bool → α → Bool := fun b x =>
      if b then (if R x then true else f x) else (if R x then f x else false)
    have hFt : ∀ x, ¬ R x → F true x = f x := by intro x hx; simp [F, hx]
    have hFt' : ∀ x, R x → F true x = true := by intro x hx; simp [F, hx]
    have hFf : ∀ x, R x → F false x = f x := by intro x hx; simp [F, hx]
    have hFf' : ∀ x, ¬ R x → F false x = false := by intro x hx; simp [F, hx]
    refine ⟨g, ?_, F, ?_, ?_⟩
    · intro x y hxy
      by_cases hx : R x
      · have hy : R y := Rmono hxy hx
        simp [g, hx, hy]
      · simp [g, hx]
    · intro b
      apply ih
      cases b with
      | true =>
        -- below the region `F true` is `f`; inside it is constantly true
        have key : ∀ (k : ℕ) (x : α), ¬ R x → HasDrops (F true) k x → HasDrops f k x := by
          intro k
          induction k with
          | zero => intro _ _ _; trivial
          | succ k ihk =>
            rintro x hx ⟨u, v, huv, hvx, hu, hv, hd⟩
            have hRv : ¬ R v := fun hv' => hx (Rmono hvx hv')
            have hRu : ¬ R u := fun hu' => hRv (Rmono huv hu')
            exact ⟨u, v, huv, hvx, by rw [← hFt u hRu]; exact hu, by rw [← hFt v hRv]; exact hv,
              ihk u hRu hd⟩
        intro x hx
        have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
        obtain ⟨k, hk⟩ : ∃ k, 2 ^ r = k + 1 := ⟨2 ^ r - 1, by omega⟩
        rw [hk] at hx
        obtain ⟨u, v, huv, hvx, hu, hv, hd⟩ := hx
        have hRv : ¬ R v := by
          intro hv'
          rw [hFt' v hv'] at hv
          exact absurd hv (by decide)
        have : HasDrops f (k + 1) v := key (k + 1) v hRv ⟨u, v, huv, le_refl v, hu, hv, hd⟩
        exact hRv (by show HasDrops f (2 ^ r) v; rw [hk]; exact this)
      | false =>
        -- inside the region `F false` is `f`; below it is constantly false
        have key : ∀ (k : ℕ) (x : α), HasDrops (F false) (k + 1) x →
            HasDrops f (2 ^ r + (k + 1)) x := by
          intro k
          induction k with
          | zero =>
            rintro x ⟨u, v, huv, hvx, hu, hv, _⟩
            have hRu : R u := by
              by_contra hc
              rw [hFf' u hc] at hu
              exact absurd hu (by decide)
            have hRv : R v := Rmono huv hRu
            exact ⟨u, v, huv, hvx, by rw [← hFf u hRu]; exact hu, by rw [← hFf v hRv]; exact hv, hRu⟩
          | succ k ihk =>
            rintro x ⟨u, v, huv, hvx, hu, hv, hd⟩
            have hRu : R u := by
              by_contra hc
              rw [hFf' u hc] at hu
              exact absurd hu (by decide)
            have hRv : R v := Rmono huv hRu
            exact ⟨u, v, huv, hvx, by rw [← hFf u hRu]; exact hu, by rw [← hFf v hRv]; exact hv,
              ihk u hd⟩
        intro x hx
        obtain ⟨k, hk⟩ : ∃ k, 2 ^ r = k + 1 :=
          ⟨2 ^ r - 1, by have : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity); omega⟩
        rw [hk] at hx
        have h2 := key k x hx
        apply h x
        have e : 2 ^ (r + 1) = 2 ^ r + (k + 1) := by rw [pow_succ]; omega
        rw [e]; exact h2
    · intro x
      by_cases hx : R x <;> simp [g, F, hx]

end SP348c

#print axioms SP348c.negComp_of_noDrops

-- End of pathfinding/sp348/lean/MarkovConverse.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_5fd0089f
