import Mathlib

/-
  formula-shrinkage/lean/Khrapchenko.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_f4cebb32.
-/

/-!
The formula definitions that follow are those of the pequalnp.com project
(github.com/open-goat/pequalnp-proofs, PEqualNP/Defs/DeMorganFormula.lean, Apache 2.0).
-/

namespace PEqualNP.MetaComplexity

/-- A de Morgan formula on `n` inputs: a literal `lit i b` (the input `i` when `b` is true, its
negation when `b` is false), or the AND or the OR of two formulas. -/
inductive DMFormula (n : ℕ) : Type
  | lit : Fin n → Bool → DMFormula n
  | and : DMFormula n → DMFormula n → DMFormula n
  | or : DMFormula n → DMFormula n → DMFormula n

/-- The value of a formula at the input `x`. -/
def DMFormula.eval {n : ℕ} : DMFormula n → (Fin n → Bool) → Bool
  | DMFormula.lit i b, x => if b then x i else !x i
  | DMFormula.and φ ψ, x => φ.eval x && ψ.eval x
  | DMFormula.or φ ψ, x => φ.eval x || ψ.eval x

/-- The number of leaves of a formula, every occurrence of a literal counted. -/
def DMFormula.leaves {n : ℕ} : DMFormula n → ℕ
  | DMFormula.lit _ _ => 1
  | DMFormula.and φ ψ => φ.leaves + ψ.leaves
  | DMFormula.or φ ψ => φ.leaves + ψ.leaves

/-- `f` is computed by a de Morgan formula with at most `s` leaves. -/
def HasLeafSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ φ : DMFormula n, φ.leaves ≤ s ∧ ∀ x : Fin n → Bool, φ.eval x = f x

end PEqualNP.MetaComplexity

namespace Khrap

open PEqualNP.MetaComplexity Finset

variable {n : ℕ}

/-- Pairs of inputs, one in `A` and one in `B`, that differ in exactly one place. -/
def E (A B : Finset (Fin n → Bool)) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  (A ×ˢ B).filter fun p => ∃ i, p.2 = Function.update p.1 i (!p.1 i)

theorem merge (a b c s t x y : ℕ) (h1 : x ^ 2 ≤ s * (a * c)) (h2 : y ^ 2 ≤ t * (b * c)) :
    (x + y) ^ 2 ≤ (s + t) * ((a + b) * c) := by
  have h3 : (x * y) ^ 2 ≤ (s * (b * c)) * (t * (a * c)) := by
    calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
      _ ≤ (s * (a * c)) * (t * (b * c)) := Nat.mul_le_mul h1 h2
      _ = _ := by ring
  have h4 : 2 * (x * y) ≤ s * (b * c) + t * (a * c) := by
    generalize s * (b * c) = P at h3 ⊢
    generalize t * (a * c) = Q at h3 ⊢
    generalize x * y = z at h3 ⊢
    apply (Nat.pow_le_pow_iff_left two_ne_zero).1
    zify at h3 ⊢
    nlinarith [sq_nonneg ((P : ℤ) - Q)]
  calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
    _ ≤ s * (a * c) + t * (b * c) + (s * (b * c) + t * (a * c)) := Nat.add_le_add (Nat.add_le_add h1 h2) h4
    _ = _ := by ring

theorem odd_succ (m : ℕ) : decide (Odd m) = !decide (Odd (m + 1)) := by
  have this : Odd (m + 1) ↔ ¬ Odd m := Nat.odd_add_one
  by_cases h : Odd m
  · rw [decide_eq_true h, decide_eq_false (by rw [this]; exact not_not.2 h)]; rfl
  · rw [decide_eq_false h, decide_eq_true (this.2 h)]; rfl

theorem E_lit (i : Fin n) (b : Bool) (A B : Finset (Fin n → Bool))
    (hA : ∀ x ∈ A, (if b then x i else !x i) = true) (hB : ∀ x ∈ B, (if b then x i else !x i) = false) :
    (E A B).card ^ 2 ≤ A.card * B.card := by
  have hd : ∀ p ∈ E A B, p.2 = Function.update p.1 i (!p.1 i) := by
    intro p hp
    obtain ⟨hp, j, hj⟩ := mem_filter.1 hp
    have h1 := hA _ (mem_product.1 hp).1
    have h2 := hB _ (mem_product.1 hp).2
    by_cases hij : i = j
    · subst hij; exact hj
    · rw [hj, Function.update_of_ne hij] at h2
      rw [h1] at h2; cases h2
  have hl : (E A B).card ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp; exact (mem_product.1 (mem_filter.1 hp).1).1
    · intro p hp q hq h
      have : p.1 = q.1 := h
      exact Prod.ext this (by rw [hd p hp, hd q hq, this])
  have hr : (E A B).card ≤ B.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp; exact (mem_product.1 (mem_filter.1 hp).1).2
    · intro p hp q hq h
      have h' : p.2 = q.2 := h
      have e : ∀ p ∈ E A B, p.1 = Function.update p.2 i (!p.2 i) := by
        intro p hp
        rw [hd p hp]
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      exact Prod.ext (by rw [e p hp, e q hq, h']) h'
  rw [sq]
  exact Nat.mul_le_mul hl hr

theorem split_left (A B : Finset (Fin n → Bool)) (P : (Fin n → Bool) → Bool) :
    (E A B).card = (E (A.filter fun x => P x = true) B).card + (E (A.filter fun x => ¬ P x = true) B).card ∧
    A.card = (A.filter fun x => P x = true).card + (A.filter fun x => ¬ P x = true).card := by
  refine ⟨?_, (card_filter_add_card_filter_not _).symm⟩
  rw [← card_filter_add_card_filter_not (s := E A B) (fun p => P p.1 = true)]
  congr 2
  · ext p; simp only [E, mem_filter, mem_product]; tauto
  · ext p; simp only [E, mem_filter, mem_product]; tauto

theorem split_right (A B : Finset (Fin n → Bool)) (P : (Fin n → Bool) → Bool) :
    (E A B).card = (E A (B.filter fun x => P x = true)).card + (E A (B.filter fun x => ¬ P x = true)).card ∧
    B.card = (B.filter fun x => P x = true).card + (B.filter fun x => ¬ P x = true).card := by
  refine ⟨?_, (card_filter_add_card_filter_not _).symm⟩
  rw [← card_filter_add_card_filter_not (s := E A B) (fun p => P p.2 = true)]
  congr 2
  · ext p; simp only [E, mem_filter, mem_product]; tauto
  · ext p; simp only [E, mem_filter, mem_product]; tauto

/-- Khrapchenko's bound. -/
theorem khrapchenko (φ : DMFormula n) : ∀ A B : Finset (Fin n → Bool),
    (∀ x ∈ A, φ.eval x = true) → (∀ x ∈ B, φ.eval x = false) →
    (E A B).card ^ 2 ≤ φ.leaves * (A.card * B.card) := by
  induction φ with
  | lit i b =>
    intro A B hA hB
    simpa [DMFormula.leaves] using E_lit i b A B hA hB
  | or φ ψ h1 h2 =>
    intro A B hA hB
    obtain ⟨e1, e2⟩ := split_left A B φ.eval
    rw [e1, e2, DMFormula.leaves]
    apply merge
    · apply h1
      · intro x hx; exact (mem_filter.1 hx).2
      · intro x hx; have := hB x hx; simp [DMFormula.eval] at this; exact this.1
    · apply h2
      · intro x hx
        have h3 := hA x (mem_filter.1 hx).1
        have h4 := (mem_filter.1 hx).2
        simp [DMFormula.eval] at h3 h4
        rw [h4] at h3; simpa using h3
      · intro x hx; have := hB x hx; simp [DMFormula.eval] at this; exact this.2
  | and φ ψ h1 h2 =>
    intro A B hA hB
    obtain ⟨e1, e2⟩ := split_right A B (fun x => !φ.eval x)
    rw [e1, e2, DMFormula.leaves, Nat.mul_comm A.card]
    apply merge
    · rw [Nat.mul_comm _ A.card]
      apply h1
      · intro x hx; have := hA x hx; simp [DMFormula.eval] at this; exact this.1
      · intro x hx; have := (mem_filter.1 hx).2; simpa using this
    · rw [Nat.mul_comm _ A.card]
      apply h2
      · intro x hx; have := hA x hx; simp [DMFormula.eval] at this; exact this.2
      · intro x hx
        have h3 := hB x (mem_filter.1 hx).1
        have h4 := (mem_filter.1 hx).2
        simp [DMFormula.eval] at h3 h4
        rw [h4] at h3; simpa using h3

def par (x : Fin n → Bool) : Bool := decide (Odd (univ.filter fun i => x i = true).card)

theorem par_flip (x : Fin n → Bool) (i : Fin n) : par (Function.update x i (!x i)) = !par x := by
  unfold par
  by_cases h : x i = true
  · have e : (univ.filter fun j => x j = true) = insert i (univ.filter fun j => Function.update x i (!x i) j = true) := by
      ext j; by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj, Function.update_of_ne hj]
    rw [e, card_insert_of_notMem (by simp [h])]
    exact odd_succ _
  · have e : (univ.filter fun j => Function.update x i (!x i) j = true) = insert i (univ.filter fun j => x j = true) := by
      ext j; by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj, Function.update_of_ne hj]
    rw [e, card_insert_of_notMem (by simp [h])]
    rw [odd_succ (univ.filter fun j => x j = true).card, Bool.not_not]

theorem parity_floor (φ : DMFormula n) (h : ∀ x, φ.eval x = par x) : n ^ 2 ≤ φ.leaves := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let A : Finset (Fin n → Bool) := univ.filter fun x => par x = true
  let B : Finset (Fin n → Bool) := univ.filter fun x => par x = false
  have hfl : ∀ x : Fin n → Bool, ∀ i, Function.update (Function.update x i (!x i)) i (!(Function.update x i (!x i)) i) = x := by
    intro x i; simp
  have hAB : A.card = B.card := by
    let i : Fin n := ⟨0, hn⟩
    refine card_bij' (fun x _ => Function.update x i (!x i)) (fun x _ => Function.update x i (!x i)) ?_ ?_ ?_ ?_
    · intro x hx; simp only [A, B, mem_filter, mem_univ, true_and] at *; rw [par_flip, hx]; rfl
    · intro x hx; simp only [A, B, mem_filter, mem_univ, true_and] at *; rw [par_flip, hx]; rfl
    · intro x _; exact hfl x i
    · intro x _; exact hfl x i
  have hE : (E A B).card = n * A.card := by
    have : (E A B).card = (A ×ˢ (univ : Finset (Fin n))).card := by
      symm
      apply card_bij (fun p _ => (p.1, Function.update p.1 p.2 (!p.1 p.2)))
      · intro p hp
        have hp1 : par p.1 = true := by simpa [A] using hp
        simp only [E, mem_filter, mem_product]
        refine ⟨⟨by simp [A, hp1], by simp [B, par_flip, hp1]⟩, p.2, rfl⟩
      · rintro ⟨x, i⟩ _ ⟨y, j⟩ _ he
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, he⟩ := he
        by_contra hne
        have hij : i ≠ j := fun e => hne (by rw [e])
        have := congrFun he i
        simp [Function.update_of_ne hij] at this
      · rintro ⟨x, y⟩ hp
        simp only [E, mem_filter, mem_product] at hp
        obtain ⟨⟨hx, _⟩, i, hi⟩ := hp
        exact ⟨(x, i), by simp [hx], by simp [hi]⟩
    rw [this, card_product, card_univ, Fintype.card_fin, Nat.mul_comm]
  have hApos : 0 < A.card := by
    apply card_pos.2
    refine ⟨Function.update (fun _ => false) ⟨0, hn⟩ true, ?_⟩
    have h0 : par (fun _ : Fin n => false) = false := by simp [par]
    have := par_flip (fun _ : Fin n => false) ⟨0, hn⟩
    rw [h0] at this
    simpa [A] using this
  have hk := khrapchenko φ A B (fun x hx => by rw [h]; simpa [A] using hx) (fun x hx => by rw [h]; simpa [B] using hx)
  rw [hE, ← hAB] at hk
  have hp2 : 0 < A.card * A.card := Nat.mul_pos hApos hApos
  refine Nat.le_of_mul_le_mul_right ?_ hp2
  calc n ^ 2 * (A.card * A.card) = (n * A.card) ^ 2 := by ring
    _ ≤ _ := hk

end Khrap

/-- Parity on n bits needs n^2 leaves. -/
theorem parity_floor_inline : ∀ (n : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n), (∀ x : Fin n → Bool, φ.eval x = decide (Odd (Finset.univ.filter fun i => x i = true).card)) → n ^ 2 ≤ φ.leaves := by
  intro n φ h
  exact Khrap.parity_floor φ h

#print axioms Khrap.khrapchenko
#print axioms parity_floor_inline

-- End of formula-shrinkage/lean/Khrapchenko.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_f4cebb32
