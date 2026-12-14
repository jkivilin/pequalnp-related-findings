import Mathlib

/-
  nexp-cards/rungs/c635b83bd49b/sp280/Fallback.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_9a38b34e.
-/

/-!
Card c635b83bd49b. Abstract form of the closure step.

At each length `n` a machine either accepts the YES input (`Y n`) or not, and
either accepts the NO input (`N n`) or not.  A Q0 machine is sound: `N n → Y n`.
A separator `S` is a set of lengths accepted on both inputs by a second test.
-/
namespace SP280

/-- A separator that contains every length where the YES input is not accepted, and
misses infinitely many predicting lengths, turns a Q0 machine into a Q machine. -/
theorem fallback (Y N S : ℕ → Prop)
    (cover : ∀ n, ¬ Y n → S n)
    (good : ∀ k, ∃ n ≥ k, Y n ∧ ¬ N n ∧ ¬ S n) :
    (∀ n, Y n ∨ S n) ∧ (∀ k, ∃ n ≥ k, ¬ (N n ∨ S n)) := by
  refine ⟨fun n => ?_, fun k => ?_⟩
  · by_cases h : Y n
    · exact Or.inl h
    · exact Or.inr (cover n h)
  · obtain ⟨n, hn, _, hN, hS⟩ := good k
    exact ⟨n, hn, fun h => h.elim hN hS⟩

/-- Conversely a Q machine is its own Q0 machine, and the set `S` of lengths that are
small or where the NO input is accepted (a nondeterministic condition) is such a separator:
outside `S` the machine predicts, and `S` misses infinitely many lengths. -/
theorem fallback_conv (Y N : ℕ → Prop) (n0 : ℕ) (hY : ∀ n ≥ n0, Y n)
    (hN : ∀ k, ∃ n ≥ k, ¬ N n) :
    (∀ n, ¬ (n < n0 ∨ N n) → (Y n ∧ ¬ N n)) ∧ (∀ k, ∃ n ≥ k, ¬ (n < n0 ∨ N n)) := by
  refine ⟨fun n h => ?_, fun k => ?_⟩
  · push_neg at h
    exact ⟨hY n h.1, h.2⟩
  · obtain ⟨n, hn, hNn⟩ := hN (max k n0)
    refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
    rintro (h | h)
    · exact absurd (le_trans (le_max_right _ _) hn) (not_le.mpr h)
    · exact hNn h

/-- The mask normal form accepts the zero tape as soon as the row accepts one tape:
take that tape as a mask. -/
theorem mask_passes_zero {G : Type*} [AddGroup G] (acc : G → Prop) (r0 : G) (h : acc r0) :
    ∃ a : G, acc (0 + a) := ⟨r0, by simpa using h⟩

/-- A machine with an always-available branch whose tape list is one fixed tape accepts the
NO input whenever some NO message passes that tape. -/
theorem both_bits_accepts_no {M T : Type*} (pass : M → T → Prop) (t0 : T)
    (other : Prop) (h : ∃ y, pass y t0) :
    (∃ y, pass y t0) ∨ other := Or.inl h

end SP280

#print axioms SP280.fallback
#print axioms SP280.fallback_conv
#print axioms SP280.mask_passes_zero

-- End of nexp-cards/rungs/c635b83bd49b/sp280/Fallback.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_9a38b34e
