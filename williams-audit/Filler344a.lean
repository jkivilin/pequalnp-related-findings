/-- Hub task 344a982944b9 (judged proved, concluded `dead` as filler; on the backed split of 02c28f1fae36). -/
theorem filler_344a982944b9 :
    ∀ (Q : ℕ → ℕ → ℕ → Prop), (∃ (m : ℕ), ¬ (∀ (d c : ℕ), Q m d c)) → ¬ (∀ m d c : ℕ, Q m d c) :=
  fun _ ⟨m, h⟩ H => h (H m)

#print axioms filler_344a982944b9
