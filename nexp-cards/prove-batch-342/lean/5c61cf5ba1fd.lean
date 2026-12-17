import Mathlib

/-- Task og-5c61cf5ba1fd: the statement is copied from the task. -/
theorem X :
∀ n q : ℕ, let w := fun x : Fin n → Bool => (Finset.univ.filter (fun t => x t = true)).card; ∀ x y : Fin n → Bool, q^(2*n - (w x + w y)) = q^(n-w x) * q^(n-w y)
 := by
  intro n q w x y
  have hw : ∀ z : Fin n → Bool, w z ≤ n := by
    intro z
    have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun t => z t = true)
    simpa [w] using this
  have hx := hw x
  have hy := hw y
  rw [← pow_add]
  congr 1
  omega

