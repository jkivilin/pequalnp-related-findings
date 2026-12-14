import SP301.Circuit

/-!
# Hub task 224a65da24ba, part 2: inputs and outputs in the statement's format; linear and bilinear blocks
-/

namespace SP301

/-- The bit list of a vector, as in the statement. -/
def Bl {n : ℕ} (v : Fin n → ZMod 2) : List Bool := (List.finRange n).map fun i => decide (v i = 1)

theorem Bl_length {n : ℕ} (v : Fin n → ZMod 2) : (Bl v).length = n := by simp [Bl]

theorem Bl_getD {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) : (Bl v).getD i false = decide (v i = 1) := by
  simp [Bl, List.getD_eq_getElem?_getD]

theorem zr_at (w : List Bool) (idx : ℕ) (h : idx < w.length) :
    zr w (w.length - 1 - idx) = if w.getD idx false then 1 else 0 := by
  unfold zr
  rw [← getD_rg w (w.length - 1 - idx) (by omega)]
  have : w.length - 1 - (w.length - 1 - idx) = idx := by omega
  rw [this]

theorem zr_Bl {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) : zr (Bl v) (n - 1 - i) = v i := by
  have h := zr_at (Bl v) i (by rw [Bl_length]; exact i.isLt)
  rw [Bl_length, Bl_getD] at h
  rw [h]
  simp only [decide_eq_true_eq]
  exact zmod2_ite _

theorem zr_eq_one (w : List Bool) (a : ℕ) : zr w a = 1 ↔ rg w a = true := by
  unfold zr
  cases rg w a <;> simp

/-- **Output at the head of the list.** -/
theorem Cz.head {n N : ℕ} {F : (Fin n → ZMod 2) → (Unit → ZMod 2)} (h : Cz (Fin n) Unit N F) :
    ∃ c : List Gt, c.length ≤ N + 1 ∧
      ∀ y : Fin n → ZMod 2, ((R (Bl y) c).headD false = true ↔ F y () = 1) := by
  obtain ⟨c, o, hc, ho, hv⟩ := h n (fun i => n - 1 - i) (fun i => by have := i.isLt; omega)
  refine ⟨c ++ [((fun a _ => a), n + c.length - 1 - o (), 0)], by rw [List.length_append]; simp; omega, ?_⟩
  intro y
  have hlen : (R (Bl y) c).length = n + c.length := by rw [R_length, Bl_length]
  rw [R_append, R_cons, R_nil, List.headD_cons]
  have h1 := getD_rg (R (Bl y) c) (o ()) (by rw [hlen]; exact ho ())
  rw [hlen] at h1
  rw [h1, ← zr_eq_one, hv (Bl y) (Bl_length y) ()]
  have : (fun i : Fin n => zr (Bl y) (n - 1 - i)) = y := funext (zr_Bl y)
  rw [this]

/-- **Outputs at absolute positions, inputs in three blocks**, as in the statement's condition on `L`. -/
theorem Cz.three {k r N : ℕ} {F : ((Fin k ⊕ Fin k) ⊕ Fin k → ZMod 2) → (Fin r → ZMod 2)}
    (h : Cz ((Fin k ⊕ Fin k) ⊕ Fin k) (Fin r) N F) :
    ∃ c : List Gt, c.length ≤ N ∧ ∃ w : Fin r → ℕ, ∀ (a b d : Fin k → ZMod 2) (j : Fin r),
      decide (F (Sum.elim (Sum.elim a b) d) j = 1) = (R (Bl a ++ Bl b ++ Bl d) c).getD (w j) false := by
  obtain ⟨c, o, hc, ho, hv⟩ := h (3 * k)
    (Sum.elim (Sum.elim (fun i => 3 * k - 1 - i) (fun i => 3 * k - 1 - (k + i))) (fun i => 3 * k - 1 - (2 * k + i)))
    (by
      rintro ((i | i) | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> have := i.isLt <;> omega)
  refine ⟨c, hc, fun j => 3 * k + c.length - 1 - o j, ?_⟩
  intro a b d j
  have hl0 : (Bl a ++ Bl b ++ Bl d).length = 3 * k := by simp [Bl_length]; omega
  have hlen : (R (Bl a ++ Bl b ++ Bl d) c).length = 3 * k + c.length := by rw [R_length, hl0]
  have h1 := getD_rg (R (Bl a ++ Bl b ++ Bl d) c) (o j) (by rw [hlen]; exact ho j)
  rw [hlen] at h1
  rw [h1]
  have h2 := hv (Bl a ++ Bl b ++ Bl d) hl0 j
  have hin : (fun i => zr (Bl a ++ Bl b ++ Bl d)
      (Sum.elim (Sum.elim (fun i : Fin k => 3 * k - 1 - (i : ℕ)) (fun i : Fin k => 3 * k - 1 - (k + i)))
        (fun i : Fin k => 3 * k - 1 - (2 * k + i)) i)) = Sum.elim (Sum.elim a b) d := by
    funext i
    rcases i with (i | i) | i
    · simp only [Sum.elim_inl]
      have h3 := zr_at (Bl a ++ Bl b ++ Bl d) i (by rw [hl0]; have := i.isLt; omega)
      rw [hl0] at h3
      rw [h3, List.append_assoc, List.getD_append _ _ _ _ (by rw [Bl_length]; exact i.isLt), Bl_getD]
      simp only [decide_eq_true_eq]
      exact zmod2_ite _
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have h3 := zr_at (Bl a ++ Bl b ++ Bl d) (k + i) (by rw [hl0]; have := i.isLt; omega)
      rw [hl0] at h3
      rw [h3, List.append_assoc, List.getD_append_right _ _ _ _ (by rw [Bl_length]; omega), Bl_length,
        List.getD_append _ _ _ _ (by rw [Bl_length]; have := i.isLt; omega)]
      have : k + (i : ℕ) - k = i := by omega
      rw [this, Bl_getD]
      simp only [decide_eq_true_eq]
      exact zmod2_ite _
    · simp only [Sum.elim_inr]
      have h3 := zr_at (Bl a ++ Bl b ++ Bl d) (2 * k + i) (by rw [hl0]; have := i.isLt; omega)
      rw [hl0] at h3
      rw [h3, List.getD_append_right _ _ _ _ (by simp [Bl_length]; omega)]
      have : 2 * k + (i : ℕ) - (Bl a ++ Bl b).length = i := by simp [Bl_length]; omega
      rw [this, Bl_getD]
      simp only [decide_eq_true_eq]
      exact zmod2_ite _
  rw [hin] at h2
  rw [← h2]
  unfold zr
  cases rg (R (Bl a ++ Bl b ++ Bl d) c) (o j) <;> simp

variable {α β : Type}

/-- **Any additive map on coordinates**: at most `|β| (|α| + 1)` gates. -/
theorem Cz.linear [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β]
    (T : (α → ZMod 2) →+ (β → ZMod 2)) :
    Cz α β (Fintype.card β * (Fintype.card α + 1)) (fun x => T x) := by
  have h := Cz.rows (α := α) (β := β) (fun j => Finset.univ.filter fun i => T (Pi.single i 1) j = 1)
  have hcost : ∑ j : β, ((Finset.univ.filter fun i : α => T (Pi.single i 1) j = 1).card + 1) ≤
      Fintype.card β * (Fintype.card α + 1) := by
    calc ∑ j : β, ((Finset.univ.filter fun i : α => T (Pi.single i 1) j = 1).card + 1)
        ≤ ∑ _j : β, (Fintype.card α + 1) := Finset.sum_le_sum fun j _ => by
          have := Finset.card_filter_le (Finset.univ : Finset α) (fun i => T (Pi.single i 1) j = 1)
          rw [Finset.card_univ] at this; omega
      _ = Fintype.card β * (Fintype.card α + 1) := by simp
  refine (h.mono hcost).congr (fun x j => ?_)
  have hx : x = ∑ i, (if x i = 1 then (Pi.single i 1 : α → ZMod 2) else 0) := by
    funext a
    rw [Finset.sum_apply]
    have : ∀ i, (if x i = 1 then (Pi.single i 1 : α → ZMod 2) else 0) a = if i = a then x a else 0 := by
      intro i
      by_cases hia : i = a
      · subst hia
        have := zmod2_ite (x i)
        by_cases h1 : x i = 1 <;> simp [h1] at this ⊢
        exact this
      · by_cases h1 : x i = 1 <;> simp [h1, hia, Pi.single_apply, Ne.symm hia]
    simp_rw [this]
    simp
  conv_rhs => rw [hx, map_sum, Finset.sum_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h01 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  by_cases h1 : x i = 1
  · rw [if_pos h1]
    rcases h01 (T (Pi.single i 1) j) with h | h
    · rw [if_neg (by rw [h]; decide), h]
    · rw [if_pos h, h1, h]
  · rw [if_neg h1, map_zero]
    have hx0 : x i = 0 := (h01 (x i)).resolve_right h1
    simp [hx0]

/-- **A bilinear form on two blocks**: at most `2 |α| |β| + 1` gates. -/
theorem Cz.bilin [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (a : α → β → ZMod 2) :
    Cz (α ⊕ β) Unit (2 * (Fintype.card α * Fintype.card β) + 1)
      (fun x _ => ∑ i, ∑ j, a i j * (x (Sum.inl i) * x (Sum.inr j))) := by
  have h1 := Cz.prods (α := α) (β := β)
  have h2 := Cz.sum (α := α × β) (Finset.univ.filter fun p : α × β => a p.1 p.2 = 1)
  have h3 := h1.comp h2
  have hc : (Finset.univ.filter fun p : α × β => a p.1 p.2 = 1).card ≤ Fintype.card α * Fintype.card β := by
    have := Finset.card_filter_le (Finset.univ : Finset (α × β)) (fun p => a p.1 p.2 = 1)
    rwa [Finset.card_univ, Fintype.card_prod] at this
  refine (h3.mono (by omega)).congr (fun x _ => ?_)
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h01 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  rcases h01 (a i j) with h | h
  · rw [if_neg (by rw [h]; decide), h, zero_mul]
  · rw [if_pos h, h, one_mul]

end SP301

#print axioms SP301.Cz.head
#print axioms SP301.Cz.three
#print axioms SP301.Cz.linear
#print axioms SP301.Cz.bilin
