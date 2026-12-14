import Mathlib

/-
  nexp-cards/cc6b15be2a776.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_3c7d6a2d.
-/

/-- Card c6b15be2a776, the author's statement: for a surjective linear evaluation `E` and a balanced bit map `L`,
every masked bit pattern at `j` sites has exactly `|F|^k / 2^j` coefficient vectors. -/
theorem X : ∀ (F : Type) [Field F] [Fintype F] (k j : ℕ) (_hj : j ≤ k)
  (E : (Fin k → F) →ₗ[F] (Fin j → F)), Function.Surjective E →
  ∀ (L : F → Bool), (∀ b, (Finset.univ.filter fun x => L x = b).card * 2 = Fintype.card F) →
  ∀ a y : Fin j → Bool,
    (Finset.univ.filter fun u : Fin k → F =>
      ∀ i, Bool.xor (L (E u i)) (a i) = y i).card * 2^j = Fintype.card F ^ k := by
  intro F _ _ k j _ E hE L hL a y
  classical
  -- all fibres of E have the same size
  have hfib : ∀ v : Fin j → F, (Finset.univ.filter fun u : Fin k → F => E u = v).card
      = (Finset.univ.filter fun u : Fin k → F => E u = 0).card := by
    intro v
    obtain ⟨u0, hu0⟩ := hE v
    refine Finset.card_bij' (fun u _ => u - u0) (fun u _ => u + u0) (hi := ?_) (hj := ?_) (left_inv := ?_)
      (right_inv := ?_)
    · intro u hu
      have h1 : E u = v := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_sub, h1, hu0, sub_self]⟩
    · intro u hu
      have h1 : E u = 0 := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, h1, hu0, zero_add]⟩
    · intro u _; simp
    · intro u _; simp
  have htot : (Finset.univ.filter fun u : Fin k → F => E u = 0).card * Fintype.card F ^ j
      = Fintype.card F ^ k := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k → F)))
      (t := (Finset.univ : Finset (Fin j → F))) (f := fun u => E u) (fun u _ => Finset.mem_univ _)
    rw [Finset.sum_congr rfl (fun v _ => hfib v), Finset.sum_const, Finset.card_univ, Finset.card_univ,
      smul_eq_mul] at h1
    simp only [Fintype.card_fun, Fintype.card_fin] at h1
    rw [h1]; ring
  -- the good value tuples
  have hb : ∀ i, (Finset.univ.filter fun x : F => Bool.xor (L x) (a i) = y i).card * 2 = Fintype.card F := by
    intro i
    rw [← hL (Bool.xor (a i) (y i))]
    congr 2
    apply Finset.filter_congr
    intro x _
    cases L x <;> cases a i <;> cases y i <;> simp
  have hgood : (Finset.univ.filter fun v : Fin j → F => ∀ i, Bool.xor (L (v i)) (a i) = y i).card * 2 ^ j
      = Fintype.card F ^ j := by
    have hset : (Finset.univ.filter fun v : Fin j → F => ∀ i, Bool.xor (L (v i)) (a i) = y i)
        = Fintype.piFinset (fun i => Finset.univ.filter fun x : F => Bool.xor (L x) (a i) = y i) := by
      ext v; simp [Fintype.mem_piFinset]
    rw [hset, Fintype.card_piFinset]
    calc (∏ i : Fin j, (Finset.univ.filter fun x : F => Bool.xor (L x) (a i) = y i).card) * 2 ^ j
        = ∏ i : Fin j, ((Finset.univ.filter fun x : F => Bool.xor (L x) (a i) = y i).card * 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∏ _i : Fin j, Fintype.card F := Finset.prod_congr rfl (fun i _ => hb i)
      _ = Fintype.card F ^ j := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcount : (Finset.univ.filter fun u : Fin k → F => ∀ i, Bool.xor (L (E u i)) (a i) = y i).card
      = (Finset.univ.filter fun v : Fin j → F => ∀ i, Bool.xor (L (v i)) (a i) = y i).card
        * (Finset.univ.filter fun u : Fin k → F => E u = 0).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun u : Fin k → F => ∀ i, Bool.xor (L (E u i)) (a i) = y i)
      (t := Finset.univ.filter fun v : Fin j → F => ∀ i, Bool.xor (L (v i)) (a i) = y i)
      (f := fun u => E u)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
    rw [h1]
    have h2 : ∀ v ∈ Finset.univ.filter fun v : Fin j → F => ∀ i, Bool.xor (L (v i)) (a i) = y i,
        ((Finset.univ.filter fun u : Fin k → F => ∀ i, Bool.xor (L (E u i)) (a i) = y i).filter
          fun u => E u = v).card = (Finset.univ.filter fun u : Fin k → F => E u = 0).card := by
      intro v hv
      rw [← hfib v]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; refine ⟨?_, h⟩; rw [h]; exact (Finset.mem_filter.mp hv).2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  rw [hcount, ← htot, ← hgood]; ring

#print axioms X

-- End of nexp-cards/cc6b15be2a776.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_3c7d6a2d
