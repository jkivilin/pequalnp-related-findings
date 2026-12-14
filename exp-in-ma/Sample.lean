import Mathlib

/-
  exp-in-ma/Sample.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_e1151d99.
-/

/-!
# Random field elements from random bits: the counting

Mathlib only. For cut 3: the verifier reads `k` random bits as a number and reduces it modulo
`p`. `pre_card` bounds the number of tuples whose images fall in a set by the size of the set
times the largest fiber to the power of the tuple length; `mod_fiber` bounds the fibers of
reduction modulo `p`; `succ_pow_le` is the estimate `(q+1)^m ≤ 2 q^m` for `q ≥ 2m` that
turns the fiber bound into a constant factor.
-/

namespace SP83

/-- Tuples whose coordinatewise images lie in `Acc` are at most `|Acc| F^m`, when every fiber
of `f` has at most `F` elements. -/
theorem pre_card {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B] (f : A → B) (F m : ℕ)
    (hF : ∀ b, (Finset.univ.filter (fun a => f a = b)).card ≤ F) (Acc : Finset (Fin m → B)) :
    (Finset.univ.filter (fun a : Fin m → A => (fun i => f (a i)) ∈ Acc)).card
      ≤ Acc.card * F ^ m := by
  have hsub : Finset.univ.filter (fun a : Fin m → A => (fun i => f (a i)) ∈ Acc) ⊆
      Acc.biUnion (fun v => Fintype.piFinset (fun i => Finset.univ.filter (fun a => f a = v i))) := by
    intro a ha
    have hmem := (Finset.mem_filter.mp ha).2
    refine Finset.mem_biUnion.mpr ⟨_, hmem, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (F ^ m) (fun v _ => ?_)).trans (by rw [smul_eq_mul])
  rw [Fintype.card_piFinset]
  calc ∏ i : Fin m, (Finset.univ.filter (fun a => f a = v i)).card
      ≤ ∏ _i : Fin m, F := Finset.prod_le_prod (fun i _ => hF (v i))
    _ = F ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A residue class modulo `p` has at most `N / p + 1` members below `N`. -/
theorem mod_fiber (N p c : ℕ) :
    ((Finset.range N).filter (fun b => b % p = c)).card ≤ N / p + 1 := by
  have h := Finset.card_le_card_of_injOn (s := (Finset.range N).filter (fun b => b % p = c))
    (t := Finset.range (N / p + 1)) (fun b => b / p)
    (fun b hb => by
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right hb'.le))))
    (fun a ha b hb hab => by
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      have e1 := Nat.div_add_mod a p
      have e2 := Nat.div_add_mod b p
      simp only [] at hab
      rw [hab, ha'] at e1
      rw [hb'] at e2
      omega)
  rw [Finset.card_range] at h
  exact h

/-- Bernoulli's inequality in the form used here. -/
theorem bernoulli_nat (q : ℕ) : ∀ m, m ≤ q + 1 → (q + 1) ^ m * (q + 1 - m) ≤ q ^ m * (q + 1) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    obtain ⟨r, hr⟩ : ∃ r, q + 1 - (m + 1) = r := ⟨_, rfl⟩
    have hr' : q + 1 - m = r + 1 := by omega
    have hq : q = r + m := by omega
    rw [hr] 
    rw [hr'] at h
    have h2 : (q + 1) * r ≤ q * (r + 1) := by
      rw [hq]; nlinarith
    calc (q + 1) ^ (m + 1) * r = (q + 1) ^ m * ((q + 1) * r) := by ring
      _ ≤ (q + 1) ^ m * (q * (r + 1)) := Nat.mul_le_mul_left _ h2
      _ = (q + 1) ^ m * (r + 1) * q := by ring
      _ ≤ q ^ m * (q + 1) * q := Nat.mul_le_mul_right _ h
      _ = q ^ (m + 1) * (q + 1) := by ring

/-- For `q ≥ 2m`: `(q+1)^m ≤ 2 q^m`. -/
theorem succ_pow_le (q m : ℕ) (h : 2 * m ≤ q) : (q + 1) ^ m ≤ 2 * q ^ m := by
  have hb := bernoulli_nat q m (by omega)
  have h1 : q + 1 ≤ 2 * (q + 1 - m) := by omega
  have h2 : (q + 1) ^ m * (q + 1) ≤ 2 * q ^ m * (q + 1) := by
    calc (q + 1) ^ m * (q + 1) ≤ (q + 1) ^ m * (2 * (q + 1 - m)) := Nat.mul_le_mul_left _ h1
      _ = 2 * ((q + 1) ^ m * (q + 1 - m)) := by ring
      _ ≤ 2 * (q ^ m * (q + 1)) := Nat.mul_le_mul_left _ hb
      _ = 2 * q ^ m * (q + 1) := by ring
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

end SP83

#print axioms SP83.pre_card
#print axioms SP83.mod_fiber
#print axioms SP83.succ_pow_le

-- End of exp-in-ma/Sample.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_e1151d99
