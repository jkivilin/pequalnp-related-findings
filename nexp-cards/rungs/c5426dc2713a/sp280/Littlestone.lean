import Mathlib

/-
  nexp-cards/rungs/c5426dc2713a/sp280/Littlestone.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_2a4a14c8.
-/

/-!
Card c5426dc2713a. Histories force mistake trees.

`rej w z` : message `w` is rejected on tape `z`.  A history on an index set `I` : rows `w i`,
nonempty blocks `B i` (`i ∈ I`); row `i` passes every tape of every earlier block; block `i`
rejects every row `j ≤ i` on at least half of its tapes.

`Shatters d H` : the rows `H` carry a complete mistake tree of depth `d` (each node is a tape,
both answers stay realisable).  The largest such `d` is the Littlestone dimension of `H`.

`littlestone_of_hist` : a history with at least `3^d` rows shatters to depth `d`.
-/
open Finset

namespace SP280L

variable {W Z : Type*} [DecidableEq W] [DecidableEq Z]
  (rej : W → Z → Prop) [∀ w z, Decidable (rej w z)]

def Shatters : ℕ → Finset W → Prop
  | 0, H => H.Nonempty
  | d+1, H => ∃ z, Shatters d (H.filter (fun w => rej w z)) ∧
      Shatters d (H.filter (fun w => ¬ rej w z))

def HistOn (I : Finset ℕ) (w : ℕ → W) (B : ℕ → Finset Z) : Prop :=
  (∀ i ∈ I, (B i).Nonempty) ∧
  (∀ i ∈ I, ∀ j ∈ I, j < i → ∀ z ∈ B j, ¬ rej (w i) z) ∧
  (∀ i ∈ I, ∀ j ∈ I, j ≤ i → (B i).card ≤ 2 * ((B i).filter (fun z => rej (w j) z)).card)

theorem HistOn.mono {I J : Finset ℕ} {w : ℕ → W} {B : ℕ → Finset Z}
    (h : HistOn rej I w B) (hJ : J ⊆ I) : HistOn rej J w B :=
  ⟨fun i hi => h.1 i (hJ hi), fun i hi j hj => h.2.1 i (hJ hi) j (hJ hj),
    fun i hi j hj => h.2.2 i (hJ hi) j (hJ hj)⟩

/-- An element of `I` with exactly `c` elements of `I` at or below it. -/
theorem quantile (I : Finset ℕ) (c : ℕ) (hc : 2 ≤ c) (hI : c ≤ I.card) :
    ∃ m ∈ I, (I.filter (fun i => i ≤ m)).card = c := by
  have hex : ∃ k, c ≤ (I.filter (fun i => i ≤ k)).card := by
    refine ⟨I.sup id, ?_⟩
    have : I.filter (fun i => i ≤ I.sup id) = I :=
      Finset.filter_true_of_mem fun i hi => Finset.le_sup (f := id) hi
    rw [this]; exact hI
  obtain ⟨m, hm, hmin⟩ : ∃ m, c ≤ (I.filter (fun i => i ≤ m)).card ∧
      ∀ k < m, ¬ c ≤ (I.filter (fun i => i ≤ k)).card :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    have hsub : I.filter (fun i => i ≤ 0) ⊆ {0} := by
      intro i hi
      simp only [Finset.mem_filter] at hi
      simp only [Finset.mem_singleton]
      omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_singleton] at h1
    omega
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hlt : ¬ c ≤ (I.filter (fun i => i ≤ m')).card := hmin m' (by omega)
  have hsub : I.filter (fun i => i ≤ m) ⊆ insert m (I.filter (fun i => i ≤ m')) := by
    intro i hi
    simp only [Finset.mem_filter] at hi
    simp only [Finset.mem_insert, Finset.mem_filter]
    by_cases h : i = m
    · exact Or.inl h
    · exact Or.inr ⟨hi.1, by omega⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hmI : m ∈ I := by
    by_contra hnot
    have hsub2 : I.filter (fun i => i ≤ m) ⊆ I.filter (fun i => i ≤ m') := by
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have : i ≠ m := fun h => hnot (h ▸ hi.1)
      omega
    have := Finset.card_le_card hsub2
    omega
  exact ⟨m, hmI, by omega⟩

/-- Double counting: if every row of `S` is rejected by at least half of the nonempty block
`B` and `S` has `2N` rows, some tape of `B` rejects at least `N` rows of `S`. -/
theorem heavy_tape (S : Finset ℕ) (w : ℕ → W) (Bm : Finset Z) (N : ℕ) (hN : 1 ≤ N)
    (hB : Bm.Nonempty) (hS : S.card = 2 * N)
    (hhalf : ∀ j ∈ S, Bm.card ≤ 2 * (Bm.filter (fun z => rej (w j) z)).card) :
    ∃ z ∈ Bm, N ≤ (S.filter (fun j => rej (w j) z)).card := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ z ∈ Bm, (S.filter (fun j => rej (w j) z)).card
      = ∑ j ∈ S, (Bm.filter (fun z => rej (w j) z)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : ∑ z ∈ Bm, (S.filter (fun j => rej (w j) z)).card < ∑ _z ∈ Bm, N :=
    Finset.sum_lt_sum_of_nonempty hB hcon
  rw [Finset.sum_const, smul_eq_mul] at h1
  have h2 : ∑ _j ∈ S, Bm.card ≤ ∑ j ∈ S, 2 * (Bm.filter (fun z => rej (w j) z)).card :=
    Finset.sum_le_sum hhalf
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hS, ← hsum] at h2
  nlinarith

theorem littlestone_of_hist (w : ℕ → W) (B : ℕ → Finset Z) :
    ∀ (d : ℕ) (I : Finset ℕ), HistOn rej I w B → 3 ^ d ≤ I.card →
      Shatters rej d (I.image w) := by
  intro d
  induction d with
  | zero =>
    intro I _ hI
    have : 0 < I.card := by simpa using hI
    exact (Finset.card_pos.mp this).image w
  | succ d ih =>
    intro I hH hI
    have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by ring
    obtain ⟨m, hmI, hlow⟩ := quantile I (2 * 3 ^ d) (by omega) (by omega)
    have hlowsub : I.filter (fun i => i ≤ m) ⊆ I := Finset.filter_subset _ _
    obtain ⟨z, hzB, hz⟩ := heavy_tape rej (I.filter (fun i => i ≤ m)) w (B m) (3 ^ d) h3
      (hH.1 m hmI) hlow
      (fun j hj => by
        have hj' := Finset.mem_filter.mp hj
        exact hH.2.2 m hmI j hj'.1 hj'.2)
    refine ⟨z, ?_, ?_⟩
    · rw [Finset.filter_image]
      refine ih _ (hH.mono rej (Finset.filter_subset _ _)) (hz.trans (Finset.card_le_card ?_))
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hlowsub hj'.1, hj'.2⟩
    · rw [Finset.filter_image]
      refine ih _ (hH.mono rej (Finset.filter_subset _ _)) ?_
      have hhigh : I.filter (fun i => ¬ i ≤ m) ⊆ I.filter (fun i => ¬ rej (w i) z) := by
        intro i hi
        have hi' := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hi'.1, hH.2.1 i hi'.1 m hmI (by omega) z hzB⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := I) (fun i => i ≤ m)
      have hc := Finset.card_le_card hhigh
      rw [hpow] at hI
      rw [hlow] at hsplit
      omega

end SP280L

#print axioms SP280L.littlestone_of_hist

-- End of nexp-cards/rungs/c5426dc2713a/sp280/Littlestone.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_2a4a14c8
