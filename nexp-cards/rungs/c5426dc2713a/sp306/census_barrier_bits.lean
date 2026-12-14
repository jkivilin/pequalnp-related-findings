import Mathlib

/-
  nexp-cards/rungs/c5426dc2713a/sp306/census_barrier_bits.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_0fc89cee.
-/

/-!
# A census cannot be compressed in the query model

The oracle is a finite set `S` of pairs (index, free part). `Acc a p S` is any acceptance predicate, for an advice
value `a` and an input `p`, that has certificates of size at most `Q`: whenever it accepts there are at most `Q`
pairs such that every oracle agreeing with `S` on them is accepted too. This is what a nondeterministic machine
with at most `Q` oracle questions per computation provides.

The language is "bit `p` of the code of the largest index present in `S`", for a code in which any two of the
first `T` indices `i ≠ i'` have a position `p < m` with bit 1 for `i` and bit 0 for `i'`. The largest index is
found by adaptive existential questions ("is there an element with index at least `v`"), but `census_barrier`
shows that no family of fewer than `T` advice values decides the language on all oracles with indices below `T`,
once the free parts outnumber `|advice| * T * m * Q`.

`census_barrier_top`: the code "`p` is the index itself" (`m = T`).
`census_barrier_bits`: the code "binary numeral of the index followed by its complement" (`T = 2^d`, `m = 2d`):
fewer than `2^d` advice values do not suffice for a language on `2d` inputs.
-/

namespace SP306

open Classical

variable {α Φ : Type}

/-- The chain oracle: the pairs `(k, f k)` for `k ≤ i`. -/
noncomputable def Sset (f : ℕ → Φ) (i : ℕ) : Finset (ℕ × Φ) := (Finset.range (i + 1)).image fun k => (k, f k)

theorem mem_Sset (f : ℕ → Φ) (i : ℕ) (w : ℕ × Φ) : w ∈ Sset f i ↔ w.1 ≤ i ∧ w.2 = f w.1 := by
  unfold Sset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨by have := Finset.mem_range.mp hk; omega, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨w.1, Finset.mem_range.mpr (by omega), Prod.ext rfl h2.symm⟩

theorem Sset_update (f : ℕ → Φ) (j : ℕ) (φ : Φ) (i : ℕ) (h : i < j) : Sset (Function.update f j φ) i = Sset f i := by
  ext w
  rw [mem_Sset, mem_Sset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2, Function.update_of_ne (by omega)]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2, Function.update_of_ne (by omega)]⟩

/-- Bit `p` of the code of the largest index present in `S`. -/
def TopBit (code : ℕ → ℕ → Prop) (S : Finset (ℕ × Φ)) (p : ℕ) : Prop :=
  ∃ w ∈ S, (∀ w' ∈ S, w'.1 ≤ w.1) ∧ code w.1 p

theorem topBit_Sset (code : ℕ → ℕ → Prop) (f : ℕ → Φ) (i p : ℕ) : TopBit code (Sset f i) p ↔ code i p := by
  constructor
  · rintro ⟨w, hw, hmax, hc⟩
    have h1 := ((mem_Sset f i w).mp hw).1
    have h2 := hmax (i, f i) ((mem_Sset f i _).mpr ⟨le_refl _, rfl⟩)
    have : w.1 = i := le_antisymm h1 h2
    rw [← this]; exact hc
  · intro hc
    exact ⟨(i, f i), (mem_Sset f i _).mpr ⟨le_refl _, rfl⟩, fun w' hw' => ((mem_Sset f i w').mp hw').1, hc⟩

/-- **The census barrier.** With fewer than `T` advice values and more than `|advice| * T * m * Q` free parts
there is a chain oracle on which every advice value is wrong at some input below `m`. -/
theorem census_barrier [Fintype α] [Fintype Φ] (T m Q : ℕ) (code : ℕ → ℕ → Prop)
    (hcode : ∀ i i' : ℕ, i < T → i' < T → i ≠ i' → ∃ p, p < m ∧ code i p ∧ ¬ code i' p)
    (hT : Fintype.card α < T)
    (hΦ : Fintype.card α * T * m * Q < Fintype.card Φ)
    (Acc : α → ℕ → Finset (ℕ × Φ) → Prop)
    (hcert : ∀ a p S, Acc a p S → ∃ C : Finset (ℕ × Φ), C.card ≤ Q ∧
      ∀ S' : Finset (ℕ × Φ), (∀ w ∈ C, (w ∈ S' ↔ w ∈ S)) → Acc a p S') :
    ∃ S : Finset (ℕ × Φ), S.Nonempty ∧ (∀ w ∈ S, ∀ w' ∈ S, w.1 = w'.1 → w = w') ∧ (∀ w ∈ S, w.1 < T) ∧
      ∀ a, ∃ p, p < m ∧ ¬(Acc a p S ↔ TopBit code S p) := by
  -- chosen certificates
  have hc : ∀ a p S, ∃ C : Finset (ℕ × Φ), C.card ≤ Q ∧
      (Acc a p S → ∀ S' : Finset (ℕ × Φ), (∀ w ∈ C, (w ∈ S' ↔ w ∈ S)) → Acc a p S') := by
    intro a p S
    by_cases h : Acc a p S
    · obtain ⟨C, h1, h2⟩ := hcert a p S h
      exact ⟨C, h1, fun _ => h2⟩
    · exact ⟨∅, by simp, fun h' => absurd h' h⟩
  choose cert cert_card cert_spec using hc
  have hΦpos : 0 < Fintype.card Φ := by omega
  obtain ⟨φ0⟩ : Nonempty Φ := Fintype.card_pos_iff.mp hΦpos
  -- the free parts, chosen greedily
  have ex : ∀ j : ℕ, j ≤ T → ∃ f : ℕ → Φ, ∀ i i' : ℕ, i < i' → i' < j → ∀ a : α, ∀ p : ℕ, p < m →
      (i', f i') ∉ cert a p (Sset f i) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨fun _ => φ0, fun i i' _ h => absurd h (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨f, hf⟩ := ih (by omega)
      let B : Finset Φ := Finset.univ.biUnion fun a : α =>
        (Finset.range j).biUnion fun i => (Finset.range m).biUnion fun p => (cert a p (Sset f i)).image Prod.snd
      have hB : B.card ≤ Fintype.card α * T * m * Q := by
        calc B.card ≤ ∑ a : α, ((Finset.range j).biUnion fun i => (Finset.range m).biUnion fun p =>
                (cert a p (Sset f i)).image Prod.snd).card := Finset.card_biUnion_le
          _ ≤ ∑ _a : α, j * (m * Q) := Finset.sum_le_sum fun a _ => by
              calc ((Finset.range j).biUnion fun i => (Finset.range m).biUnion fun p =>
                    (cert a p (Sset f i)).image Prod.snd).card
                  ≤ ∑ i ∈ Finset.range j, ((Finset.range m).biUnion fun p =>
                      (cert a p (Sset f i)).image Prod.snd).card := Finset.card_biUnion_le
                _ ≤ ∑ _i ∈ Finset.range j, m * Q := Finset.sum_le_sum fun i _ => by
                    calc ((Finset.range m).biUnion fun p => (cert a p (Sset f i)).image Prod.snd).card
                        ≤ ∑ p ∈ Finset.range m, ((cert a p (Sset f i)).image Prod.snd).card :=
                          Finset.card_biUnion_le
                      _ ≤ ∑ _p ∈ Finset.range m, Q := Finset.sum_le_sum fun p _ =>
                          Finset.card_image_le.trans (cert_card a p _)
                      _ = m * Q := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
                _ = j * (m * Q) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ = Fintype.card α * (j * (m * Q)) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ ≤ Fintype.card α * T * m * Q := by
              rw [mul_assoc, mul_assoc]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := B) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
      refine ⟨Function.update f j φ, ?_⟩
      intro i i' hii' hi' a p hp
      rw [Sset_update f j φ i (by omega)]
      by_cases hij : i' = j
      · subst hij
        rw [Function.update_self]
        intro hmem
        apply hφ
        refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_range.mpr hii', Finset.mem_biUnion.mpr
            ⟨p, Finset.mem_range.mpr hp, Finset.mem_image.mpr ⟨_, hmem, rfl⟩⟩⟩⟩
      · rw [Function.update_of_ne hij]
        exact hf i i' hii' (by omega) a p hp
  obtain ⟨f, hf⟩ := ex T le_rfl
  -- an advice value is right on at most one level
  have once : ∀ a : α, ∀ i i' : ℕ, i < i' → i' < T →
      (∀ p, p < m → (Acc a p (Sset f i) ↔ TopBit code (Sset f i) p)) →
      (∀ p, p < m → (Acc a p (Sset f i') ↔ TopBit code (Sset f i') p)) → False := by
    intro a i i' hii' hi' h1 h2
    obtain ⟨p, hp, hc1, hc2⟩ := hcode i i' (by omega) hi' (by omega)
    have hacc : Acc a p (Sset f i) := (h1 p hp).mpr ((topBit_Sset code f i p).mpr hc1)
    have hacc' : Acc a p (Sset f i') := by
      refine cert_spec a p (Sset f i) hacc (Sset f i') ?_
      intro w hw
      rw [mem_Sset, mem_Sset]
      constructor
      · rintro ⟨hw1, hw2⟩
        refine ⟨?_, hw2⟩
        by_contra hgt
        have hmem : (w.1, f w.1) ∈ cert a p (Sset f i) := by
          have : w = (w.1, f w.1) := Prod.ext rfl hw2
          rw [← this]; exact hw
        exact hf i w.1 (by omega) (by omega) a p hp hmem
      · rintro ⟨hw1, hw2⟩
        exact ⟨by omega, hw2⟩
    exact hc2 ((topBit_Sset code f i' p).mp ((h2 p hp).mp hacc'))
  -- pigeonhole over the levels
  have lvl : ∃ i, i < T ∧ ∀ a : α, ¬ ∀ p, p < m → (Acc a p (Sset f i) ↔ TopBit code (Sset f i) p) := by
    by_contra hno
    push Not at hno
    choose g hg using hno
    let G : Fin T → α := fun i => g i.1 i.2
    have hinj : Function.Injective G := by
      intro i i' h
      by_contra hne
      have hne' : i.1 ≠ i'.1 := fun h' => hne (Fin.ext h')
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
      · exact once (G i) i.1 i'.1 hlt i'.2 (hg i.1 i.2) (by rw [h]; exact hg i'.1 i'.2)
      · exact once (G i') i'.1 i.1 hlt i.2 (hg i'.1 i'.2) (by rw [← h]; exact hg i.1 i.2)
    have := Fintype.card_le_of_injective G hinj
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨i, hi, hbad⟩ := lvl
  refine ⟨Sset f i, ⟨(i, f i), (mem_Sset f i _).mpr ⟨le_refl _, rfl⟩⟩, ?_, ?_, ?_⟩
  · intro w hw w' hw' h
    have e1 := ((mem_Sset f i w).mp hw).2
    have e2 := ((mem_Sset f i w').mp hw').2
    exact Prod.ext h (by rw [e1, e2, h])
  · intro w hw
    have := ((mem_Sset f i w).mp hw).1
    omega
  · intro a
    by_contra hno
    apply hbad a
    intro p hp
    by_contra hne
    exact hno ⟨p, hp, hne⟩

/-- The language "`p` is the largest index present": fewer than `T` advice values fail on `T` inputs. -/
theorem census_barrier_top [Fintype α] [Fintype Φ] (T Q : ℕ) (hT : Fintype.card α < T)
    (hΦ : Fintype.card α * T * T * Q < Fintype.card Φ)
    (Acc : α → ℕ → Finset (ℕ × Φ) → Prop)
    (hcert : ∀ a p S, Acc a p S → ∃ C : Finset (ℕ × Φ), C.card ≤ Q ∧
      ∀ S' : Finset (ℕ × Φ), (∀ w ∈ C, (w ∈ S' ↔ w ∈ S)) → Acc a p S') :
    ∃ S : Finset (ℕ × Φ), S.Nonempty ∧ (∀ w ∈ S, w.1 < T) ∧
      ∀ a, ∃ p, p < T ∧ ¬(Acc a p S ↔ ((∃ w ∈ S, w.1 = p) ∧ ∀ w ∈ S, w.1 ≤ p)) := by
  obtain ⟨S, hne, -, hlt, hbad⟩ := census_barrier T T Q (fun i p => i = p)
    (fun i i' hi _ hii' => ⟨i, hi, rfl, fun h => hii' h.symm⟩) hT hΦ Acc hcert
  refine ⟨S, hne, hlt, fun a => ?_⟩
  obtain ⟨p, hp, hw⟩ := hbad a
  refine ⟨p, hp, fun h => hw (h.trans ?_)⟩
  constructor
  · rintro ⟨⟨w, hwS, rfl⟩, hmax⟩
    exact ⟨w, hwS, hmax, rfl⟩
  · rintro ⟨w, hwS, hmax, rfl⟩
    exact ⟨⟨w, hwS, rfl⟩, hmax⟩

/-- Bit `p` of the binary numeral of `i` followed by its complement (`d` bits each). -/
def binCode (d i p : ℕ) : Prop := if p < d then i.testBit p = true else i.testBit (p - d) = false

theorem binCode_sep (d i i' : ℕ) (hi : i < 2 ^ d) (hi' : i' < 2 ^ d) (hne : i ≠ i') :
    ∃ p, p < 2 * d ∧ binCode d i p ∧ ¬ binCode d i' p := by
  obtain ⟨q, hq⟩ : ∃ q, i.testBit q ≠ i'.testBit q := by
    by_contra h
    push Not at h
    exact hne (Nat.eq_of_testBit_eq h)
  have hqd : q < d := by
    by_contra hge
    have h1 : i.testBit q = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : i'.testBit q = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hi' (Nat.pow_le_pow_right (by norm_num) (by omega)))
    exact hq (h1.trans h2.symm)
  cases hb : i.testBit q with
  | true =>
    have hb' : i'.testBit q = false := by
      cases h : i'.testBit q with
      | true => exact absurd (hb.trans h.symm) hq
      | false => rfl
    refine ⟨q, by omega, ?_, ?_⟩
    · unfold binCode; rw [if_pos hqd]; exact hb
    · unfold binCode; rw [if_pos hqd, hb']; simp
  | false =>
    have hb' : i'.testBit q = true := by
      cases h : i'.testBit q with
      | true => rfl
      | false => exact absurd (hb.trans h.symm) hq
    refine ⟨d + q, by omega, ?_, ?_⟩
    · unfold binCode; rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact hb
    · unfold binCode; rw [if_neg (by omega), Nat.add_sub_cancel_left, hb']; simp

/-- Fewer than `2^d` advice values fail on a language with `2d` inputs: the bits of the numeral of the largest
index and of its complement. -/
theorem census_barrier_bits [Fintype α] [Fintype Φ] (d Q : ℕ) (hT : Fintype.card α < 2 ^ d)
    (hΦ : Fintype.card α * 2 ^ d * (2 * d) * Q < Fintype.card Φ)
    (Acc : α → ℕ → Finset (ℕ × Φ) → Prop)
    (hcert : ∀ a p S, Acc a p S → ∃ C : Finset (ℕ × Φ), C.card ≤ Q ∧
      ∀ S' : Finset (ℕ × Φ), (∀ w ∈ C, (w ∈ S' ↔ w ∈ S)) → Acc a p S') :
    ∃ S : Finset (ℕ × Φ), S.Nonempty ∧ (∀ w ∈ S, ∀ w' ∈ S, w.1 = w'.1 → w = w') ∧ (∀ w ∈ S, w.1 < 2 ^ d) ∧
      ∀ a, ∃ p, p < 2 * d ∧ ¬(Acc a p S ↔ TopBit (binCode d) S p) :=
  census_barrier (2 ^ d) (2 * d) Q (binCode d) (binCode_sep d) hT hΦ Acc hcert

end SP306

theorem X : ∀ (α Φ : Type) [Fintype α] [Fintype Φ] (d Q : ℕ), Fintype.card α < 2 ^ d → Fintype.card α * 2 ^ d * (2 * d) * Q < Fintype.card Φ → ∀ Acc : α → ℕ → Finset (ℕ × Φ) → Prop, (∀ a p S, Acc a p S → ∃ C : Finset (ℕ × Φ), C.card ≤ Q ∧ ∀ S' : Finset (ℕ × Φ), (∀ w ∈ C, (w ∈ S' ↔ w ∈ S)) → Acc a p S') → ∃ S : Finset (ℕ × Φ), S.Nonempty ∧ (∀ w ∈ S, w.1 < 2 ^ d) ∧ ∀ a, ∃ p, p < 2 * d ∧ ¬(Acc a p S ↔ ∃ w ∈ S, (∀ w' ∈ S, w'.1 ≤ w.1) ∧ (if p < d then w.1.testBit p = true else w.1.testBit (p - d) = false)) := by
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/c5426dc2713a/sp306/census_barrier_bits.lean · wm__gh_jkivilin_0fc89cee_1
  intro α Φ _ _ d Q hT hΦ Acc hcert
  obtain ⟨S, hne, -, hlt, hbad⟩ := SP306.census_barrier_bits d Q hT hΦ Acc hcert
  exact ⟨S, hne, hlt, hbad⟩

-- End of nexp-cards/rungs/c5426dc2713a/sp306/census_barrier_bits.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_0fc89cee
