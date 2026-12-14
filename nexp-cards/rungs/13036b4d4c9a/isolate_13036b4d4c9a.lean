import Mathlib
/-
  nexp-cards/rungs/13036b4d4c9a/isolate_13036b4d4c9a.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_7ec2beb0.
-/

open Finset

/-- Card 13036b4d4c9a, the isolation step of the positive result on the card. Strings of length `L` are read as
polynomials of degree below `L` over a finite field `F`. If `x` is one string and `S` a set of at most `K`
other strings, and `K * L < |F|`, then some evaluation point separates `x` from every member of `S`
simultaneously. So the bucket "same value as `x` at that point" contains `x` and no member of `S`. -/
theorem X {F : Type} [Field F] [Fintype F] [DecidableEq F] (K L : ℕ) (x : Polynomial F)
    (S : Finset (Polynomial F)) (hx : x.natDegree < L) (hS : ∀ y ∈ S, y ≠ x ∧ y.natDegree < L)
    (hK : S.card ≤ K) (hq : K * L < Fintype.card F) :
    ∃ α : F, ∀ y ∈ S, y.eval α ≠ x.eval α := by
  classical
  have hroots : ∀ y ∈ S, ((y - x).roots.toFinset).card ≤ L := by
    intro y hy
    have h1 : ((y - x).roots.toFinset).card ≤ Multiset.card (y - x).roots := Multiset.toFinset_card_le _
    have h2 := Polynomial.card_roots' (y - x)
    have h3 := Polynomial.natDegree_sub_le y x
    have h4 := (hS y hy).2
    have h5 : max y.natDegree x.natDegree < L := max_lt h4 hx
    omega
  have hunion : (S.biUnion (fun y => (y - x).roots.toFinset)).card ≤ K * L := by
    calc _ ≤ ∑ y ∈ S, ((y - x).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ S, L := Finset.sum_le_sum hroots
      _ = S.card * L := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ K * L := Nat.mul_le_mul_right L hK
  have hlt : (S.biUnion (fun y => (y - x).roots.toFinset)).card < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨α, fun y hy heq => hα ?_⟩
  refine Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr (hS y hy).1)]
  simp [Polynomial.IsRoot, heq]

/-- The set-system obstruction: for any finite family of buckets there is a set `B` with at most as many points
as buckets that meets every nonempty bucket. So no bucket meets `A` and misses `B`, however small `B` is in `A`. -/
theorem obstruction {Ω ι : Type} [Fintype ι] [DecidableEq Ω] (bucket : ι → Finset Ω) :
    ∃ B : Finset Ω, B.card ≤ Fintype.card ι ∧ ∀ i, (bucket i).Nonempty → ∃ z ∈ bucket i, z ∈ B := by
  classical
  refine ⟨(Finset.univ.filter (fun i => (bucket i).Nonempty)).attach.image
    (fun i => (Finset.mem_filter.mp i.2).2.choose), ?_, ?_⟩
  · calc _ ≤ ((Finset.univ.filter (fun i => (bucket i).Nonempty)).attach).card := Finset.card_image_le
      _ = (Finset.univ.filter (fun i => (bucket i).Nonempty)).card := Finset.card_attach
      _ ≤ Fintype.card ι := by rw [← Finset.card_univ]; exact Finset.card_filter_le _ _
  · intro i hi
    have hmem : i ∈ Finset.univ.filter (fun i => (bucket i).Nonempty) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    exact ⟨(Finset.mem_filter.mp hmem).2.choose, (Finset.mem_filter.mp hmem).2.choose_spec,
      Finset.mem_image.mpr ⟨⟨i, hmem⟩, Finset.mem_attach _ _, rfl⟩⟩

-- End of nexp-cards/rungs/13036b4d4c9a/isolate_13036b4d4c9a.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_7ec2beb0
