import Mathlib

/-
  nexp-cards/rungs/78bdd03348b7/sp289/Tree.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_a0baf0ed.
-/

/-!
# Card 2ff97e69ff38: membership-query trees cannot name `A⁻¹ G`

`V` a finite vector space over a field `K`, `G` a finite spanning set, `c = |G|`, `N = dim V`.
A decision tree asks whether chosen points `u` satisfy `A u ∈ G` and finally names a set. `tree_bound`:
a tree of depth at most `d` names `{u | A u ∈ G}` correctly for at most `c^N * ∑_{i ≤ N} C(d, i)` invertible `A`.
-/

namespace SP289

open Finset
open scoped Classical

noncomputable section

/-- Decision trees with membership queries. -/
inductive DT (V : Type*) where
  | leaf (out : Set V) : DT V
  | node (u : V) (no yes : DT V) : DT V

namespace DT

variable {V : Type*}

/-- The set named by the tree under the oracle `O`. -/
def run (O : V → Prop) : DT V → Set V
  | leaf out => out
  | node u a b => if O u then run O b else run O a

/-- The depth. -/
def depth : DT V → ℕ
  | leaf _ => 0
  | node _ a b => max (depth a) (depth b) + 1

end DT

/-- `∑_{i ≤ m} C(d, i)`. -/
def Ssum (d m : ℕ) : ℕ := ∑ i ∈ range (m + 1), d.choose i

theorem Ssum_pos (d m : ℕ) : 1 ≤ Ssum d m := by
  unfold Ssum
  have : d.choose 0 ≤ ∑ i ∈ range (m + 1), d.choose i :=
    Finset.single_le_sum (f := fun i => d.choose i) (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos m))
  simpa using this

theorem Ssum_mono (d d' m : ℕ) (h : d ≤ d') : Ssum d m ≤ Ssum d' m :=
  Finset.sum_le_sum fun i _ => Nat.choose_le_choose i h

/-- Pascal's rule for the partial sums. -/
theorem Ssum_succ (d m : ℕ) : Ssum (d + 1) (m + 1) = Ssum d (m + 1) + Ssum d m := by
  unfold Ssum
  rw [Finset.sum_range_succ' (fun i => (d + 1).choose i) (m + 1)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun i => d.choose i) (m + 1)]
  simp only [Nat.choose_zero_right]
  ring

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [Finite V]

instance : Finite (V ≃ₗ[K] V) := Finite.of_injective (fun A => (A : V → V)) DFunLike.coe_injective

instance instFintypeGL : Fintype (V ≃ₗ[K] V) := Fintype.ofFinite _

/-- The tree names the right set for `A`. -/
def Correct (G : Finset V) (T : DT V) (A : V ≃ₗ[K] V) : Prop :=
  T.run (fun u => A u ∈ G) = {u | A u ∈ G}

/-- The invertible maps consistent with a state on which the tree is right. -/
def Good (G : Finset V) (T : DT V) {j : ℕ} (v g : Fin j → V) : Finset (V ≃ₗ[K] V) :=
  univ.filter fun A => (∀ i, A (v i) = g i) ∧ Correct G T A

/-- **Leaf bound.** Maps that agree on independent `v` (with values in `G`) and have the same preimage of `G`
are determined by the images of `N - j` further basis vectors taken from `G`. -/
theorem leaf_bound (G : Finset V) (hG : Submodule.span K (G : Set V) = ⊤) {j : ℕ} (v g : Fin j → V)
    (hv : LinearIndependent K v) (hg : ∀ i, g i ∈ G) (o : Set V) :
    (Good (K := K) G (DT.leaf o) v g).card ≤ G.card ^ (Module.finrank K V - j) := by
  have hfd : FiniteDimensional K V := Module.Finite.of_finite
  by_cases hX : (Good (K := K) G (DT.leaf o) v g) = ∅
  · rw [hX]; simp
  obtain ⟨A0, hA0⟩ := Finset.nonempty_iff_ne_empty.mpr hX
  obtain ⟨-, hA0v, hA0o⟩ := Finset.mem_filter.mp hA0
  have hA0o' : {u | A0 u ∈ G} = o := hA0o.symm
  have hgi : LinearIndependent K g := by
    have h := hv.map' (A0 : V →ₗ[K] V) (LinearEquiv.ker A0)
    have e : (A0 : V →ₗ[K] V) ∘ v = g := funext hA0v
    rwa [e] at h
  obtain ⟨b, hbG, hsb, hGb, hb⟩ :=
    exists_linearIndepOn_id_extension hgi.linearIndepOn_id (Set.range_subset_iff.mpr hg : Set.range g ⊆ (G : Set V))
  have hb' : LinearIndependent K (fun x : b => (x : V)) := hb
  have hbspan : Submodule.span K b = ⊤ := by
    rw [eq_top_iff, ← hG]; exact Submodule.span_le.mpr hGb
  have hbfin : b.Finite := Set.toFinite b
  have hcardb : hbfin.toFinset.card = Module.finrank K V := by
    haveI : Fintype b := Fintype.ofFinite b
    have h1 := finrank_span_set_eq_card (R := K) hb'
    rw [hbspan, finrank_top] at h1
    rw [h1]
    congr 1
    ext x
    simp
  -- the basis vectors outside the range of g
  let rest : Finset V := hbfin.toFinset.filter fun h => h ∉ Set.range g
  have hrest : rest.card = Module.finrank K V - j := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := hbfin.toFinset) (fun h => h ∈ Set.range g)
    have himg : (hbfin.toFinset.filter fun h => h ∈ Set.range g) = univ.image g := by
      ext h
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image, mem_univ, true_and, Set.mem_range]
      constructor
      · rintro ⟨-, i, hi⟩; exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩; exact ⟨hsb ⟨i, hi⟩, i, hi⟩
    have hcimg : (univ.image g).card = j := by
      rw [Finset.card_image_of_injective _ hgi.injective, Finset.card_univ, Fintype.card_fin]
    rw [himg, hcimg, hcardb] at hsplit
    show (hbfin.toFinset.filter fun h => h ∉ Set.range g).card = _
    omega
  -- the injection
  have hcardpi : (Fintype.piFinset fun _ : {x // x ∈ rest} => G).card = G.card ^ rest.card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [← hrest, ← hcardpi]
  refine Finset.card_le_card_of_injOn (fun A => fun h : {x // x ∈ rest} => A (A0.symm h.1)) ?_ ?_
  · intro A hA
    obtain ⟨-, -, hAo⟩ := Finset.mem_filter.mp hA
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro h
    have hhb : h.1 ∈ b := hbfin.mem_toFinset.mp (Finset.mem_filter.mp h.2).1
    have hmem : A0.symm h.1 ∈ {u | A0 u ∈ G} := by
      show A0 (A0.symm h.1) ∈ G
      rw [LinearEquiv.apply_symm_apply]; exact hbG hhb
    have hAo' : {u | A u ∈ G} = o := hAo.symm
    rw [hA0o', ← hAo'] at hmem
    exact hmem
  · intro A hA A' hA' hEq
    obtain ⟨-, hAv, -⟩ := Finset.mem_filter.mp hA
    obtain ⟨-, hA'v, -⟩ := Finset.mem_filter.mp hA'
    have hon : ∀ h ∈ b, ((A : V →ₗ[K] V) ∘ₗ (A0.symm : V →ₗ[K] V)) h = ((A' : V →ₗ[K] V) ∘ₗ (A0.symm : V →ₗ[K] V)) h := by
      intro h hh
      show A (A0.symm h) = A' (A0.symm h)
      by_cases hr : h ∈ Set.range g
      · obtain ⟨i, rfl⟩ := hr
        have : A0.symm (g i) = v i := by rw [← hA0v i, LinearEquiv.symm_apply_apply]
        rw [this, hAv i, hA'v i]
      · have hmem : h ∈ rest := Finset.mem_filter.mpr ⟨hbfin.mem_toFinset.mpr hh, hr⟩
        exact congrFun hEq ⟨h, hmem⟩
    have hcomp : (A : V →ₗ[K] V) ∘ₗ (A0.symm : V →ₗ[K] V) = (A' : V →ₗ[K] V) ∘ₗ (A0.symm : V →ₗ[K] V) :=
      LinearMap.ext_on hbspan (fun h hh => hon h hh)
    ext x
    have := congrArg (fun f : V →ₗ[K] V => f (A0 x)) hcomp
    simpa using this

/-- **The structural bound**, for a general state. -/
theorem tree_bound_state (G : Finset V) (hG : Submodule.span K (G : Set V) = ⊤) (T : DT V) :
    ∀ (d : ℕ), T.depth ≤ d → ∀ (j : ℕ) (v g : Fin j → V), LinearIndependent K v → (∀ i, g i ∈ G) →
      (Good (K := K) G T v g).card ≤
        G.card ^ (Module.finrank K V - j) * Ssum d (Module.finrank K V - j) := by
  have hfd : FiniteDimensional K V := Module.Finite.of_finite
  induction T with
  | leaf o =>
    intro d _ j v g hv hg
    calc (Good (K := K) G (DT.leaf o) v g).card ≤ G.card ^ (Module.finrank K V - j) * 1 := by
          rw [mul_one]; exact leaf_bound G hG v g hv hg o
      _ ≤ _ := Nat.mul_le_mul_left _ (Ssum_pos _ _)
  | node u a b iha ihb =>
    intro d hd j v g hv hg
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp only [DT.depth] at hd; omega⟩
    have hda : a.depth ≤ d' := by simp only [DT.depth] at hd; omega
    have hdb : b.depth ≤ d' := by simp only [DT.depth] at hd; omega
    by_cases hu : u ∈ Submodule.span K (Set.range v)
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu
      have hAu : ∀ A : V ≃ₗ[K] V, (∀ i, A (v i) = g i) → A u = ∑ i, c i • g i := by
        intro A hA
        rw [← hc, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hA i]
      have hmono := Ssum_mono d' (d' + 1) (Module.finrank K V - j) (Nat.le_succ _)
      by_cases hw : (∑ i, c i • g i) ∈ G
      · have hsub : Good (K := K) G (DT.node u a b) v g ⊆ Good (K := K) G b v g := by
          intro A hA
          obtain ⟨-, hAv, hAc⟩ := Finset.mem_filter.mp hA
          refine Finset.mem_filter.mpr ⟨mem_univ _, hAv, ?_⟩
          have h1 : A u ∈ G := by rw [hAu A hAv]; exact hw
          unfold Correct at hAc ⊢
          rw [DT.run, if_pos h1] at hAc
          exact hAc
        exact le_trans (Finset.card_le_card hsub)
          (le_trans (ihb d' hdb j v g hv hg) (Nat.mul_le_mul_left _ hmono))
      · have hsub : Good (K := K) G (DT.node u a b) v g ⊆ Good (K := K) G a v g := by
          intro A hA
          obtain ⟨-, hAv, hAc⟩ := Finset.mem_filter.mp hA
          refine Finset.mem_filter.mpr ⟨mem_univ _, hAv, ?_⟩
          have h1 : ¬ A u ∈ G := by rw [hAu A hAv]; exact hw
          unfold Correct at hAc ⊢
          rw [DT.run, if_neg h1] at hAc
          exact hAc
        exact le_trans (Finset.card_le_card hsub)
          (le_trans (iha d' hda j v g hv hg) (Nat.mul_le_mul_left _ hmono))
    · have hv' : LinearIndependent K (Fin.snoc (α := fun _ => V) v u : Fin (j + 1) → V) :=
        linearIndependent_finSnoc.mpr ⟨hv, hu⟩
      have hj : j + 1 ≤ Module.finrank K V := by
        simpa using hv'.fintype_card_le_finrank
      obtain ⟨m, hm⟩ : ∃ m, Module.finrank K V - j = m + 1 := ⟨Module.finrank K V - j - 1, by omega⟩
      have hm' : Module.finrank K V - (j + 1) = m := by omega
      have hsub : Good (K := K) G (DT.node u a b) v g ⊆ Good (K := K) G a v g ∪
          G.biUnion fun h => Good (K := K) G b (Fin.snoc (α := fun _ => V) v u) (Fin.snoc (α := fun _ => V) g h) := by
        intro A hA
        obtain ⟨-, hAv, hAc⟩ := Finset.mem_filter.mp hA
        unfold Correct at hAc
        rw [DT.run] at hAc
        by_cases h1 : A u ∈ G
        · rw [if_pos h1] at hAc
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A u, h1, ?_⟩)
          refine Finset.mem_filter.mpr ⟨mem_univ _, ?_, hAc⟩
          intro i
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simp
          · simp [hAv i]
        · rw [if_neg h1] at hAc
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, hAv, hAc⟩)
      have hyes : ∀ h ∈ G, (Good (K := K) G b (Fin.snoc (α := fun _ => V) v u)
          (Fin.snoc (α := fun _ => V) g h)).card ≤ G.card ^ m * Ssum d' m := by
        intro h hh
        have := ihb d' hdb (j + 1) (Fin.snoc (α := fun _ => V) v u) (Fin.snoc (α := fun _ => V) g h) hv' (by
          intro i
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using hh
          · simpa using hg i)
        rwa [hm'] at this
      have hno := iha d' hda j v g hv hg
      rw [hm] at hno ⊢
      calc (Good (K := K) G (DT.node u a b) v g).card
          ≤ (Good (K := K) G a v g).card + ∑ h ∈ G, (Good (K := K) G b (Fin.snoc (α := fun _ => V) v u)
              (Fin.snoc (α := fun _ => V) g h)).card :=
            le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
              (Nat.add_le_add_left Finset.card_biUnion_le _))
        _ ≤ G.card ^ (m + 1) * Ssum d' (m + 1) + ∑ _h ∈ G, G.card ^ m * Ssum d' m :=
            Nat.add_le_add hno (Finset.sum_le_sum hyes)
        _ = G.card ^ (m + 1) * Ssum (d' + 1) (m + 1) := by
            rw [Finset.sum_const, smul_eq_mul, Ssum_succ]; ring

/-- **The structural bound.** A tree of depth at most `d` is right for at most `|G|^N * ∑_{i ≤ N} C(d, i)` maps. -/
theorem tree_bound (G : Finset V) (hG : Submodule.span K (G : Set V) = ⊤) (T : DT V) (d : ℕ) (hd : T.depth ≤ d) :
    (univ.filter fun A : V ≃ₗ[K] V => Correct G T A).card ≤
      G.card ^ Module.finrank K V * Ssum d (Module.finrank K V) := by
  have h := tree_bound_state (K := K) G hG T d hd 0 (fun i => i.elim0) (fun i => i.elim0)
    linearIndependent_empty_type (fun i => i.elim0)
  have e : Good (K := K) G T (fun i : Fin 0 => i.elim0) (fun i => i.elim0) =
      univ.filter fun A : V ≃ₗ[K] V => Correct G T A := by
    ext A; simp [Good]
  rwa [e, Nat.sub_zero] at h
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/78bdd03348b7/sp289/Tree.lean · wm__gh_jkivilin_a0baf0ed_1

/-! ### The size of the group -/

theorem exists_equiv_of_linearIndependent {k : ℕ} {v s : Fin k → V}
    (hv : LinearIndependent K v) (hs : LinearIndependent K s) :
    ∃ g : V ≃ₗ[K] V, ∀ i, g (v i) = s i := by
  have : FiniteDimensional K V := Module.Finite.of_finite
  let f := (Module.Basis.span hv).equiv (Module.Basis.span hs) (Equiv.refl _)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, fun i => ?_⟩
  have h1 := hg (Module.Basis.span hv i)
  have h2 : f (Module.Basis.span hv i) = Module.Basis.span hs i := by
    simp only [f]
    exact Module.Basis.equiv_apply _ i _ (Equiv.refl _)
  rw [h2] at h1
  have h3 : ((Module.Basis.span hv i : Submodule.span K (Set.range v)) : V) = v i := by
    rw [Module.Basis.span_apply]
  have h4 : ((Module.Basis.span hs i : Submodule.span K (Set.range s)) : V) = s i := by
    rw [Module.Basis.span_apply]
  rw [h3] at h1
  rw [← h1, h4]

/-- The group of invertible maps has at least `∏_{i<N} (q^N - q^i)` elements. -/
theorem card_GL_ge [Fintype K] :
    ∏ i : Fin (Module.finrank K V), (Fintype.card K ^ Module.finrank K V - Fintype.card K ^ i.val) ≤
      Nat.card (V ≃ₗ[K] V) := by
  have hfd : FiniteDimensional K V := Module.Finite.of_finite
  rw [← card_linearIndependent (K := K) (V := V) le_rfl]
  have hb := (Module.finBasis K V).linearIndependent
  choose B hB using fun s : {s : Fin (Module.finrank K V) → V // LinearIndependent K s} =>
    exists_equiv_of_linearIndependent hb s.2
  refine Nat.card_le_card_of_injective B ?_
  intro s s' h
  apply Subtype.ext
  funext i
  rw [← hB s i, ← hB s' i, h]

/-- `4 * ∏_{i<N} (2^N - 2^i) ≥ 2^(N^2)`. -/
theorem four_mul_prod_ge (N : ℕ) (hN : 1 ≤ N) :
    2 ^ (N * N) ≤ 4 * ∏ i : Fin N, (2 ^ N - 2 ^ i.val) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => 2 ^ N - 2 ^ i) N]
  have Q : ∀ k, k + 1 ≤ N →
      2 ^ (N * k) * (2 ^ N - 2 ^ k) ≤ 2 ^ N * ∏ i ∈ range k, (2 ^ N - 2 ^ i) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hX : 2 ^ (k + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hX
      have hpk : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have h1 : 2 ^ N - 2 ^ k = 2 ^ k + t := by omega
      have h2 : 2 ^ N - 2 ^ (k + 1) = t := by omega
      rw [Finset.prod_range_succ, h2]
      rw [h1] at ih' ⊢
      calc 2 ^ (N * (k + 1)) * t = 2 ^ (N * k) * (2 ^ N * t) := by ring
        _ ≤ 2 ^ (N * k) * ((2 ^ k + t) * (2 ^ k + t)) := by
            refine Nat.mul_le_mul_left _ ?_
            rw [ht, hpk]; nlinarith [Nat.zero_le (2 ^ k * 2 ^ k)]
        _ = (2 ^ (N * k) * (2 ^ k + t)) * (2 ^ k + t) := by ring
        _ ≤ (2 ^ N * ∏ i ∈ range k, (2 ^ N - 2 ^ i)) * (2 ^ k + t) := Nat.mul_le_mul_right _ ih'
        _ = _ := by ring
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hq := Q k le_rfl
  have hpk : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hlast : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by omega
  rw [Finset.prod_range_succ, hlast]
  rw [hlast] at hq
  have hpos : 0 < 2 ^ (k + 1) := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc 2 ^ (k + 1) * 2 ^ ((k + 1) * (k + 1)) = 4 * (2 ^ ((k + 1) * k) * 2 ^ k) * 2 ^ k := by ring
    _ ≤ 4 * (2 ^ (k + 1) * ∏ i ∈ range k, (2 ^ (k + 1) - 2 ^ i)) * 2 ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq)
    _ = _ := by ring

/-! ### Binomial sums -/

theorem Ssum_le_two_pow (q m : ℕ) : Ssum q m ≤ 2 ^ q := by
  have h1 : Ssum q m ≤ ∑ i ∈ range (max m q + 1), q.choose i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h2 : ∑ i ∈ range (q + 1), q.choose i = ∑ i ∈ range (max m q + 1), q.choose i :=
    Finset.sum_subset (Finset.range_mono (by omega))
      (fun i _ hi => Nat.choose_eq_zero_of_lt (by simpa using hi))
  rw [← h2, Nat.sum_range_choose] at h1
  exact h1

private theorem wm__gh_jkivilin_a0baf0ed_1 : True := trivial

theorem Ssum_le_choose (q : ℕ) : ∀ m, Ssum q m ≤ (q + m).choose m := by
  induction q with
  | zero =>
    intro m
    have := Ssum_le_two_pow 0 m
    simpa using this
  | succ q ih =>
    intro m
    cases m with
    | zero => simp [Ssum]
    | succ m =>
      rw [Ssum_succ]
      have e : q + 1 + (m + 1) = (q + m + 1) + 1 := by ring
      rw [e, Nat.choose_succ_succ]
      have h3 := Nat.choose_le_choose m (Nat.le_succ (q + m))
      have h4 := ih (m + 1)
      have h5 := ih m
      rw [show q + (m + 1) = q + m + 1 from rfl] at h4
      simp only [Nat.succ_eq_add_one] at h3 ⊢
      omega

theorem succ_pow_le (m : ℕ) (hm : 1 ≤ m) : (m + 1) ^ m ≤ 3 * m ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (1 : ℝ) + 1 / m ≤ Real.exp (1 / m) := by linarith [Real.add_one_le_exp (1 / (m : ℝ))]
  have h2 : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
    calc (1 + 1 / (m : ℝ)) ^ m ≤ (Real.exp (1 / m)) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h3 : ((m : ℝ) + 1) ^ m = (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  have h4 : ((m : ℝ) + 1) ^ m ≤ 3 * (m : ℝ) ^ m := by
    rw [h3]
    exact le_trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity))
  exact_mod_cast h4

theorem pow_self_le (m : ℕ) : m ^ m ≤ 3 ^ m * m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; norm_num
    · calc (m + 1) ^ (m + 1) = (m + 1) ^ m * (m + 1) := pow_succ _ _
        _ ≤ 3 * m ^ m * (m + 1) := Nat.mul_le_mul_right _ (succ_pow_le m hpos)
        _ ≤ 3 * (3 ^ m * m.factorial) * (m + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
        _ = 3 ^ (m + 1) * (m + 1).factorial := by rw [Nat.factorial_succ]; ring

/-- The arithmetic: for `n ≥ 2` and `q ≤ n 2^n / 2`. -/
theorem arith (n q : ℕ) (hn : 2 ≤ n) (hq : 2 * q ≤ n * 2 ^ n) :
    2 ^ (n + 2) * Ssum q (3 * n) < 2 ^ (3 * n * n) := by
  rcases Nat.lt_or_ge n 5 with hsmall | hbig
  · interval_cases n
    · have hq' : q ≤ 4 := by norm_num at hq; omega
      have h1 := (Ssum_le_two_pow q (3 * 2)).trans (Nat.pow_le_pow_right (by norm_num) hq')
      norm_num at h1 ⊢; omega
    · have hq' : q ≤ 12 := by norm_num at hq; omega
      have h1 := (Ssum_le_two_pow q (3 * 3)).trans (Nat.pow_le_pow_right (by norm_num) hq')
      norm_num at h1 ⊢; omega
    · have hq' : q ≤ 32 := by norm_num at hq; omega
      have h1 := (Ssum_le_two_pow q (3 * 4)).trans (Nat.pow_le_pow_right (by norm_num) hq')
      norm_num at h1 ⊢; omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk4 : 4 ≤ k := by omega
    have hq' : q ≤ (k + 1) * 2 ^ k := by
      have h : 2 * q ≤ 2 * ((k + 1) * 2 ^ k) := by
        calc 2 * q ≤ (k + 1) * 2 ^ (k + 1) := hq
          _ = 2 * ((k + 1) * 2 ^ k) := by ring
      exact Nat.le_of_mul_le_mul_left h (by norm_num : 0 < 2)
    have h1 := Ssum_le_choose q (3 * (k + 1))
    have h2 : (3 * (k + 1)).factorial * (q + 3 * (k + 1)).choose (3 * (k + 1)) ≤
        (q + 3 * (k + 1)) ^ (3 * (k + 1)) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
    have h3 : q + 3 * (k + 1) ≤ (k + 1) * (2 ^ k + 3) := by
      calc q + 3 * (k + 1) ≤ (k + 1) * 2 ^ k + 3 * (k + 1) := by omega
        _ = (k + 1) * (2 ^ k + 3) := by ring
    have h5 : (k + 1) ^ (3 * (k + 1)) ≤ (3 * (k + 1)).factorial := by
      have h := pow_self_le (3 * (k + 1))
      rw [mul_pow] at h
      exact Nat.le_of_mul_le_mul_left h (by positivity)
    have hC : (q + 3 * (k + 1)).choose (3 * (k + 1)) ≤ (2 ^ k + 3) ^ (3 * (k + 1)) := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos (3 * (k + 1)))
      calc (3 * (k + 1)).factorial * (q + 3 * (k + 1)).choose (3 * (k + 1))
          ≤ (q + 3 * (k + 1)) ^ (3 * (k + 1)) := h2
        _ ≤ ((k + 1) * (2 ^ k + 3)) ^ (3 * (k + 1)) := Nat.pow_le_pow_left h3 _
        _ = (k + 1) ^ (3 * (k + 1)) * (2 ^ k + 3) ^ (3 * (k + 1)) := mul_pow _ _ _
        _ ≤ _ := Nat.mul_le_mul_right _ h5
    have hB16 : 16 * (2 ^ k + 3) ≤ 19 * 2 ^ k := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk4
      norm_num at this; omega
    have h19 : 19 ^ (3 * (k + 1)) ≤ 2 ^ (13 * (k + 1)) := by
      rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
    have hA : 2 ^ (12 * (k + 1)) * (2 ^ k + 3) ^ (3 * (k + 1)) ≤
        2 ^ (13 * (k + 1)) * 2 ^ (k * (3 * (k + 1))) := by
      calc 2 ^ (12 * (k + 1)) * (2 ^ k + 3) ^ (3 * (k + 1))
          = (16 * (2 ^ k + 3)) ^ (3 * (k + 1)) := by
            rw [mul_pow]; congr 1
            rw [show 12 * (k + 1) = 4 * (3 * (k + 1)) by ring, pow_mul]; norm_num
        _ ≤ (19 * 2 ^ k) ^ (3 * (k + 1)) := Nat.pow_le_pow_left hB16 _
        _ = 19 ^ (3 * (k + 1)) * 2 ^ (k * (3 * (k + 1))) := by rw [mul_pow, ← pow_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ h19
    have hfin : 2 ^ (12 * (k + 1)) * (2 ^ (k + 1 + 2) * Ssum q (3 * (k + 1))) <
        2 ^ (12 * (k + 1)) * 2 ^ (3 * (k + 1) * (k + 1)) := by
      calc 2 ^ (12 * (k + 1)) * (2 ^ (k + 1 + 2) * Ssum q (3 * (k + 1)))
          ≤ 2 ^ (12 * (k + 1)) * (2 ^ (k + 1 + 2) * (2 ^ k + 3) ^ (3 * (k + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h1.trans hC))
        _ = 2 ^ (k + 1 + 2) * (2 ^ (12 * (k + 1)) * (2 ^ k + 3) ^ (3 * (k + 1))) := by ring
        _ ≤ 2 ^ (k + 1 + 2) * (2 ^ (13 * (k + 1)) * 2 ^ (k * (3 * (k + 1)))) := Nat.mul_le_mul_left _ hA
        _ = 2 ^ (k + 1 + 2 + 13 * (k + 1) + k * (3 * (k + 1))) := by rw [pow_add, pow_add]; ring
        _ < 2 ^ (12 * (k + 1) + 3 * (k + 1) * (k + 1)) :=
            Nat.pow_lt_pow_right (by norm_num) (by nlinarith [hk4])
        _ = _ := pow_add _ _ _
    exact Nat.lt_of_mul_lt_mul_left hfin

/-! ### The product graph -/

/-- `F_2^(3n)` as triples. -/
abbrev Vn (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- The product graph `{(x, y, x ∘ y)}`. -/
def Gr (n : ℕ) : Finset (Vn n) :=
  univ.image fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) => (p.1, p.2, p.1 * p.2)

theorem Gr_mem (n : ℕ) (x y : Fin n → ZMod 2) : ((x, y, x * y) : Vn n) ∈ Gr n :=
  Finset.mem_image.mpr ⟨(x, y), mem_univ _, rfl⟩

theorem Gr_card (n : ℕ) : (Gr n).card = 4 ^ n := by
  unfold Gr
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← mul_pow]
    norm_num
  · intro p p' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1

theorem Gr_span (n : ℕ) : Submodule.span (ZMod 2) ((Gr n : Finset (Vn n)) : Set (Vn n)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, y, z⟩ -
  have h2 : (2 : ZMod 2) = 0 := by decide
  have e : ((x, y, z) : Vn n) = (x, 0, x * 0) + ((0, y, 0 * y) + ((z, 1, z * 1) + ((z, 0, z * 0) + (0, 1, 0 * 1)))) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      show x i = x i + (0 + (z i + (z i + 0)))
      linear_combination (-(z i)) * h2
    · funext i
      show y i = 0 + (y i + (1 + (0 + 1)))
      linear_combination (-1 : ZMod 2) * h2
    · funext i
      show z i = x i * 0 + (0 * y i + (z i * 1 + (z i * 0 + 0 * 1)))
      ring
  rw [e]
  have hm : ∀ a b : Fin n → ZMod 2, ((a, b, a * b) : Vn n) ∈ Submodule.span (ZMod 2) ((Gr n : Finset (Vn n)) : Set (Vn n)) :=
    fun a b => Submodule.subset_span (Finset.mem_coe.mpr (Gr_mem n a b))
  exact Submodule.add_mem _ (hm _ _) (Submodule.add_mem _ (hm _ _) (Submodule.add_mem _ (hm _ _)
    (Submodule.add_mem _ (hm _ _) (hm _ _))))

theorem Vn_finrank (n : ℕ) : Module.finrank (ZMod 2) (Vn n) = 3 * n := by
  simp only [Vn, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  ring

/-- **Card 2ff97e69ff38.** For `n ≥ 2`, a membership-query tree of depth `q ≤ n 2^n / 2` names `A⁻¹ G` correctly
for fewer than a `2^(-n)` fraction of the invertible `A`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (q : ℕ) (hq : 2 * q ≤ n * 2 ^ n) (T : DT (Vn n)) (hT : T.depth ≤ q) :
    2 ^ n * Nat.card {A : Vn n ≃ₗ[ZMod 2] Vn n // T.run (fun u => A u ∈ Gr n) = {u | A u ∈ Gr n}} <
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/78bdd03348b7/sp289/Tree.lean · wm__gh_jkivilin_a0baf0ed_2
      Nat.card (Vn n ≃ₗ[ZMod 2] Vn n) := by
  have hb := tree_bound (K := ZMod 2) (Gr n) (Gr_span n) T q hT
  rw [Vn_finrank, Gr_card] at hb
  have hcard : Nat.card {A : Vn n ≃ₗ[ZMod 2] Vn n // T.run (fun u => A u ∈ Gr n) = {u | A u ∈ Gr n}} =
      (univ.filter fun A : Vn n ≃ₗ[ZMod 2] Vn n => Correct (Gr n) T A).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  rw [hcard]
  have hGL := card_GL_ge (K := ZMod 2) (V := Vn n)
  rw [Vn_finrank, ZMod.card] at hGL
  have hP := four_mul_prod_ge (3 * n) (by omega)
  have hA := arith n q hn hq
  have e1 : (4 ^ n) ^ (3 * n) = 2 ^ (6 * n * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
  rw [e1] at hb
  have hchain : 4 * (2 ^ n * (univ.filter fun A : Vn n ≃ₗ[ZMod 2] Vn n => Correct (Gr n) T A).card) <
      4 * Nat.card (Vn n ≃ₗ[ZMod 2] Vn n) := by
    calc 4 * (2 ^ n * (univ.filter fun A : Vn n ≃ₗ[ZMod 2] Vn n => Correct (Gr n) T A).card)
        ≤ 4 * (2 ^ n * (2 ^ (6 * n * n) * Ssum q (3 * n))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
      _ = 2 ^ (6 * n * n) * (2 ^ (n + 2) * Ssum q (3 * n)) := by ring
      _ < 2 ^ (6 * n * n) * 2 ^ (3 * n * n) := Nat.mul_lt_mul_of_pos_left hA (by positivity)
      _ = 2 ^ (3 * n * (3 * n)) := by rw [← pow_add]; congr 1; ring
      _ ≤ 4 * ∏ i : Fin (3 * n), (2 ^ (3 * n) - 2 ^ i.val) := hP
      _ ≤ 4 * Nat.card (Vn n ≃ₗ[ZMod 2] Vn n) := Nat.mul_le_mul_left _ hGL
  exact Nat.lt_of_mul_lt_mul_left hchain

/-- **Advice does not help.** `2^n` trees (one per advice string of `n` bits) of depth at most `q` cannot cover
all invertible `A`. -/
theorem advice (n : ℕ) (hn : 2 ≤ n) (q : ℕ) (hq : 2 * q ≤ n * 2 ^ n) (T : Fin (2 ^ n) → DT (Vn n))
    (hT : ∀ a, (T a).depth ≤ q) :
    ∃ A : Vn n ≃ₗ[ZMod 2] Vn n, ∀ a, (T a).run (fun u => A u ∈ Gr n) ≠ {u | A u ∈ Gr n} := by
  by_contra hno
  push Not at hno
  have hcov : (univ : Finset (Vn n ≃ₗ[ZMod 2] Vn n)) ⊆
      univ.biUnion fun a : Fin (2 ^ n) => univ.filter fun A : Vn n ≃ₗ[ZMod 2] Vn n => Correct (Gr n) (T a) A := by
    intro A _
    obtain ⟨a, ha⟩ := hno A
    exact Finset.mem_biUnion.mpr ⟨a, mem_univ _, Finset.mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  have hle := le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hcard : ∀ a, Nat.card {A : Vn n ≃ₗ[ZMod 2] Vn n // (T a).run (fun u => A u ∈ Gr n) = {u | A u ∈ Gr n}} =
      (univ.filter fun A : Vn n ≃ₗ[ZMod 2] Vn n => Correct (Gr n) (T a) A).card := by
    intro a
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have hlt : ∀ a ∈ (univ : Finset (Fin (2 ^ n))),
      2 ^ n * (univ.filter fun A : Vn n ≃ₗ[ZMod 2] Vn n => Correct (Gr n) (T a) A).card <
        Nat.card (Vn n ≃ₗ[ZMod 2] Vn n) := by
    intro a _
    rw [← hcard a]; exact main n hn q hq (T a) (hT a)
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (2 ^ n))) hlt
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have h3 := Nat.lt_of_mul_lt_mul_left hsum
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
  omega

end

end SP289

-- End of nexp-cards/rungs/78bdd03348b7/sp289/Tree.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_a0baf0ed
