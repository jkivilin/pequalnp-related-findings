import Mathlib
import PEqualNP.Defs

/-
  nexp-cards/rungs/61acf354c185/sp293/no_fixed_D.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_21bf6991.
-/

-- ===== from SP293H/PCToolkit.lean =====
/-!
# Helpers: a toolkit for polynomial calculus over the two-element field

Basic facts about `PCDerivable`:

* `pcDerivable_mono`: more axioms and a larger degree bound keep derivations;
* `pcDerivable_mul_left`: a derived line may be multiplied by any polynomial `q`, at the
  cost of raising the degree bound to `q.totalDegree + g.totalDegree`;
* `pcDerivable_eval_eq_zero`, `pcRefutable_no_common_zero`: soundness;
* `pcDerivable_replay`: a substitution of polynomials of degree at most `T` for the
  variables, together with a multiplier `w` of degree at most `s`, turns a derivation of
  degree `D` into one of degree `T * D + s`, as soon as the images of the axioms are
  derivable;
* `bitPHPSystem_injective`, `bitPHPSystem_no_common_zero`: the common zeros of the bit
  pigeonhole system are the injective maps from pigeons to holes.
-/

namespace PEqualNP.ProofComplexity.Helpers

open MvPolynomial

variable {σ τ : Type}

/-- Monotonicity of polynomial calculus in the axioms and in the degree bound. -/
theorem pcDerivable_mono {F F' : Set (MvPolynomial σ (ZMod 2))} {B B' : ℕ}
    {p : MvPolynomial σ (ZMod 2)} (h : PCDerivable F B p) (hB : B ≤ B') (hF : F ⊆ F') :
    PCDerivable F' B' p := by
  induction h with
  | ax hp hdeg => exact .ax (hF hp) (hdeg.trans hB)
  | zero => exact .zero
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | mulX j _ hdeg ih => exact .mulX j ih (hdeg.trans hB)

/-- Multiplication of a derived line by a monomial, inside a fixed degree bound. -/
theorem pcDerivable_monomial_mul {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (a : σ →₀ ℕ) : ∀ {g : MvPolynomial σ (ZMod 2)}, PCDerivable F B g →
      (a.sum fun _ e => e) + g.totalDegree ≤ B → PCDerivable F B (monomial a 1 * g) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    intro g hg _
    have : (monomial (0 : σ →₀ ℕ) (1 : ZMod 2)) = 1 := rfl
    rw [this, one_mul]
    exact hg
  | add a b iha ihb =>
    intro g hg hdeg
    have hsplit : monomial (a + b) (1 : ZMod 2) * g = monomial a 1 * (monomial b 1 * g) := by
      rw [← mul_assoc, monomial_mul_monomial, one_mul]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hdeg
    have hb : (monomial b (1 : ZMod 2) * g).totalDegree
        ≤ (b.sum fun _ e => e) + g.totalDegree :=
      (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_monomial_le b 1) _)
    rw [hsplit]
    exact iha (ihb hg (by omega)) (by omega)
  | single j n =>
    induction n with
    | zero =>
      intro g hg _
      have : (monomial (Finsupp.single j 0) (1 : ZMod 2)) = 1 := by simp
      rw [this, one_mul]
      exact hg
    | succ n ih =>
      intro g hg hdeg
      have hsplit : monomial (Finsupp.single j (n + 1)) (1 : ZMod 2) * g
          = X j * (monomial (Finsupp.single j n) 1 * g) := by
        rw [← mul_assoc, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add,
          add_comm 1 n]
      have hd1 : ((Finsupp.single j (n + 1)).sum fun _ e => e) = n + 1 :=
        Finsupp.sum_single_index rfl
      have hd2 : ((Finsupp.single j n).sum fun _ e => e) = n :=
        Finsupp.sum_single_index rfl
      rw [hd1] at hdeg
      have hlow : (monomial (Finsupp.single j n) (1 : ZMod 2) * g).totalDegree
          ≤ n + g.totalDegree :=
        (totalDegree_mul _ _).trans (Nat.add_le_add_right
          ((totalDegree_monomial_le _ 1).trans_eq hd2) _)
      rw [hsplit]
      refine .mulX j (ih hg (by omega)) ?_
      refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_X (R := ZMod 2) j
      omega

/-- Finite sums of derived lines are derived. -/
theorem pcDerivable_sum {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ} {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial σ (ZMod 2)) (h : ∀ i ∈ s, PCDerivable F B (f i)) :
    PCDerivable F B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PCDerivable.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- Multiplication of a derived line by an arbitrary polynomial: the degree bound grows to
at most the sum of the two degrees. -/
theorem pcDerivable_mul_left {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    {g : MvPolynomial σ (ZMod 2)} (hg : PCDerivable F B g) (q : MvPolynomial σ (ZMod 2)) :
    PCDerivable F (max B (q.totalDegree + g.totalDegree)) (q * g) := by
  have hg' : PCDerivable F (max B (q.totalDegree + g.totalDegree)) g :=
    pcDerivable_mono hg (le_max_left _ _) subset_rfl
  have hq : q * g = ∑ a ∈ q.support, monomial a (q.coeff a) * g := by
    conv_lhs => rw [q.as_sum]
    rw [Finset.sum_mul]
  rw [hq]
  refine pcDerivable_sum _ _ fun a ha => ?_
  have hc : q.coeff a = 1 := by
    have h0 : q.coeff a ≠ 0 := mem_support_iff.mp ha
    generalize q.coeff a = c at h0
    revert h0; revert c; decide
  rw [hc]
  refine pcDerivable_monomial_mul a hg' ?_
  have : (a.sum fun _ e => e) ≤ q.totalDegree := le_totalDegree ha
  exact (Nat.add_le_add_right this _).trans (le_max_right _ _)

/-- Soundness of polynomial calculus: a common zero of the axioms is a zero of every derived
line. -/
theorem pcDerivable_eval_eq_zero {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    {p : MvPolynomial σ (ZMod 2)} (h : PCDerivable F B p) (a : σ → ZMod 2)
    (ha : ∀ f ∈ F, eval a f = 0) : eval a p = 0 := by
  induction h with
  | ax hp _ => exact ha _ hp
  | zero => simp
  | add _ _ ih1 ih2 => simp [ih1, ih2]
  | mulX j _ _ ih => simp [ih]

/-- A refutable system has no common zero. -/
theorem pcRefutable_no_common_zero {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (h : PCRefutable F B) : ¬ ∃ a : σ → ZMod 2, ∀ f ∈ F, eval a f = 0 := by
  rintro ⟨a, ha⟩
  have := pcDerivable_eval_eq_zero h a ha
  simp at this

/-- A substitution of polynomials of degree at most `T` multiplies the degree by at most
`T`. -/
theorem totalDegree_bind₁_le (φ : σ → MvPolynomial τ (ZMod 2)) {T : ℕ}
    (hφ : ∀ j, (φ j).totalDegree ≤ T) (p : MvPolynomial σ (ZMod 2)) :
    (bind₁ φ p).totalDegree ≤ T * p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ a.support, (φ i ^ a i).totalDegree
      ≤ ∑ i ∈ a.support, T * a i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (hφ i))
    _ = T * ∑ i ∈ a.support, a i := by rw [Finset.mul_sum]
    _ ≤ T * p.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree ha)

/-- Weighted replay of a derivation under a substitution. Let `φ` substitute polynomials of
degree at most `T` for the variables and let `w` be a multiplier of degree at most `s`. If
the image `w * bind₁ φ a` of every axiom `a` of degree at most `D` is derivable from `G` in
degree `T * D + s`, then so is the image of every line derivable from `F` in degree `D`. -/
theorem pcDerivable_replay {F : Set (MvPolynomial σ (ZMod 2))}
    {G : Set (MvPolynomial τ (ZMod 2))} {T D s : ℕ}
    (φ : σ → MvPolynomial τ (ZMod 2)) (hφ : ∀ j, (φ j).totalDegree ≤ T)
    (w : MvPolynomial τ (ZMod 2)) (hw : w.totalDegree ≤ s)
    (hax : ∀ a ∈ F, a.totalDegree ≤ D → PCDerivable G (T * D + s) (w * bind₁ φ a))
    {p : MvPolynomial σ (ZMod 2)} (h : PCDerivable F D p) :
    PCDerivable G (T * D + s) (w * bind₁ φ p) := by
  induction h with
  | ax hp hdeg => exact hax _ hp hdeg
  | zero => simpa using PCDerivable.zero
  | add _ _ ih1 ih2 =>
    rw [map_add, mul_add]
    exact .add ih1 ih2
  | @mulX j p _ hdeg ih =>
    by_cases hp0 : p = 0
    · subst hp0
      simpa using PCDerivable.zero
    have hXp : (X j * p).totalDegree = 1 + p.totalDegree := by
      rw [totalDegree_mul_of_isDomain (X_ne_zero j) hp0, totalDegree_X]
    have hrw : w * bind₁ φ (X j * p) = φ j * (w * bind₁ φ p) := by
      rw [map_mul, bind₁_X_right]
      ring
    rw [hrw]
    have hb := totalDegree_bind₁_le φ hφ p
    have hwb : (w * bind₁ φ p).totalDegree ≤ s + T * p.totalDegree :=
      (totalDegree_mul _ _).trans (Nat.add_le_add hw hb)
    have hbound : (φ j).totalDegree + (w * bind₁ φ p).totalDegree ≤ T * D + s := by
      have h1 : T * (1 + p.totalDegree) ≤ T * D :=
        Nat.mul_le_mul_left _ (hXp ▸ hdeg)
      have h2 := hφ j
      rw [mul_add, mul_one] at h1
      omega
    have := pcDerivable_mul_left ih (φ j)
    rwa [max_eq_left hbound] at this

/-- A common zero of the bit pigeonhole system sends different pigeons to different holes. -/
theorem bitPHPSystem_injective {m l : ℕ} (a : Fin m × Fin l → ZMod 2)
    (ha : ∀ f ∈ bitPHPSystem m l, eval a f = 0) :
    Function.Injective (fun (i : Fin m) (t : Fin l) => a (i, t)) := by
  intro i i' hii
  by_contra hne
  have h := ha _ (Or.inr ⟨i, i', hne, rfl⟩)
  rw [map_prod] at h
  obtain ⟨t, -, ht⟩ := Finset.prod_eq_zero_iff.mp h
  have hEq : a (i, t) = a (i', t) := congrFun hii t
  simp only [map_add, map_one, eval_X, hEq] at ht
  generalize a (i', t) = c at ht
  revert ht; revert c; decide

/-- With more pigeons than holes, the bit pigeonhole system has no common zero. -/
theorem bitPHPSystem_no_common_zero {m l : ℕ} (hml : 2 ^ l < m) :
    ¬ ∃ a : Fin m × Fin l → ZMod 2, ∀ f ∈ bitPHPSystem m l, eval a f = 0 := by
  rintro ⟨a, ha⟩
  have := Fintype.card_le_of_injective _ (bitPHPSystem_injective a ha)
  simp at this
  omega

end PEqualNP.ProofComplexity.Helpers

-- ===== from SP293H/MomentExt.lean =====
/-!
# Helpers: extending consistent moment families on partial matchings

Rows `ι`, columns `κ`. A partial matching is a finite set of cells with distinct rows and
distinct columns. This file proves, with no topology, the filling statement behind the
extension of `k`-consistent families of `ZMod 2` values on partial matchings.

Plan (all sums are over `ZMod 2`):

* `bd c T = ∑ v ∉ T, c (insert v T)` for any function `c` on finite sets, `bd_bd`;
* `Exact K k`: every function supported on the `k`-element members of `K` with `bd c = 0`
  is `bd g` for a `g` supported on the `(k+1)`-element members of `K`;
* `exact_of_cone` (a family closed under inserting one fixed vertex is exact everywhere),
  `exact_union` (two-piece gluing), `exact_zero_of_vertex`;
* three families of matchings: `D R C` (cells in `R × C`), `G R C A` (in `R × C`, missing a
  column of `A`), `S R C i B` (in `R × C`, extendable by a cell `(i, j)` with `j ∈ B`);
* `exact_D`: `Exact (D R C) k` when `k + 1 ≤ |R|` and `|R| + k ≤ |C|`;
* `consistent_extend`: the extension statement for `2 * k + 1 ≤ N`.
-/

namespace PEqualNP.ProofComplexity.Helpers.MomentExt

open Finset

set_option linter.unusedSectionVars false

section Generic

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The boundary of a function on finite sets: sum over the ways to add one new element. -/
def bd (c : Finset V → ZMod 2) (T : Finset V) : ZMod 2 := ∑ v ∈ Tᶜ, c (insert v T)
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/61acf354c185/sp293/no_fixed_D.lean · wm__gh_jkivilin_21bf6991_1

private theorem wm__gh_jkivilin_21bf6991_1 : True := trivial

theorem bd_add (c d : Finset V → ZMod 2) : bd (c + d) = bd c + bd d := by
  funext T
  simp [bd, Finset.sum_add_distrib]

theorem bd_zero : bd (0 : Finset V → ZMod 2) = 0 := by
  funext T
  simp [bd]

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

theorem bd_bd (c : Finset V → ZMod 2) : bd (bd c) = 0 := by
  funext T
  have h1 : bd (bd c) T
      = ∑ p ∈ (Tᶜ ×ˢ Tᶜ).filter (fun p => p.2 ≠ p.1), c (insert p.2 (insert p.1 T)) := by
    rw [Finset.sum_filter, Finset.sum_product]
    unfold bd
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [mem_compl, mem_insert, not_or, mem_filter]
    tauto
  rw [h1]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p _
    rw [Finset.insert_comm p.1 p.2 T]
    exact zmod2_add_self _
  · intro p hp _ h
    have := (mem_filter.mp hp).2
    exact this (congrArg Prod.fst h)
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, fun h => hp.2 h.symm⟩
  · intro p _
    rfl

/-- `c` is supported on the members of `K` with exactly `k` elements. -/
def IsChain (K : Finset V → Prop) (k : ℕ) (c : Finset V → ZMod 2) : Prop :=
  ∀ T, c T ≠ 0 → K T ∧ T.card = k

/-- Every `k`-chain of `K` with zero boundary is the boundary of a `(k+1)`-chain of `K`. -/
def Exact (K : Finset V → Prop) (k : ℕ) : Prop :=
  ∀ c, IsChain K k c → bd c = 0 → ∃ g, IsChain K (k + 1) g ∧ bd g = c

/-- Closed under subsets. -/
def DownClosed (K : Finset V → Prop) : Prop := ∀ S T, S ⊆ T → K T → K S

theorem IsChain.add {K : Finset V → Prop} {k : ℕ} {c d : Finset V → ZMod 2}
    (hc : IsChain K k c) (hd : IsChain K k d) : IsChain K k (c + d) := by
  intro T hT
  by_cases h : c T = 0
  · apply hd T
    intro h'
    apply hT
    simp [h, h']
  · exact hc T h

theorem IsChain.mono {K L : Finset V → Prop} {k : ℕ} {c : Finset V → ZMod 2}
    (hc : IsChain K k c) (h : ∀ T, K T → L T) : IsChain L k c :=
  fun T hT => ⟨h T (hc T hT).1, (hc T hT).2⟩

theorem IsChain.bd {K : Finset V → Prop} {k : ℕ} {c : Finset V → ZMod 2}
    (hK : DownClosed K) (hc : IsChain K (k + 1) c) : IsChain K k (bd c) := by
  intro T hT
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  obtain ⟨h1, h2⟩ := hc _ hne
  refine ⟨hK _ _ (Finset.subset_insert v T) h1, ?_⟩
  rw [Finset.card_insert_of_notMem (mem_compl.mp hv)] at h2
  omega

theorem exact_congr {K L : Finset V → Prop} {k : ℕ} (h : ∀ T, K T ↔ L T) (hK : Exact K k) :
    Exact L k := by
  have : K = L := funext fun T => propext (h T)
  rwa [← this]

/-- A family closed under inserting a fixed element `v` is exact at every size. -/
theorem exact_of_cone {K : Finset V → Prop} (v : V) (hv : ∀ T, K T → K (insert v T)) (k : ℕ) :
    Exact K k := by
  intro c hc hbd
  refine ⟨fun U => if v ∈ U then c (U.erase v) else 0, ?_, ?_⟩
  · intro U hU
    by_cases hvU : v ∈ U
    · simp only [hvU, ite_true] at hU
      obtain ⟨h1, h2⟩ := hc _ hU
      have := hv _ h1
      rw [Finset.insert_erase hvU] at this
      refine ⟨this, ?_⟩
      rw [Finset.card_erase_of_mem hvU] at h2
      have := Finset.card_pos.mpr ⟨v, hvU⟩
      omega
    · simp [hvU] at hU
  · funext T
    by_cases hvT : v ∈ T
    · have h0 : bd c (T.erase v) = 0 := by rw [hbd]; rfl
      unfold bd at h0 ⊢
      have hc' : (T.erase v)ᶜ = insert v Tᶜ := by
        ext x
        simp only [mem_compl, mem_erase, mem_insert]
        by_cases hx : x = v
        · simp [hx]
        · simp [hx]
      rw [hc', Finset.sum_insert (by simpa using hvT), Finset.insert_erase hvT] at h0
      have h2 : ∑ u ∈ Tᶜ, (if v ∈ insert u T then c ((insert u T).erase v) else 0)
          = ∑ u ∈ Tᶜ, c (insert u (T.erase v)) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have huv : u ≠ v := fun h => (mem_compl.mp hu) (h ▸ hvT)
        rw [Finset.erase_insert_of_ne huv]
        simp [hvT]
      rw [h2]
      have h3 := zmod2_add_self (c T)
      linear_combination h0 - h3
    · unfold bd
      rw [Finset.sum_eq_single v]
      · simp [hvT]
      · intro u _ huv
        have : v ∉ insert u T := by
          simp only [mem_insert, not_or]
          exact ⟨fun h => huv h.symm, hvT⟩
        simp [this]
      · intro h
        exact absurd (mem_compl.mpr hvT) h

/-- A family with a one-element member is exact at size zero. -/
theorem exact_zero_of_vertex {K : Finset V → Prop} (v : V) (hv : K {v}) : Exact K 0 := by
  intro c hc _
  refine ⟨fun U => if U = {v} then c ∅ else 0, ?_, ?_⟩
  · intro U hU
    by_cases h : U = {v}
    · subst h
      exact ⟨hv, by simp⟩
    · simp [h] at hU
  · funext T
    by_cases hT : T = ∅
    · subst hT
      unfold bd
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv
        have : ({u} : Finset V) ≠ {v} := fun h => huv (Finset.singleton_injective h)
        simp [this]
      · intro h
        simp at h
    · have hcT : c T = 0 := by
        by_contra h
        exact hT (Finset.card_eq_zero.mp (hc T h).2)
      rw [hcT]
      unfold bd
      refine Finset.sum_eq_zero fun u hu => ?_
      have : insert u T ≠ {v} := by
        intro h
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hT
        have h1 : x ∈ insert u T := mem_insert_of_mem hx
        have h2 : u ∈ insert u T := mem_insert_self u T
        rw [h] at h1 h2
        rw [mem_singleton] at h1 h2
        exact (mem_compl.mp hu) (h2 ▸ h1 ▸ hx)
      simp [this]

/-- Two-piece gluing: exactness of the pieces and of their intersection one size lower. -/
theorem exact_union {A B : Finset V → Prop} (hA : DownClosed A) (hB : DownClosed B) {k : ℕ}
    (hAB : Exact (fun T => A T ∧ B T) k) (hAe : Exact A (k + 1)) (hBe : Exact B (k + 1)) :
    Exact (fun T => A T ∨ B T) (k + 1) := by
  classical
  intro c hc hbd
  set cA : Finset V → ZMod 2 := fun T => if A T then c T else 0 with hcA
  set cB : Finset V → ZMod 2 := fun T => if A T then 0 else c T with hcB
  have hsum : c = cA + cB := by
    funext T
    by_cases h : A T <;> simp [hcA, hcB, h]
  have hchA : IsChain A (k + 1) cA := by
    intro T hT
    by_cases h : A T
    · simp only [hcA, h, ite_true] at hT
      exact ⟨h, (hc T hT).2⟩
    · simp [hcA, h] at hT
  have hchB : IsChain B (k + 1) cB := by
    intro T hT
    by_cases h : A T
    · simp [hcB, h] at hT
    · simp only [hcB, h, ite_false] at hT
      obtain ⟨h1, h2⟩ := hc T hT
      exact ⟨h1.resolve_left h, h2⟩
  have hbdeq : bd cB = bd cA := by
    have h1 : bd cA + bd cB = 0 := by rw [← bd_add, ← hsum, hbd]
    funext T
    have h2 := congrFun h1 T
    have h3 := zmod2_add_self (bd cA T)
    simp only [Pi.add_apply, Pi.zero_apply] at h2
    linear_combination h2 - h3
  have hche : IsChain (fun T => A T ∧ B T) k (bd cA) := by
    intro T hT
    have h1 := IsChain.bd hA hchA T hT
    have h2 := IsChain.bd hB hchB T (by rw [hbdeq]; exact hT)
    exact ⟨⟨h1.1, h2.1⟩, h1.2⟩
  obtain ⟨f, hf, hbf⟩ := hAB (bd cA) hche (bd_bd cA)
  have hself : ∀ x : Finset V → ZMod 2, x + x = 0 := fun x => by
    funext T
    exact zmod2_add_self (x T)
  obtain ⟨gA, hgA, hbgA⟩ := hAe (cA + f) (hchA.add (hf.mono fun T h => h.1))
    (by rw [bd_add, hbf]; exact hself _)
  obtain ⟨gB, hgB, hbgB⟩ := hBe (cB + f) (hchB.add (hf.mono fun T h => h.2))
    (by rw [bd_add, hbf, hbdeq]; exact hself _)
  refine ⟨gA + gB, (hgA.mono fun T h => Or.inl h).add (hgB.mono fun T h => Or.inr h), ?_⟩
  rw [bd_add, hbgA, hbgB, hsum]
  have := hself f
  calc cA + f + (cB + f) = cA + cB + (f + f) := by abel
    _ = cA + cB := by rw [this, add_zero]

end Generic

section Matching

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

/-- Distinct cells lie in distinct rows and distinct columns. -/
def IsMatching (T : Finset (ι × κ)) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, (p.1 = q.1 → p = q) ∧ (p.2 = q.2 → p = q)

/-- Matchings with rows in `R` and columns in `C`. -/
def D (R : Finset ι) (C : Finset κ) (T : Finset (ι × κ)) : Prop :=
  IsMatching T ∧ ∀ p ∈ T, p.1 ∈ R ∧ p.2 ∈ C

/-- Matchings in `R × C` that leave some column of `A` unused. -/
def G (R : Finset ι) (C : Finset κ) (A : Finset κ) (T : Finset (ι × κ)) : Prop :=
  D R C T ∧ ∃ j ∈ A, ∀ p ∈ T, p.2 ≠ j

/-- Sets `T` such that adding the cell `(i, j)` for some `j ∈ B` gives a matching in `R × C`. -/
def S (R : Finset ι) (C : Finset κ) (i : ι) (B : Finset κ) (T : Finset (ι × κ)) : Prop :=
  ∃ j ∈ B, D R C (insert (i, j) T)

variable {R : Finset ι} {C A B : Finset κ} {i : ι} {j : κ} {T : Finset (ι × κ)}

theorem D_down : DownClosed (D R C) := fun _ _ h hT =>
  ⟨fun p hp q hq => hT.1 p (h hp) q (h hq), fun p hp => hT.2 p (h hp)⟩

theorem G_down : DownClosed (G R C A) := fun _ _ h hT => by
  obtain ⟨hD, j, hj, hfree⟩ := hT
  exact ⟨D_down _ _ h hD, j, hj, fun p hp => hfree p (h hp)⟩

theorem S_down : DownClosed (S R C i B) := fun _ _ h hT => by
  obtain ⟨j, hj, hD⟩ := hT
  exact ⟨j, hj, D_down _ _ (insert_subset_insert _ h) hD⟩

theorem D_empty : D R C (∅ : Finset (ι × κ)) :=
  ⟨fun p hp => absurd hp (notMem_empty p), fun p hp => absurd hp (notMem_empty p)⟩

theorem D_insert (hT : D R C T) (hi : i ∈ R) (hj : j ∈ C) (hrow : ∀ p ∈ T, p.1 ≠ i)
    (hcol : ∀ p ∈ T, p.2 ≠ j) : D R C (insert (i, j) T) := by
  refine ⟨?_, ?_⟩
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/61acf354c185/sp293/no_fixed_D.lean · wm__gh_jkivilin_21bf6991_2
  · intro p hp q hq
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun h => absurd h.symm (hrow q hq), fun h => absurd h.symm (hcol q hq)⟩
    · exact ⟨fun h => absurd h (hrow p hp), fun h => absurd h (hcol p hp)⟩
    · exact hT.1 p hp q hq
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨hi, hj⟩
    · exact hT.2 p hp

private theorem wm__gh_jkivilin_21bf6991_2 : True := trivial

theorem D_insert_free (h : D R C (insert (i, j) T)) (hn : (i, j) ∉ T) :
    (∀ p ∈ T, p.1 ≠ i) ∧ (∀ p ∈ T, p.2 ≠ j) := by
  refine ⟨fun p hp hpi => ?_, fun p hp hpj => ?_⟩
  · have := (h.1 p (mem_insert_of_mem hp) (i, j) (mem_insert_self _ _)).1 hpi
    exact hn (this ▸ hp)
  · have := (h.1 p (mem_insert_of_mem hp) (i, j) (mem_insert_self _ _)).2 hpj
    exact hn (this ▸ hp)

theorem D_singleton (hi : i ∈ R) (hj : j ∈ C) : D R C {(i, j)} := by
  have := D_insert (T := ∅) (D_empty (R := R) (C := C)) hi hj
    (fun p hp => absurd hp (notMem_empty p)) (fun p hp => absurd hp (notMem_empty p))
  simpa using this

theorem G_singleton : G R C {j} T ↔ D R (C.erase j) T := by
  constructor
  · rintro ⟨hD, j', hj', hfree⟩
    rw [mem_singleton] at hj'
    subst hj'
    exact ⟨hD.1, fun p hp => ⟨(hD.2 p hp).1, mem_erase.mpr ⟨hfree p hp, (hD.2 p hp).2⟩⟩⟩
  · intro hD
    exact ⟨⟨hD.1, fun p hp => ⟨(hD.2 p hp).1, (mem_erase.mp (hD.2 p hp).2).2⟩⟩, j,
      mem_singleton_self j, fun p hp => (mem_erase.mp (hD.2 p hp).2).1⟩

theorem G_insert : G R C (insert j A) T ↔ G R C A T ∨ G R C {j} T := by
  constructor
  · rintro ⟨hD, j', hj', hfree⟩
    rcases mem_insert.mp hj' with rfl | h
    · exact Or.inr ⟨hD, j', mem_singleton_self _, hfree⟩
    · exact Or.inl ⟨hD, j', h, hfree⟩
  · rintro (⟨hD, j', hj', hfree⟩ | ⟨hD, j', hj', hfree⟩)
    · exact ⟨hD, j', mem_insert_of_mem hj', hfree⟩
    · rw [mem_singleton] at hj'
      subst hj'
      exact ⟨hD, j', mem_insert_self _ _, hfree⟩

theorem G_inter : (G R C A T ∧ G R C {j} T) ↔ G R (C.erase j) A T := by
  constructor
  · rintro ⟨⟨_, j', hj', hfree⟩, h2⟩
    exact ⟨G_singleton.mp h2, j', hj', hfree⟩
  · rintro ⟨hD, j', hj', hfree⟩
    have h2 : G R C {j} T := G_singleton.mpr hD
    exact ⟨⟨h2.1, j', hj', hfree⟩, h2⟩

theorem S_insert : S R C i (insert j B) T ↔ S R C i B T ∨ S R C i {j} T := by
  constructor
  · rintro ⟨j', hj', hD⟩
    rcases mem_insert.mp hj' with rfl | h
    · exact Or.inr ⟨j', mem_singleton_self _, hD⟩
    · exact Or.inl ⟨j', h, hD⟩
  · rintro (⟨j', hj', hD⟩ | ⟨j', hj', hD⟩)
    · exact ⟨j', mem_insert_of_mem hj', hD⟩
    · rw [mem_singleton] at hj'
      subst hj'
      exact ⟨j', mem_insert_self _ _, hD⟩

theorem S_cone (h : S R C i {j} T) : S R C i {j} (insert (i, j) T) := by
  obtain ⟨j', hj', hD⟩ := h
  rw [mem_singleton] at hj'
  subst hj'
  exact ⟨j', mem_singleton_self _, by rwa [Finset.insert_idem]⟩

theorem S_inter (hi : i ∈ R) (hj : j ∈ C) (hB : B ⊆ C) (hjB : j ∉ B) :
    (S R C i B T ∧ S R C i {j} T) ↔ G (R.erase i) (C.erase j) B T := by
  constructor
  · rintro ⟨⟨j', hj', h1⟩, ⟨j'', hj'', h2⟩⟩
    rw [mem_singleton] at hj''
    subst hj''
    have hne : j' ≠ j'' := fun h => hjB (h ▸ hj')
    have hn1 : (i, j') ∉ T := by
      intro hmem
      have := (h2.1 (i, j') (mem_insert_of_mem hmem) (i, j'') (mem_insert_self _ _)).1 rfl
      exact hne (congrArg Prod.snd this)
    have hn2 : (i, j'') ∉ T := by
      intro hmem
      have := (h1.1 (i, j'') (mem_insert_of_mem hmem) (i, j') (mem_insert_self _ _)).1 rfl
      exact hne (congrArg Prod.snd this).symm
    obtain ⟨hr, hc1⟩ := D_insert_free h1 hn1
    obtain ⟨_, hc2⟩ := D_insert_free h2 hn2
    have hDT : D R C T := D_down _ _ (subset_insert _ _) h1
    exact ⟨⟨hDT.1, fun p hp => ⟨mem_erase.mpr ⟨hr p hp, (hDT.2 p hp).1⟩,
      mem_erase.mpr ⟨hc2 p hp, (hDT.2 p hp).2⟩⟩⟩, j', hj', hc1⟩
  · rintro ⟨hD, j', hj', hfree⟩
    have hDT : D R C T :=
      ⟨hD.1, fun p hp => ⟨(mem_erase.mp (hD.2 p hp).1).2, (mem_erase.mp (hD.2 p hp).2).2⟩⟩
    have hr : ∀ p ∈ T, p.1 ≠ i := fun p hp => (mem_erase.mp (hD.2 p hp).1).1
    have hc : ∀ p ∈ T, p.2 ≠ j := fun p hp => (mem_erase.mp (hD.2 p hp).2).1
    exact ⟨⟨j', hj', D_insert hDT hi (hB hj') hr hfree⟩,
      ⟨j, mem_singleton_self _, D_insert hDT hi hj hr hc⟩⟩

theorem IsMatching.card_image_fst (h : IsMatching T) : (T.image Prod.fst).card = T.card :=
  Finset.card_image_of_injOn fun p hp q hq hpq => (h p hp q hq).1 hpq

theorem IsMatching.card_image_snd (h : IsMatching T) : (T.image Prod.snd).card = T.card :=
  Finset.card_image_of_injOn fun p hp q hq hpq => (h p hp q hq).2 hpq

theorem D_iff_S (hi : i ∈ R) (hcard : R.card ≤ C.card) : D R C T ↔ S R C i C T := by
  constructor
  · intro hD
    by_cases h : ∃ p ∈ T, p.1 = i
    · obtain ⟨p, hp, hpi⟩ := h
      refine ⟨p.2, (hD.2 p hp).2, ?_⟩
      have : (i, p.2) = p := by rw [← hpi]
      rw [this, insert_eq_of_mem hp]
      exact hD
    · have h : ∀ p ∈ T, p.1 ≠ i := fun p hp hpi => h ⟨p, hp, hpi⟩
      have h1 : T.image Prod.fst ⊆ R.erase i := by
        intro r hr
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
        exact mem_erase.mpr ⟨h p hp, (hD.2 p hp).1⟩
      have h2 := Finset.card_le_card h1
      rw [hD.1.card_image_fst, Finset.card_erase_of_mem hi] at h2
      have h3 : 0 < R.card := Finset.card_pos.mpr ⟨i, hi⟩
      have h4 : (T.image Prod.snd).card < C.card := by
        rw [hD.1.card_image_snd]
        omega
      obtain ⟨j, hjC, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card h4
      exact ⟨j, hjC, D_insert hD hi hjC h fun p hp hpj => hj (mem_image.mpr ⟨p, hp, hpj⟩)⟩
  · rintro ⟨j, _, hD⟩
    exact D_down _ _ (subset_insert _ _) hD

theorem exact_D_zero (R : Finset ι) (C : Finset κ) (hR : 1 ≤ R.card) (hC : R.card ≤ C.card) :
    Exact (D R C) 0 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hR
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le hR hC)
  exact exact_zero_of_vertex (i, j) (D_singleton hi hj)

theorem exact_G_zero (R : Finset ι) (C A : Finset κ) (hA : A.Nonempty) (hR : 1 ≤ R.card)
    (hC : R.card + 1 ≤ C.card) : Exact (G R C A) 0 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hR
  obtain ⟨a, ha⟩ := hA
  have h1 : 0 < (C.erase a).card := by
    have := Finset.pred_card_le_card_erase (s := C) (a := a)
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h1
  obtain ⟨hja, hjC⟩ := mem_erase.mp hj
  refine exact_zero_of_vertex (i, j) ⟨D_singleton hi hjC, a, ha, fun p hp => ?_⟩
  rw [mem_singleton.mp hp]
  exact hja

theorem exact_S_succ (k : ℕ)
    (hG : ∀ (R : Finset ι) (C A : Finset κ), A.Nonempty → k + 1 ≤ R.card →
      R.card + k + 1 ≤ C.card → Exact (G R C A) k)
    (R : Finset ι) (C : Finset κ) (i : ι) (hi : i ∈ R) (hR : k + 2 ≤ R.card)
    (hC : R.card + (k + 1) ≤ C.card) (B : Finset κ) (hBne : B.Nonempty) :
    B ⊆ C → Exact (S R C i B) (k + 1) := by
  induction hBne using Finset.Nonempty.cons_induction with
  | singleton j => exact fun _ => exact_of_cone (i, j) (fun T h => S_cone h) (k + 1)
  | cons j B hjB hBne ih =>
    intro hsub
    rw [Finset.cons_eq_insert] at hsub ⊢
    have hjC : j ∈ C := hsub (mem_insert_self _ _)
    have hBC : B ⊆ C := fun x hx => hsub (mem_insert_of_mem hx)
    have hRe : (R.erase i).card = R.card - 1 := Finset.card_erase_of_mem hi
    have hCe : (C.erase j).card = C.card - 1 := Finset.card_erase_of_mem hjC
    refine exact_congr (fun T => S_insert.symm) (exact_union S_down S_down ?_ (ih hBC)
      (exact_of_cone (i, j) (fun T h => S_cone h) (k + 1)))
    exact exact_congr (fun T => (S_inter hi hjC hBC hjB).symm)
      (hG (R.erase i) (C.erase j) B hBne (by omega) (by omega))

theorem exact_D_succ (k : ℕ)
    (hG : ∀ (R : Finset ι) (C A : Finset κ), A.Nonempty → k + 1 ≤ R.card →
      R.card + k + 1 ≤ C.card → Exact (G R C A) k)
    (R : Finset ι) (C : Finset κ) (hR : k + 2 ≤ R.card) (hC : R.card + (k + 1) ≤ C.card) :
    Exact (D R C) (k + 1) := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  exact exact_congr (fun T => (D_iff_S hi (by omega)).symm)
    (exact_S_succ k hG R C i hi hR hC C hCne (Finset.Subset.refl C))

theorem exact_G_succ (k : ℕ)
    (hD : ∀ (R : Finset ι) (C : Finset κ), k + 2 ≤ R.card → R.card + (k + 1) ≤ C.card →
      Exact (D R C) (k + 1))
    (hG : ∀ (R : Finset ι) (C A : Finset κ), A.Nonempty → k + 1 ≤ R.card →
      R.card + k + 1 ≤ C.card → Exact (G R C A) k)
    (R : Finset ι) (C : Finset κ) (hR : k + 2 ≤ R.card) (hC : R.card + (k + 1) + 1 ≤ C.card)
    (A : Finset κ) (hA : A.Nonempty) : Exact (G R C A) (k + 1) := by
  have hCe : ∀ j, C.card - 1 ≤ (C.erase j).card := fun j => Finset.pred_card_le_card_erase
  have hone : ∀ j, Exact (G R C {j}) (k + 1) := fun j =>
    exact_congr (fun T => G_singleton.symm) (hD R (C.erase j) hR (by have := hCe j; omega))
  induction hA using Finset.Nonempty.cons_induction with
  | singleton j => exact hone j
  | cons j A hjA hAne ih =>
    rw [Finset.cons_eq_insert]
    refine exact_congr (fun T => G_insert.symm) (exact_union G_down G_down ?_ ih (hone j))
    exact exact_congr (fun T => G_inter.symm)
      (hG R (C.erase j) A hAne (by omega) (by have := hCe j; omega))

/-- Joint induction on the size `k`. -/
theorem exact_D_G (k : ℕ) :
    (∀ (R : Finset ι) (C : Finset κ), k + 1 ≤ R.card → R.card + k ≤ C.card → Exact (D R C) k) ∧
    (∀ (R : Finset ι) (C A : Finset κ), A.Nonempty → k + 1 ≤ R.card →
      R.card + k + 1 ≤ C.card → Exact (G R C A) k) := by
  induction k with
  | zero =>
    exact ⟨fun R C hR hC => exact_D_zero R C (by omega) (by omega),
      fun R C A hA hR hC => exact_G_zero R C A hA (by omega) (by omega)⟩
  | succ k ih =>
    have hD := fun R C hR hC => exact_D_succ k ih.2 R C hR hC
    exact ⟨hD, fun R C A hA hR hC => exact_G_succ k hD ih.2 R C hR hC A hA⟩

/-- The filling statement: on a board with `|R| + k ≤ |C|` and `k + 1 ≤ |R|`, every function on
`k`-cell matchings whose boundary vanishes is the boundary of a function on `(k+1)`-cell
matchings. -/
theorem exact_D (k : ℕ) (R : Finset ι) (C : Finset κ) (hR : k + 1 ≤ R.card)
    (hC : R.card + k ≤ C.card) : Exact (D R C) k :=
  (exact_D_G k).1 R C hR hC

end Matching

section Extension

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

/-- The columns not used by `T`. -/
def freeCols (T : Finset (ι × κ)) : Finset κ := univ.filter fun j => ∀ p ∈ T, p.2 ≠ j

/-- `z` satisfies the missing-row equations at every matching with fewer than `k` cells. -/
def Consistent (k : ℕ) (z : Finset (ι × κ) → ZMod 2) : Prop :=
  ∀ T, IsMatching T → T.card < k → ∀ i, (∀ p ∈ T, p.1 ≠ i) →
    z T = ∑ j ∈ freeCols T, z (insert (i, j) T)

theorem mem_freeCols {T : Finset (ι × κ)} {j : κ} : j ∈ freeCols T ↔ ∀ p ∈ T, p.2 ≠ j := by
  simp [freeCols]

/-- The boundary at a matching `T` of a function supported on matchings with rows in `S`:
only cells in an unused row of `S` and an unused column contribute. -/
theorem bd_rows {S : Finset ι} {g : Finset (ι × κ) → ZMod 2} {T : Finset (ι × κ)}
    (hg : ∀ U, g U ≠ 0 → D S (univ : Finset κ) U) :
    bd g T = ∑ r ∈ S \ T.image Prod.fst, ∑ j ∈ freeCols T, g (insert (r, j) T) := by
  rw [← Finset.sum_product (s := S \ T.image Prod.fst) (t := freeCols T)
    (f := fun v => g (insert v T))]
  unfold bd
  symm
  refine Finset.sum_subset ?_ ?_
  · intro v hv
    rw [mem_product, mem_sdiff] at hv
    rw [mem_compl]
    exact fun hvT => hv.1.2 (mem_image_of_mem _ hvT)
  · intro v hv hnot
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/61acf354c185/sp293/no_fixed_D.lean · wm__gh_jkivilin_21bf6991_3
    by_contra hne
    have hD := hg _ hne
    obtain ⟨hr, hc⟩ := D_insert_free (i := v.1) (j := v.2) hD (mem_compl.mp hv)
    apply hnot
    rw [mem_product, mem_sdiff]
    refine ⟨⟨(hD.2 v (mem_insert_self _ _)).1, fun hmem => ?_⟩, mem_freeCols.mpr hc⟩
    obtain ⟨p, hp, hpv⟩ := mem_image.mp hmem
    exact hr p hp hpv

/-- Extension of consistent families: with at least `2 * k + 1` columns, every `k`-consistent
family of values in `ZMod 2` agrees on all sets with at most `k` cells with a
`(k + 1)`-consistent family. The number of rows is arbitrary. -/
theorem consistent_extend (k : ℕ) (hN : 2 * k + 1 ≤ Fintype.card κ)
    (z : Finset (ι × κ) → ZMod 2) (hz : Consistent k z) :
    ∃ z' : Finset (ι × κ) → ZMod 2, Consistent (k + 1) z' ∧ ∀ T, T.card ≤ k → z' T = z T := by
  classical
  set cS : Finset ι → Finset (ι × κ) → ZMod 2 := fun S T =>
    if D S (univ : Finset κ) T ∧ T.card = k then z T else 0 with hcS
  have hchain : ∀ S, IsChain (D S (univ : Finset κ)) k (cS S) := by
    intro S T hT
    by_cases h : D S (univ : Finset κ) T ∧ T.card = k
    · exact h
    · simp [hcS, h] at hT
  have hcycle : ∀ S : Finset ι, S.card = k + 1 → bd (cS S) = 0 := by
    intro S hS
    funext T
    by_cases h : D S (univ : Finset κ) T ∧ T.card + 1 = k
    · obtain ⟨hD, hcard⟩ := h
      rw [bd_rows (fun U hU => ((hchain S) U hU).1)]
      have hinner : ∀ r ∈ S \ T.image Prod.fst,
          ∑ j ∈ freeCols T, cS S (insert (r, j) T) = z T := by
        intro r hr
        rw [mem_sdiff] at hr
        have hrow : ∀ p ∈ T, p.1 ≠ r := fun p hp hpr => hr.2 (mem_image.mpr ⟨p, hp, hpr⟩)
        rw [hz T hD.1 (by omega) r hrow]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hcol := mem_freeCols.mp hj
        have hnot : (r, j) ∉ T := fun hmem => hcol _ hmem rfl
        have h1 : D S (univ : Finset κ) (insert (r, j) T) :=
          D_insert hD hr.1 (mem_univ j) hrow hcol
        have h2 : (insert (r, j) T).card = k := by
          rw [Finset.card_insert_of_notMem hnot]; exact hcard
        simp [hcS, h1, h2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const]
      have hsub : T.image Prod.fst ⊆ S := by
        intro r hr
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
        exact (hD.2 p hp).1
      have hc2 : (S \ T.image Prod.fst).card = 2 := by
        rw [Finset.card_sdiff_of_subset hsub, hD.1.card_image_fst]
        omega
      rw [hc2, Pi.zero_apply, two_nsmul]
      exact zmod2_add_self _
    · unfold bd
      rw [Pi.zero_apply]
      refine Finset.sum_eq_zero fun v hv => ?_
      by_contra hne
      obtain ⟨h1, h2⟩ := hchain S _ hne
      rw [Finset.card_insert_of_notMem (mem_compl.mp hv)] at h2
      exact h ⟨D_down _ _ (subset_insert _ _) h1, h2⟩
  have key : ∀ S : Finset ι, ∃ g : Finset (ι × κ) → ZMod 2, S.card = k + 1 →
      IsChain (D S (univ : Finset κ)) (k + 1) g ∧ bd g = cS S := by
    intro S
    by_cases hS : S.card = k + 1
    · obtain ⟨g, hg⟩ := exact_D k S (univ : Finset κ) (by omega)
        (by rw [Finset.card_univ]; omega) (cS S) (hchain S) (hcycle S hS)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose y hy using key
  refine ⟨fun T => if T.card ≤ k then z T else y (T.image Prod.fst) T, ?_, ?_⟩
  · intro T hT hcard i hrow
    have hins : ∀ j ∈ freeCols T, (insert (i, j) T).card = T.card + 1 := by
      intro j hj
      exact Finset.card_insert_of_notMem fun hmem => mem_freeCols.mp hj _ hmem rfl
    have hTk : T.card ≤ k := by omega
    simp only [hTk, ite_true]
    rcases Nat.lt_or_ge T.card k with hlt | hge
    · rw [hz T hT hlt i hrow]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : (insert (i, j) T).card ≤ k := by rw [hins j hj]; omega
      simp [this]
    · have hTcard : T.card = k := by omega
      set S := insert i (T.image Prod.fst) with hSdef
      have hiS : i ∉ T.image Prod.fst := by
        intro hmem
        obtain ⟨p, hp, hpi⟩ := mem_image.mp hmem
        exact hrow p hp hpi
      have hScard : S.card = k + 1 := by
        rw [hSdef, Finset.card_insert_of_notMem hiS, hT.card_image_fst, hTcard]
      obtain ⟨hych, hybd⟩ := hy S hScard
      have hDT : D S (univ : Finset κ) T :=
        ⟨hT, fun p hp => ⟨mem_insert_of_mem (mem_image_of_mem _ hp), mem_univ _⟩⟩
      have h1 : bd (y S) T = z T := by
        rw [hybd]
        simp [hcS, hDT, hTcard]
      rw [bd_rows (fun U hU => (hych U hU).1)] at h1
      have h2 : S \ T.image Prod.fst = {i} := by
        ext r
        simp only [hSdef, mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h | h, hn⟩
          · exact h
          · exact absurd h hn
        · rintro rfl
          exact ⟨Or.inl rfl, hiS⟩
      rw [h2, Finset.sum_singleton] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : ¬ (insert (i, j) T).card ≤ k := by rw [hins j hj]; omega
      simp only [this, ite_false]
      rw [Finset.image_insert]
  · intro T hT
    simp [hT]

/-- The board with `m` rows and `N` columns, `2 * k + 1 ≤ N`, any `m`. -/
theorem consistent_extend_fin (m N k : ℕ) (hN : 2 * k + 1 ≤ N)
    (z : Finset (Fin m × Fin N) → ZMod 2) (hz : Consistent k z) :
    ∃ z' : Finset (Fin m × Fin N) → ZMod 2,
      Consistent (k + 1) z' ∧ ∀ T, T.card ≤ k → z' T = z T :=
  consistent_extend k (by simpa using hN) z hz

end Extension

end PEqualNP.ProofComplexity.Helpers.MomentExt

-- ===== from SP293H/MomentReduction.lean =====
/-!
# Helpers: reduction of the polynomial calculus degree bound for the functional pigeonhole
principle to a statement about moments of partial matchings

The file reduces the statement "the functional pigeonhole system has no polynomial calculus
refutation of degree `B` over `ZMod 2`" to a purely combinatorial statement, `MomentExt`,
about families of values in `ZMod 2` indexed by partial matchings.

* `staticSpan F k`: the linear span of the monomial multiples of the polynomials of `F` of
  total degree at most `k` (the static, Nullstellensatz style, closure in degree `k`).
* `pcDerivable_mem_staticSpan`: if `staticSpan F (k + 1)` meets the polynomials of degree at
  most `k` inside `staticSpan F k` for every `k < B`, every line derivable in degree `B` is in
  `staticSpan F B`.
* `IsPartialMatching`, `MomentConsistent`, `MomentExt`: the combinatorial notions.
* `momentFunctional z`: the linear functional attached to a family `z`; it vanishes on
  `staticSpan (funPHPSystem m N) k` when `z` is `k`-consistent
  (`momentFunctional_staticSpan`).
* `momentConsistent_of_dual`, `dual_eq_momentFunctional`: conversely, every linear functional
  that vanishes on the static span of degree `k` agrees, on polynomials of degree at most
  `k`, with the functional of a `k`-consistent family.
* `staticSpan_funPHP_inter`: the extension property `MomentExt m N k` gives the intersection
  property at level `k`.
* `no_pc_refutation_of_momentExt`: the reduction.
* `momentExt_zero`, `not_momentExt_zero_of_no_holes`, `not_momentExt_two_one_one`: sanity
  checks on `MomentExt`.
-/

namespace PEqualNP.ProofComplexity.Helpers

open MvPolynomial

/-! ### The static span and the passage from derivations to the static span -/

section Static

variable {σ : Type}

/-- The static span of degree `k`: the linear span of the products `monomial a 1 * f` with
`f` in `F` whose total degree is at most `k`. -/
noncomputable def staticSpan (F : Set (MvPolynomial σ (ZMod 2))) (k : ℕ) :
    Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)) :=
  Submodule.span (ZMod 2)
    {q | ∃ (a : σ →₀ ℕ) (f : MvPolynomial σ (ZMod 2)),
      f ∈ F ∧ (monomial a 1 * f).totalDegree ≤ k ∧ q = monomial a 1 * f}

private theorem wm__gh_jkivilin_21bf6991_3 : True := trivial

theorem monomial_one_mul_X (a : σ →₀ ℕ) (v : σ) :
    monomial a (1 : ZMod 2) * X v = monomial (a + Finsupp.single v 1) 1 := by
  rw [X, monomial_mul_monomial, mul_one]

/-- The total degree of a monomial with coefficient one is the degree of its exponent. -/
theorem totalDegree_monomial_one (a : σ →₀ ℕ) :
    (monomial a (1 : ZMod 2)).totalDegree = a.degree := by
  rw [totalDegree_monomial _ one_ne_zero]
  rfl

/-- A variable times a member of the static span of degree `k` is in the static span of
degree `k + 1`. -/
theorem X_mul_mem_staticSpan {F : Set (MvPolynomial σ (ZMod 2))} {k : ℕ} (j : σ)
    {g : MvPolynomial σ (ZMod 2)} (hg : g ∈ staticSpan F k) :
    X j * g ∈ staticSpan F (k + 1) := by
  induction hg using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨a, f, hf, hdeg, rfl⟩ := hq
    have heq : X j * (monomial a 1 * f) =
        monomial (a + Finsupp.single j 1) (1 : ZMod 2) * f := by
      rw [← monomial_one_mul_X]
      ring
    refine Submodule.subset_span ⟨a + Finsupp.single j 1, f, hf, ?_, heq⟩
    rw [← heq]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    omega
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hx

/-- From the dynamic calculus to the static span. If, for every `k < B`, the members of the
static span of degree `k + 1` that have degree at most `k` are in the static span of degree
`k`, then every line derivable in degree `B` is in the static span of degree `B`. -/
theorem pcDerivable_mem_staticSpan {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (hint : ∀ k < B, ∀ p, p ∈ staticSpan F (k + 1) → p.totalDegree ≤ k → p ∈ staticSpan F k)
    {p : MvPolynomial σ (ZMod 2)} (h : PCDerivable F B p) : p ∈ staticSpan F B := by
  induction h with
  | @ax p hp hdeg =>
    exact Submodule.subset_span ⟨0, p, hp, by simpa using hdeg, by simp⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | @mulX j p _ hdeg ih =>
    by_cases hp0 : p = 0
    · subst hp0
      simp
    have hXp : (X j * p).totalDegree = 1 + p.totalDegree := by
      rw [totalDegree_mul_of_isDomain (X_ne_zero j) hp0, totalDegree_X]
    obtain ⟨k, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
    exact X_mul_mem_staticSpan j (hint k (Nat.lt_succ_self k) p ih (by omega))

/-- Under the intersection property, a constant in the static span of degree `B` is in the
static span of degree `0`. -/
theorem one_mem_staticSpan_zero {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (hint : ∀ k < B, ∀ p, p ∈ staticSpan F (k + 1) → p.totalDegree ≤ k → p ∈ staticSpan F k)
    (h : (1 : MvPolynomial σ (ZMod 2)) ∈ staticSpan F B) :
    (1 : MvPolynomial σ (ZMod 2)) ∈ staticSpan F 0 := by
  induction B with
  | zero => exact h
  | succ k ih =>
    exact ih (fun k' hk' => hint k' (by omega)) (hint k (by omega) 1 h (by simp))

/-- Two linear functionals that agree on the monomials of degree at most `k` agree on the
polynomials of total degree at most `k`. -/
theorem dual_eq_of_monomial_eq {k : ℕ}
    (f g : MvPolynomial σ (ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (h : ∀ a : σ →₀ ℕ, a.degree ≤ k → f (monomial a 1) = g (monomial a 1))
    (p : MvPolynomial σ (ZMod 2)) (hp : p.totalDegree ≤ k) : f p = g p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hm : monomial a (p.coeff a) = p.coeff a • monomial a (1 : ZMod 2) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, map_smul, h a ((le_totalDegree ha).trans hp)]
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/61acf354c185/sp293/no_fixed_D.lean · wm__gh_jkivilin_21bf6991_4

private theorem wm__gh_jkivilin_21bf6991_4 : True := trivial

theorem support_add_single_one [DecidableEq σ] (a : σ →₀ ℕ) (v : σ) :
    (a + Finsupp.single v 1).support = insert v a.support := by
  ext u
  by_cases h : v = u
  · subst h
    simp
  · simp [Ne.symm h]

theorem card_support_le_degree (a : σ →₀ ℕ) : a.support.card ≤ a.degree := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)

end Static

/-! ### Partial matchings, consistent moment families, the extension property -/

section Matching

variable {m N : ℕ}

/-- A partial matching: a finite set of pairs (row, column) in which different pairs have
different rows and different columns. -/
def IsPartialMatching (T : Finset (Fin m × Fin N)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, (a.1 = b.1 ∨ a.2 = b.2) → a = b

/-- A family `z` of values in `ZMod 2` is `k`-consistent if, for every partial matching `T`
with fewer than `k` pairs and every row `i` not used by `T`, the value at `T` is the sum,
over the columns `j` not used by `T`, of the values at `insert (i, j) T`. Only the values of
`z` at partial matchings with at most `k` pairs matter. -/
def MomentConsistent (m N k : ℕ) (z : Finset (Fin m × Fin N) → ZMod 2) : Prop :=
  ∀ T : Finset (Fin m × Fin N), IsPartialMatching T → T.card < k →
    ∀ i : Fin m, (∀ a ∈ T, a.1 ≠ i) →
      z T = ∑ j ∈ Finset.univ.filter (fun j : Fin N => ∀ a ∈ T, a.2 ≠ j), z (insert (i, j) T)

/-- The extension property at level `k`: every `k`-consistent family agrees, on the partial
matchings with at most `k` pairs, with a `(k + 1)`-consistent family. -/
def MomentExt (m N k : ℕ) : Prop :=
  ∀ z : Finset (Fin m × Fin N) → ZMod 2, MomentConsistent m N k z →
    ∃ z' : Finset (Fin m × Fin N) → ZMod 2, MomentConsistent m N (k + 1) z' ∧
      ∀ T : Finset (Fin m × Fin N), IsPartialMatching T → T.card ≤ k → z' T = z T

theorem isPartialMatching_empty : IsPartialMatching (∅ : Finset (Fin m × Fin N)) := by
  intro a ha
  simp at ha

theorem IsPartialMatching.mono {S T : Finset (Fin m × Fin N)} (hT : IsPartialMatching T)
    (hST : S ⊆ T) : IsPartialMatching S :=
  fun a ha b hb h => hT a (hST ha) b (hST hb) h

/-- Adding a pair in an unused row keeps a partial matching exactly when the column is
unused. -/
theorem isPartialMatching_insert_iff {S : Finset (Fin m × Fin N)} (hS : IsPartialMatching S)
    {i : Fin m} (hrow : ∀ a ∈ S, a.1 ≠ i) (j : Fin N) :
    IsPartialMatching (insert (i, j) S) ↔ ∀ a ∈ S, a.2 ≠ j := by
  constructor
  · intro h a ha haj
    have := h a (Finset.mem_insert_of_mem ha) (i, j) (Finset.mem_insert_self _ _) (Or.inr haj)
    exact hrow a ha (by rw [this])
  · intro hcol a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    · rfl
    · rcases hab with h | h
      · exact absurd h.symm (hrow b hb')
      · exact absurd h.symm (hcol b hb')
    · rcases hab with h | h
      · exact absurd h (hrow a ha')
      · exact absurd h (hcol a ha')
    · exact hS a ha' b hb' hab

/-- Adding a second pair in a used row destroys a partial matching. -/
theorem not_isPartialMatching_insert {S : Finset (Fin m × Fin N)} {i : Fin m} {j j0 : Fin N}
    (h0 : (i, j0) ∈ S) (hj : j ≠ j0) : ¬ IsPartialMatching (insert (i, j) S) := by
  intro h
  have := h (i, j) (Finset.mem_insert_self _ _) (i, j0) (Finset.mem_insert_of_mem h0)
    (Or.inl rfl)
  exact hj (congrArg Prod.snd this)

open Classical in
/-- The weight of a set of pairs under a family `z`: the value of `z` at a partial matching,
and zero at a set that is not a partial matching. -/
noncomputable def momentWeight (z : Finset (Fin m × Fin N) → ZMod 2)
    (S : Finset (Fin m × Fin N)) : ZMod 2 :=
  if IsPartialMatching S then z S else 0

theorem momentWeight_of_not {z : Finset (Fin m × Fin N) → ZMod 2}
    {S : Finset (Fin m × Fin N)} (h : ¬ IsPartialMatching S) : momentWeight z S = 0 :=
  ite_eq_right h

theorem momentWeight_of_matching {z : Finset (Fin m × Fin N) → ZMod 2}
    {S : Finset (Fin m × Fin N)} (h : IsPartialMatching S) : momentWeight z S = z S :=
  ite_eq_left h

/-- The row identity for weights: for a `k`-consistent family, the weights of the sets
`insert (i, j) S` over all columns `j` sum to the weight of `S`, as soon as `S` has fewer
than `k` pairs when it is a partial matching. -/
theorem momentWeight_row_sum {z : Finset (Fin m × Fin N) → ZMod 2} {k : ℕ}
    (hz : MomentConsistent m N k z) (S : Finset (Fin m × Fin N))
    (hS : IsPartialMatching S → S.card < k) (i : Fin m) :
    ∑ j : Fin N, momentWeight z (insert (i, j) S) = momentWeight z S := by
  by_cases hM : IsPartialMatching S
  · by_cases hrow : ∀ a ∈ S, a.1 ≠ i
    · rw [momentWeight_of_matching hM, hz S hM (hS hM) i hrow, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hc : ∀ a ∈ S, a.2 ≠ j
      · rw [ite_eq_left hc,
          momentWeight_of_matching ((isPartialMatching_insert_iff hM hrow j).mpr hc)]
      · rw [ite_eq_right hc, momentWeight_of_not
          (fun h => hc ((isPartialMatching_insert_iff hM hrow j).mp h))]
    · push Not at hrow
      obtain ⟨⟨i', j0⟩, ha, hi⟩ := hrow
      simp only at hi
      subst hi
      rw [Finset.sum_eq_single j0]
      · rw [Finset.insert_eq_of_mem ha]
      · intro j _ hj
        exact momentWeight_of_not (not_isPartialMatching_insert ha hj)
      · intro h
        exact absurd (Finset.mem_univ _) h
  · rw [momentWeight_of_not hM]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact momentWeight_of_not fun h => hM (h.mono (Finset.subset_insert _ _))

/-! ### The functional of a moment family -/

/-- The linear functional of a family `z`: a monomial goes to the weight of its support. -/
noncomputable def momentFunctional (z : Finset (Fin m × Fin N) → ZMod 2) :
    MvPolynomial (Fin m × Fin N) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  (basisMonomials (Fin m × Fin N) (ZMod 2)).constr (ZMod 2)
    fun a => momentWeight z a.support

theorem momentFunctional_monomial (z : Finset (Fin m × Fin N) → ZMod 2)
    (a : Fin m × Fin N →₀ ℕ) :
    momentFunctional z (monomial a 1) = momentWeight z a.support := by
  have h := (basisMonomials (Fin m × Fin N) (ZMod 2)).constr_basis (ZMod 2)
    (fun a => momentWeight z a.support) a
  rw [coe_basisMonomials] at h
  exact h

/-- The row axiom of pigeon `i`. -/
theorem rowAxiom_totalDegree_le (i : Fin m) :
    ((∑ j : Fin N, X (i, j)) + 1 : MvPolynomial (Fin m × Fin N) (ZMod 2)).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine totalDegree_finsetSum_le fun j _ => ?_
  rw [totalDegree_X]

theorem one_le_rowAxiom_totalDegree (hN : 1 ≤ N) (i : Fin m) :
    1 ≤ ((∑ j : Fin N, X (i, j)) + 1 : MvPolynomial (Fin m × Fin N) (ZMod 2)).totalDegree := by
  by_contra hlt
  have h0 : ((∑ j : Fin N, X (i, j)) + 1 :
      MvPolynomial (Fin m × Fin N) (ZMod 2)).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  have e0 := congrArg (eval (fun _ : Fin m × Fin N => (0 : ZMod 2))) h0
  have e1 := congrArg
    (eval (fun v : Fin m × Fin N => if v = (i, (⟨0, hN⟩ : Fin N)) then (1 : ZMod 2) else 0)) h0
  simp only [map_add, map_sum, eval_X, map_one, eval_C, Finset.sum_const_zero, zero_add] at e0 e1
  rw [← e0] at e1
  simp [Prod.mk.injEq] at e1

theorem monomial_one_mul_rowAxiom (a : Fin m × Fin N →₀ ℕ) (i : Fin m) :
    monomial a (1 : ZMod 2) * ((∑ j : Fin N, X (i, j)) + 1) =
      (∑ j : Fin N, monomial (a + Finsupp.single (i, j) 1) 1) + monomial a 1 := by
  rw [mul_add, mul_one, Finset.mul_sum]
  simp only [monomial_one_mul_X]

/-- The functional of a `k`-consistent family vanishes on the static span of degree `k` of
the functional pigeonhole system. -/
theorem momentFunctional_staticSpan (hN : 1 ≤ N) {z : Finset (Fin m × Fin N) → ZMod 2}
    {k : ℕ} (hz : MomentConsistent m N k z) {p : MvPolynomial (Fin m × Fin N) (ZMod 2)}
    (hp : p ∈ staticSpan (funPHPSystem m N) k) : momentFunctional z p = 0 := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]
  | mem q hq =>
    obtain ⟨a, f, hf, hdeg, rfl⟩ := hq
    rcases hf with ⟨v, rfl⟩ | ⟨i, j, j', hne, rfl⟩ | ⟨i, i', j, hne, rfl⟩ | ⟨i, rfl⟩
    · rw [mul_add, ← mul_assoc, monomial_one_mul_X, monomial_one_mul_X, map_add,
        momentFunctional_monomial, momentFunctional_monomial, support_add_single_one,
        support_add_single_one, Finset.insert_idem v a.support]
      exact CharTwo.add_self_eq_zero _
    · rw [← mul_assoc, monomial_one_mul_X, monomial_one_mul_X, momentFunctional_monomial,
        support_add_single_one, support_add_single_one]
      refine momentWeight_of_not fun h => hne ?_
      have := h (i, j) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (i, j')
        (Finset.mem_insert_self _ _) (Or.inl rfl)
      exact congrArg Prod.snd this
    · rw [← mul_assoc, monomial_one_mul_X, monomial_one_mul_X, momentFunctional_monomial,
        support_add_single_one, support_add_single_one]
      refine momentWeight_of_not fun h => hne ?_
      have := h (i, j) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (i', j)
        (Finset.mem_insert_self _ _) (Or.inr rfl)
      exact congrArg Prod.fst this
    · have hrow := one_le_rowAxiom_totalDegree (m := m) hN i
      have hne0 :
          ((∑ j : Fin N, X (i, j)) + 1 : MvPolynomial (Fin m × Fin N) (ZMod 2)) ≠ 0 := by
        intro h0
        rw [h0, totalDegree_zero] at hrow
        omega
      have hmon : monomial a (1 : ZMod 2) ≠ 0 := by
        rw [Ne, monomial_eq_zero]
        exact one_ne_zero
      rw [totalDegree_mul_of_isDomain hmon hne0, totalDegree_monomial_one] at hdeg
      have hcard := card_support_le_degree a
      rw [monomial_one_mul_rowAxiom, map_add, map_sum, momentFunctional_monomial]
      simp only [momentFunctional_monomial, support_add_single_one]
      rw [momentWeight_row_sum hz a.support (fun _ => by omega) i]
      exact CharTwo.add_self_eq_zero _

/-! ### From a functional that vanishes on the static span to a consistent family -/

/-- The exponent of the multilinear monomial of a set of variables. -/
noncomputable def indMon (T : Finset (Fin m × Fin N)) : Fin m × Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => if v ∈ T then 1 else 0

theorem indMon_apply (T : Finset (Fin m × Fin N)) (v : Fin m × Fin N) :
    indMon T v = if v ∈ T then 1 else 0 := rfl

theorem indMon_support (T : Finset (Fin m × Fin N)) : (indMon T).support = T := by
  ext v
  simp [indMon_apply]

theorem indMon_degree (T : Finset (Fin m × Fin N)) : (indMon T).degree = T.card := by
  rw [Finsupp.degree_eq_sum]
  simp [indMon_apply]

theorem indMon_insert {T : Finset (Fin m × Fin N)} {v : Fin m × Fin N} (hv : v ∉ T) :
    indMon (insert v T) = indMon T + Finsupp.single v 1 := by
  ext u
  by_cases h : u = v
  · subst h
    simp [indMon_apply, hv]
  · simp [indMon_apply, h]

theorem eq_indMon_support {a : Fin m × Fin N →₀ ℕ} (h : ∀ v, a v ≤ 1) :
    a = indMon a.support := by
  ext v
  have := h v
  by_cases h0 : a v = 0
  · simp [indMon_apply, h0]
  · simp [indMon_apply, h0]
    omega

/-- A functional that vanishes on the static span of degree `k` does not see multiplicities:
on a monomial of degree at most `k` it has the value of the multilinear monomial with the
same support. -/
theorem dual_monomial_eq_indMon {k : ℕ}
    {φ : MvPolynomial (Fin m × Fin N) (ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hφ : ∀ q ∈ staticSpan (funPHPSystem m N) k, φ q = 0) :
    ∀ (n : ℕ) (a : Fin m × Fin N →₀ ℕ), a.degree = n → a.degree ≤ k →
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/61acf354c185/sp293/no_fixed_D.lean · wm__gh_jkivilin_21bf6991_5
      φ (monomial a 1) = φ (monomial (indMon a.support) 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a han hak
    by_cases h : ∀ v, a v ≤ 1
    · rw [← eq_indMon_support h]
    push Not at h
    obtain ⟨v, hv⟩ := h
    have hle : Finsupp.single v 2 ≤ a := by
      intro u
      by_cases huv : v = u
      · subst huv
        rw [Finsupp.single_eq_same]
        omega
      · simp [huv]
    obtain ⟨b, hb⟩ : ∃ b, a = b + Finsupp.single v 2 :=
      ⟨a - Finsupp.single v 2, (tsub_add_cancel_of_le hle).symm⟩
    set c := b + Finsupp.single v 1 with hc
    have hac : a = c + Finsupp.single v 1 := by
      rw [hb, hc, add_assoc, ← Finsupp.single_add]
    have hdeg : a.degree = c.degree + 1 := by
      rw [hac, map_add, Finsupp.degree_single]
    have hq : monomial b (1 : ZMod 2) * (X v * X v + X v) = monomial a 1 + monomial c 1 := by
      rw [mul_add, ← mul_assoc, monomial_one_mul_X, monomial_one_mul_X, ← hc, ← hac]
    have hmem : monomial a (1 : ZMod 2) + monomial c 1 ∈ staticSpan (funPHPSystem m N) k := by
      refine Submodule.subset_span ⟨b, _, Or.inl ⟨v, rfl⟩, ?_, hq.symm⟩
      rw [hq]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_monomial_one]
        exact hak
      · rw [totalDegree_monomial_one]
        omega
    have h0 := hφ _ hmem
    rw [map_add, CharTwo.add_eq_zero] at h0
    have hsupp : a.support = c.support := by
      rw [hac, support_add_single_one, Finset.insert_eq_of_mem]
      rw [Finsupp.mem_support_iff, hc]
      simp
    rw [h0, hsupp]
    exact ih c.degree (by omega) c rfl (by omega)

/-- A functional that vanishes on the static span of degree `k` vanishes on the monomials of
degree at most `k` whose support is not a partial matching. -/
theorem dual_monomial_eq_zero {k : ℕ}
    {φ : MvPolynomial (Fin m × Fin N) (ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hφ : ∀ q ∈ staticSpan (funPHPSystem m N) k, φ q = 0)
    (a : Fin m × Fin N →₀ ℕ) (hak : a.degree ≤ k) (hM : ¬ IsPartialMatching a.support) :
    φ (monomial a 1) = 0 := by
  unfold IsPartialMatching at hM
  push Not at hM
  obtain ⟨u, hu, v, hv, huv, hne⟩ := hM
  have hle : Finsupp.single u 1 + Finsupp.single v 1 ≤ a := by
    intro w
    have h1 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)
    have h2 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    by_cases hwu : u = w
    · subst hwu
      simpa [Finsupp.single_apply, Ne.symm hne] using h1
    · by_cases hwv : v = w
      · subst hwv
        simpa [Finsupp.single_apply, hne] using h2
      · simp [hwu, hwv]
  obtain ⟨b, hb⟩ : ∃ b, a = b + (Finsupp.single u 1 + Finsupp.single v 1) :=
    ⟨a - (Finsupp.single u 1 + Finsupp.single v 1), (tsub_add_cancel_of_le hle).symm⟩
  have hq : monomial b (1 : ZMod 2) * (X u * X v) = monomial a 1 := by
    rw [← mul_assoc, monomial_one_mul_X, monomial_one_mul_X, hb, add_assoc]
  have hF : (X u * X v : MvPolynomial (Fin m × Fin N) (ZMod 2)) ∈ funPHPSystem m N := by
    obtain ⟨i, j⟩ := u
    obtain ⟨i', j'⟩ := v
    rcases huv with h | h
    · simp only at h
      subst h
      exact Or.inr (Or.inl ⟨i, j, j', fun h => hne (by rw [h]), rfl⟩)
    · simp only at h
      subst h
      exact Or.inr (Or.inr (Or.inl ⟨i, i', j, fun h => hne (by rw [h]), rfl⟩))
  refine hφ _ (Submodule.subset_span ⟨b, _, hF, ?_, hq.symm⟩)
  rw [hq, totalDegree_monomial_one]
  exact hak

/-- The values of a functional that vanishes on the static span of degree `k`, at the
multilinear monomials, form a `k`-consistent family. -/
theorem momentConsistent_of_dual {k : ℕ}
    {φ : MvPolynomial (Fin m × Fin N) (ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hφ : ∀ q ∈ staticSpan (funPHPSystem m N) k, φ q = 0) :
    MomentConsistent m N k fun T => φ (monomial (indMon T) 1) := by
  intro T hT hcard i hrow
  have hnot : ∀ j : Fin N, (i, j) ∉ T := fun j hj => hrow _ hj rfl
  have hmem : monomial (indMon T) (1 : ZMod 2) * ((∑ j : Fin N, X (i, j)) + 1) ∈
      staticSpan (funPHPSystem m N) k := by
    refine Submodule.subset_span ⟨indMon T, _, Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)), ?_, rfl⟩
    refine (totalDegree_mul _ _).trans ?_
    have h1 := rowAxiom_totalDegree_le (N := N) i
    rw [totalDegree_monomial_one, indMon_degree]
    omega
  have h0 := hφ _ hmem
  rw [monomial_one_mul_rowAxiom, map_add, CharTwo.add_eq_zero, map_sum] at h0
  show φ (monomial (indMon T) 1) = _
  rw [← h0, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← indMon_insert (hnot j)]
  by_cases hc : ∀ a ∈ T, a.2 ≠ j
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc]
    refine dual_monomial_eq_zero hφ _ ?_ ?_
    · rw [indMon_degree, Finset.card_insert_of_notMem (hnot j)]
      omega
    · rw [indMon_support]
      exact fun h => hc ((isPartialMatching_insert_iff hT hrow j).mp h)

/-- A functional that vanishes on the static span of degree `k` agrees with the functional
of its family of values on the polynomials of degree at most `k`. -/
theorem dual_eq_momentFunctional {k : ℕ}
    {φ : MvPolynomial (Fin m × Fin N) (ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hφ : ∀ q ∈ staticSpan (funPHPSystem m N) k, φ q = 0)
    (p : MvPolynomial (Fin m × Fin N) (ZMod 2)) (hp : p.totalDegree ≤ k) :
    φ p = momentFunctional (fun T => φ (monomial (indMon T) 1)) p := by
  refine dual_eq_of_monomial_eq _ _ (fun a ha => ?_) p hp
  rw [momentFunctional_monomial]
  by_cases hM : IsPartialMatching a.support
  · rw [momentWeight_of_matching hM]
    exact dual_monomial_eq_indMon hφ _ a rfl ha
  · rw [momentWeight_of_not hM]
    exact dual_monomial_eq_zero hφ a ha hM

/-! ### The intersection property and the reduction -/

/-- The extension property at level `k` gives the intersection property at level `k`: a
member of the static span of degree `k + 1` of total degree at most `k` is in the static span
of degree `k`. -/
theorem staticSpan_funPHP_inter (hN : 1 ≤ N) {k : ℕ} (hext : MomentExt m N k)
    (p : MvPolynomial (Fin m × Fin N) (ZMod 2))
    (hp : p ∈ staticSpan (funPHPSystem m N) (k + 1)) (hdeg : p.totalDegree ≤ k) :
    p ∈ staticSpan (funPHPSystem m N) k := by
  by_contra hnot
  obtain ⟨φ, hφp, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hφ : ∀ q ∈ staticSpan (funPHPSystem m N) k, φ q = 0 := by
    intro q hq
    have : φ q ∈ (staticSpan (funPHPSystem m N) k).map φ := Submodule.mem_map_of_mem hq
    rw [hmap] at this
    exact (Submodule.mem_bot _).mp this
  obtain ⟨z', hz', hagree⟩ := hext _ (momentConsistent_of_dual hφ)
  apply hφp
  rw [dual_eq_momentFunctional hφ p hdeg, ← momentFunctional_staticSpan hN hz' hp]
  refine dual_eq_of_monomial_eq _ _ (fun a ha => ?_) p hdeg
  rw [momentFunctional_monomial, momentFunctional_monomial]
  by_cases hM : IsPartialMatching a.support
  · rw [momentWeight_of_matching hM, momentWeight_of_matching hM]
    exact (hagree _ hM ((card_support_le_degree a).trans ha)).symm
  · rw [momentWeight_of_not hM, momentWeight_of_not hM]

/-- The reduction. If the extension property for moment families holds at every level below
`B`, the functional pigeonhole system with at least one hole has no polynomial calculus
refutation of degree `B` over `ZMod 2`. -/
theorem no_pc_refutation_of_momentExt :
    ∀ m N B : ℕ, 1 ≤ N → (∀ k < B, MomentExt m N k) →
      ¬ PCRefutable (funPHPSystem m N) B := by
  intro m N B hN hext href
  have hint : ∀ k < B, ∀ p, p ∈ staticSpan (funPHPSystem m N) (k + 1) → p.totalDegree ≤ k →
      p ∈ staticSpan (funPHPSystem m N) k :=
    fun k hk p => staticSpan_funPHP_inter hN (hext k hk) p
  have h0 := one_mem_staticSpan_zero hint (pcDerivable_mem_staticSpan hint href)
  have hz : MomentConsistent m N 0 fun _ => 1 := by
    intro T _ hcard
    omega
  have hval := momentFunctional_staticSpan hN hz h0
  have h1 : (1 : MvPolynomial (Fin m × Fin N) (ZMod 2)) = monomial 0 1 := rfl
  rw [h1, momentFunctional_monomial, Finsupp.support_zero,
    momentWeight_of_matching isPartialMatching_empty] at hval
  exact one_ne_zero hval

/-! ### Sanity checks on the extension property -/

/-- At level `0` the extension property holds as soon as there is a hole: put the value of
the empty matching on the pairs of column `0`. -/
theorem momentExt_zero (m N : ℕ) (hN : 1 ≤ N) : MomentExt m N 0 := by
  intro z _
  refine ⟨fun T => if T = ∅ then z ∅ else
    if ∃ i : Fin m, T = {(i, (⟨0, hN⟩ : Fin N))} then z ∅ else 0, ?_, ?_⟩
  · intro T _ hcard i _
    have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hT
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      ite_true, insert_empty_eq, Finset.singleton_ne_empty, ite_false]
    rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
    · rw [ite_eq_left ⟨i, rfl⟩]
    · intro j _ hj
      refine ite_eq_right ?_
      rintro ⟨i', h⟩
      rw [Finset.singleton_inj] at h
      exact hj (congrArg Prod.snd h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro T _ hcard
    have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hT
    simp

/-- Without holes and with at least one pigeon the extension property fails at level `0`:
the row identity forces the value of the empty matching to be zero. -/
theorem not_momentExt_zero_of_no_holes (m : ℕ) (hm : 1 ≤ m) : ¬ MomentExt m 0 0 := by
  intro h
  obtain ⟨z', hz', hagree⟩ := h (fun _ => 1) (fun T _ hcard => by omega)
  have h1 := hz' ∅ isPartialMatching_empty (by simp) ⟨0, hm⟩ (by simp)
  rw [hagree ∅ isPartialMatching_empty (by simp)] at h1
  simp at h1

/-- With two pigeons and one hole the extension property fails at level `1`. -/
theorem not_momentExt_two_one_one : ¬ MomentExt 2 1 1 := by
  intro h
  have hz : MomentConsistent 2 1 1 fun _ => 1 := by
    intro T _ hcard i _
    have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hT
    simp
  obtain ⟨z', hz', hagree⟩ := h _ hz
  have hM : IsPartialMatching ({((0 : Fin 2), (0 : Fin 1))} : Finset (Fin 2 × Fin 1)) := by
    intro a ha b hb _
    rw [Finset.mem_singleton] at ha hb
    rw [ha, hb]
  have h1 := hz' {((0 : Fin 2), (0 : Fin 1))} hM (by simp) 1 (by simp)
  rw [hagree _ hM (by simp)] at h1
  have hempty : (Finset.univ.filter fun j : Fin 1 =>
      ∀ a ∈ ({((0 : Fin 2), (0 : Fin 1))} : Finset (Fin 2 × Fin 1)), a.2 ≠ j) = ∅ := by
    decide
  rw [hempty, Finset.sum_empty] at h1
  exact one_ne_zero h1

end Matching

end PEqualNP.ProofComplexity.Helpers

-- ===== from SP293H/DegreeBound.lean =====
/-!
# Helpers: the polynomial calculus degree bound for functional pigeonhole over the
two-element field, assembled from the reduction to matching moments and the extension
theorem.
-/

namespace PEqualNP.ProofComplexity.Helpers

open PEqualNP.ProofComplexity

private theorem wm__gh_jkivilin_21bf6991_5 : True := trivial

theorem momentExt_of_holes (m N k : ℕ) (h : 2 * (k + 1) ≤ N + 1) :
    PEqualNP.ProofComplexity.MomentExt m N k := by
  intro z hz
  have toM : ∀ T : Finset (Fin m × Fin N), IsPartialMatching T → MomentExt.IsMatching T :=
    fun T hT p hp q hq =>
      ⟨fun e => hT p hp q hq (Or.inl e), fun e => hT p hp q hq (Or.inr e)⟩
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/61acf354c185/sp293/no_fixed_D.lean · wm__gh_jkivilin_21bf6991_6
  have ofM : ∀ T : Finset (Fin m × Fin N), MomentExt.IsMatching T → IsPartialMatching T :=
    fun T hT a ha b hb e => e.elim (hT a ha b hb).1 (hT a ha b hb).2
  have hz' : MomentExt.Consistent k z :=
    fun T hT hc i hi => hz T (ofM T hT) hc i hi
  obtain ⟨z', hz'c, hag⟩ := MomentExt.consistent_extend_fin m N k (by omega) z hz'
  exact ⟨z', fun T hT hc i hi => hz'c T (toM T hT) hc i hi, fun T _ hc => hag T hc⟩

private theorem wm__gh_jkivilin_21bf6991_6 : True := trivial

theorem funPHP_no_pc_refutation (m N B : ℕ) (hN : 1 ≤ N) (hB : 2 * B ≤ N + 1) :
    ¬ PCRefutable (funPHPSystem m N) B :=
  no_pc_refutation_of_momentExt m N B hN
    (fun k hk => momentExt_of_holes m N k (by omega))

end PEqualNP.ProofComplexity.Helpers

-- ===== from SP293H/L027.lean =====
namespace PEqualNP.ProofComplexity

/-- L-pcx-027: functional pigeonhole has no polynomial calculus refutation over the
two-element field of degree `B` when there are at least `2 * B - 1` holes. -/
theorem L027 : ∀ (m N B : ℕ), 1 ≤ N → 2 * B ≤ N + 1 → ¬ PEqualNP.ProofComplexity.PCRefutable (PEqualNP.ProofComplexity.funPHPSystem m N) B :=
  fun m N B hN hB => Helpers.funPHP_no_pc_refutation m N B hN hB

end PEqualNP.ProofComplexity

-- ===== from lean/Uncond.lean =====
/-!
# Card 61acf354c185: the closure-degree question reduces to the pigeonhole degree bound

Functions on the cube `I → ZMod 2` form a ring in which `x² = x` holds. `P k` is the span of the monomials on
at most `k` variables (degree at most `k`). `cl D W` is the closure of a space `W` of functions under: multiply
by a monomial on at most `D - 2` variables, take spans, keep what has degree at most 2. `PCd d Ax` is what
polynomial calculus derives from `Ax` when every line has degree at most `d`.
-/

namespace SP286

open Finset

/-- Functions on the cube. -/
abbrev Fn (I : Type*) := (I → ZMod 2) → ZMod 2

variable {I J : Type*}

/-- A variable. -/
def X (i : I) : Fn I := fun x => x i

/-- A monomial. -/
def M (s : Finset I) : Fn I := fun x => ∏ i ∈ s, x i

/-- Degree at most `k`. -/
def P (k : ℕ) : Submodule (ZMod 2) (Fn I) :=
  Submodule.span _ {u | ∃ s : Finset I, s.card ≤ k ∧ u = M s}

theorem M_mem (s : Finset I) : M s ∈ P (I := I) s.card := Submodule.subset_span ⟨s, le_rfl, rfl⟩

theorem P_mono {k l : ℕ} (h : k ≤ l) : P (I := I) k ≤ P l :=
  Submodule.span_mono (fun _ ⟨s, hs, hu⟩ => ⟨s, le_trans hs h, hu⟩)

theorem M_empty : M (∅ : Finset I) = 1 := by
  funext x; simp [M]

theorem one_mem_P (k : ℕ) : (1 : Fn I) ∈ P k := by
  rw [← M_empty]; exact P_mono (Nat.zero_le k) (by simpa using M_mem (∅ : Finset I))

theorem M_singleton (i : I) : M {i} = X i := by
  funext x; simp [M, X]

theorem X_mem (i : I) : X i ∈ P (I := I) 1 := by
  rw [← M_singleton]; simpa using M_mem ({i} : Finset I)

theorem idem (a : ZMod 2) : a * a = a := by revert a; decide

theorem M_mul [DecidableEq I] (s t : Finset I) : M s * M t = M (s ∪ t) := by
  funext x
  show (∏ i ∈ s, x i) * (∏ i ∈ t, x i) = ∏ i ∈ s ∪ t, x i
  rw [← Finset.prod_union_inter]
  have hsub : s ∩ t ⊆ s ∪ t := fun i hi => Finset.mem_union_left _ (Finset.mem_inter.mp hi).1
  rw [← Finset.prod_sdiff hsub, mul_assoc, idem]

theorem M_insert [DecidableEq I] (j : I) (s : Finset I) : M (insert j s) = X j * M s := by
  rw [← M_singleton, M_mul]; rfl

theorem P_mul [DecidableEq I] {a b : ℕ} {f g : Fn I} (hf : f ∈ P a) (hg : g ∈ P b) : f * g ∈ P (a + b) := by
  have h : P (I := I) a * P b ≤ P (a + b) := by
    unfold P
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨s ∪ t, ?_, M_mul s t⟩
    exact le_trans (Finset.card_union_le s t) (add_le_add hs ht)
  exact h (Submodule.mul_mem_mul hf hg)

/-- Pull-back along a map of cubes. -/
def pull (φ : (J → ZMod 2) → (I → ZMod 2)) : Fn I →ₗ[ZMod 2] Fn J where
  toFun f := fun ξ => f (φ ξ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_mul (φ : (J → ZMod 2) → (I → ZMod 2)) (f g : Fn I) : pull φ (f * g) = pull φ f * pull φ g := rfl

theorem pull_M (φ : (J → ZMod 2) → (I → ZMod 2)) (s : Finset I) :
    pull φ (M s) = ∏ i ∈ s, (fun ξ => φ ξ i : Fn J) := by
  funext ξ
  simp [pull, M, Finset.prod_apply]

theorem pull_deg [DecidableEq J] (φ : (J → ZMod 2) → (I → ZMod 2))
    (hφ : ∀ i, (fun ξ => φ ξ i : Fn J) ∈ P 2) {k : ℕ} {f : Fn I} (hf : f ∈ P k) : pull φ f ∈ P (2 * k) := by
  classical
  have hM : ∀ s : Finset I, pull φ (M s) ∈ P (I := J) (2 * s.card) := by
    intro s
    rw [pull_M]
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_P (I := J) 0
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have := P_mul (hφ a) ih
      rw [show 2 * (s.card + 1) = 2 + 2 * s.card by ring]
      exact this
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨s, hs, rfl⟩
    exact P_mono (by omega) (hM s)
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Polynomial calculus with lines of degree at most `d`: the least space containing the axioms of degree at most
`d` and closed under multiplying by a variable when the result has degree at most `d`. -/
def PCd (d : ℕ) (Ax : Set (Fn J)) : Submodule (ZMod 2) (Fn J) :=
  sInf {C | (∀ a ∈ Ax, a ∈ P d → a ∈ C) ∧ ∀ f ∈ C, ∀ j : J, X j * f ∈ P d → X j * f ∈ C}

theorem PCd_ax {d : ℕ} {Ax : Set (Fn J)} {a : Fn J} (ha : a ∈ Ax) (hd : a ∈ P d) : a ∈ PCd d Ax := by
  rw [PCd, Submodule.mem_sInf]
  intro C hC; exact hC.1 a ha hd

theorem PCd_var {d : ℕ} {Ax : Set (Fn J)} {f : Fn J} (hf : f ∈ PCd d Ax) (j : J) (hd : X j * f ∈ P d) :
    X j * f ∈ PCd d Ax := by
  rw [PCd, Submodule.mem_sInf] at *
  intro C hC; exact hC.2 f (hf C hC) j hd

/-- A derived function of degree at most `a`, times a function of degree at most `b`, is derived if
`a + b ≤ d`. -/
theorem PCd_mul [DecidableEq J] {d a b : ℕ} {Ax : Set (Fn J)} {h m : Fn J} (hh : h ∈ PCd d Ax) (ha : h ∈ P a)
    (hm : m ∈ P b) (hab : a + b ≤ d) : m * h ∈ PCd d Ax := by
  have hM : ∀ s : Finset J, s.card ≤ b → M s * h ∈ PCd d Ax := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [M_empty, one_mul]; exact hh
    | insert j s hj ih =>
      intro hc
      rw [Finset.card_insert_of_notMem hj] at hc
      rw [M_insert, mul_assoc]
      refine PCd_var (ih (by omega)) j ?_
      rw [← mul_assoc, ← M_insert]
      refine P_mono (by rw [Finset.card_insert_of_notMem hj]; omega) (P_mul (M_mem _) ha)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨s, hs, rfl⟩; exact hM s hs
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- The closure of the card: multipliers on at most `D - 2` variables, keep degree at most 2, iterate. -/
def cl (D : ℕ) (W : Submodule (ZMod 2) (Fn I)) : Submodule (ZMod 2) (Fn I) :=
  sInf {C | W ≤ C ∧
    P 2 ⊓ Submodule.span _ {u | ∃ g ∈ C, ∃ s : Finset I, s.card ≤ D - 2 ∧ u = M s * g} ≤ C}

/-- **The reduction, abstractly.** If the pull-back of every element of `W` is derived in degree `d`, so is the
pull-back of every element of the closure, provided `2 (D - 2) + 4 ≤ d`. -/
theorem pull_cl [DecidableEq J] (φ : (J → ZMod 2) → (I → ZMod 2))
    (hφ : ∀ i, (fun ξ => φ ξ i : Fn J) ∈ P 2) (Ax : Set (Fn J)) (D d : ℕ) (hd : 2 * (D - 2) + 4 ≤ d)
    (W : Submodule (ZMod 2) (Fn I)) (hW : ∀ g ∈ W, g ∈ P 2 ∧ pull φ g ∈ PCd d Ax) :
    ∀ f ∈ cl D W, pull φ f ∈ PCd d Ax := by
  let C : Submodule (ZMod 2) (Fn I) :=
    { carrier := {f | f ∈ P 2 ∧ pull φ f ∈ PCd d Ax}
      add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by rw [map_add]; exact Submodule.add_mem _ ha.2 hb.2⟩
      zero_mem' := ⟨Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _⟩
      smul_mem' := fun c _ ha => ⟨Submodule.smul_mem _ c ha.1, by rw [map_smul]; exact Submodule.smul_mem _ c ha.2⟩ }
  have hC : cl D W ≤ C := by
    refine sInf_le ⟨fun g hg => hW g hg, ?_⟩
    rintro f ⟨hf2, hfs⟩
    refine ⟨hf2, ?_⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hfs
    · rintro _ ⟨g, hg, s, hs, rfl⟩
      rw [pull_mul]
      have h1 : pull φ g ∈ P (I := J) 4 := pull_deg φ hφ hg.1
      have h2 : pull φ (M s) ∈ P (I := J) (2 * (D - 2)) :=
        P_mono (by omega) (pull_deg φ hφ (M_mem s))
      exact PCd_mul hg.2 h1 h2 (by omega)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  intro f hf
  exact (hC hf).2

/-! ## The pigeonhole family: `m + 2` pigeons, `m + 1` holes -/

section family

variable (m : ℕ)

/-- Pigeonhole variables `x_ij`. -/
abbrev Jn := Fin (m + 2) × Fin (m + 1)

/-- Blocks: cover blocks `(i, j)` and hole blocks `(i, i', j)`. -/
abbrev Bl := (Fin (m + 2) × Fin (m + 1)) ⊕ (Fin (m + 2) × Fin (m + 2) × Fin (m + 1))

/-- Block variables: `(b, 0) = x_b`, `(b, 1) = y_b`, `(b, 2) = z_b`. -/
abbrev In := Bl m × Fin 3

variable {m}

/-- `d_b = z_b + x_b y_b`. -/
def dF (b : Bl m) : Fn (In m) := X (b, 2) + X (b, 0) * X (b, 1)
/-- `d_b x_b`. -/
def uF (b : Bl m) : Fn (In m) := dF b * X (b, 0)
/-- `d_b y_b`. -/
def vF (b : Bl m) : Fn (In m) := dF b * X (b, 1)

/-- The reference cover block. -/
def c0 : Bl m := Sum.inl (0, 0)

variable (m)

/-- Generators of the space `W`. -/
def Gens : Set (Fn (In m)) :=
  {g | (∃ b, g = vF b) ∨ (∃ i j, g = dF (Sum.inl (i, j)) + dF c0) ∨
    (∃ i i' j, i ≠ i' ∧ g = uF (Sum.inr (i, i', j)) + uF (Sum.inl (i, j))) ∨
    (∃ i i' j, i ≠ i' ∧ g = dF (Sum.inr (i, i', j)) + dF c0 + uF (Sum.inl (i', j))) ∨
    (∃ i j, g = dF (Sum.inr (i, i, j))) ∨
    (∃ i, g = (∑ j, uF (Sum.inl (i, j))) + dF c0)}

/-- The space `W_n` (`n = m + 1` holes). -/
def Wn : Submodule (ZMod 2) (Fn (In m)) := Submodule.span _ (Gens m)

/-- The pigeonhole axioms of Impagliazzo, Pudlák and Sgall, Definition 1.2, over `ZMod 2`. -/
def PHPax : Set (Fn (Jn m)) :=
  {a | (∃ i, a = 1 + ∑ j, X (i, j)) ∨ (∃ i i' j, i ≠ i' ∧ a = X (i, j) * X (i', j)) ∨
    (∃ i j j', j ≠ j' ∧ a = X (i, j) * X (i, j'))}

/-- The substitution `x ↦ U, y ↦ V, z ↦ T + U V` at `A = 1`. -/
def phi (ξ : Jn m → ZMod 2) : In m → ZMod 2 := fun p =>
  match p.1 with
  | Sum.inl (i, j) => ![ξ (i, j), 0, 1] p.2
  | Sum.inr (i, i', j) => if i = i' then 0 else ![ξ (i, j), 0, 1 + ξ (i', j)] p.2

variable {m}

theorem two0 (a : ZMod 2) : a + a = 0 := by revert a; decide
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem X_idem {I : Type*} (i : I) : X i * X i = X i := by
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/61acf354c185/sp293/no_fixed_D.lean · wm__gh_jkivilin_21bf6991_7
  funext x; exact idem (x i)

private theorem wm__gh_jkivilin_21bf6991_7 : True := trivial

theorem dF_mem (b : Bl m) : dF b ∈ P (I := In m) 2 :=
  Submodule.add_mem _ (P_mono (by norm_num) (X_mem _)) (P_mul (X_mem _) (X_mem _))

theorem XX_mem (p q : In m) : X p * X q ∈ P (I := In m) 2 := P_mul (X_mem p) (X_mem q)

theorem uF_eq (b : Bl m) : uF b = X (b, 2) * X (b, 0) + X (b, 0) * X (b, 1) := by
  unfold uF dF
  rw [add_mul, mul_right_comm (X (b, 0)) (X (b, 1)) (X (b, 0)), X_idem]

theorem vF_eq (b : Bl m) : vF b = X (b, 2) * X (b, 1) + X (b, 0) * X (b, 1) := by
  unfold vF dF
  rw [add_mul, mul_assoc (X (b, 0)) (X (b, 1)) (X (b, 1)), X_idem]

theorem uF_mem (b : Bl m) : uF b ∈ P (I := In m) 2 := by
  rw [uF_eq]
  exact Submodule.add_mem _ (XX_mem _ _) (XX_mem _ _)

theorem vF_mem (b : Bl m) : vF b ∈ P (I := In m) 2 := by
  rw [vF_eq]
  exact Submodule.add_mem _ (XX_mem _ _) (XX_mem _ _)

theorem phi_deg (p : In m) : (fun ξ => phi m ξ p : Fn (Jn m)) ∈ P 2 := by
  obtain ⟨b, k⟩ := p
  have h0 : (0 : Fn (Jn m)) ∈ P 2 := Submodule.zero_mem _
  have h1 : (1 : Fn (Jn m)) ∈ P 2 := one_mem_P 2
  have hX : ∀ q, (X q : Fn (Jn m)) ∈ P 2 := fun q => P_mono (by norm_num) (X_mem q)
  rcases b with ⟨i, j⟩ | ⟨i, i', j⟩
  · fin_cases k
    · exact hX (i, j)
    · exact h0
    · exact h1
  · by_cases hi : i = i'
    · have : (fun ξ => phi m ξ (Sum.inr (i, i', j), k) : Fn (Jn m)) = 0 := by
        funext ξ; simp [phi, hi]
      rw [this]; exact h0
    · fin_cases k
      · have : (fun ξ => phi m ξ (Sum.inr (i, i', j), (0 : Fin 3)) : Fn (Jn m)) = X (i, j) := by
          funext ξ; simp [phi, hi, X]
        exact this ▸ hX (i, j)
      · have : (fun ξ => phi m ξ (Sum.inr (i, i', j), (1 : Fin 3)) : Fn (Jn m)) = 0 := by
          funext ξ; simp [phi, hi]
        exact this ▸ h0
      · have : (fun ξ => phi m ξ (Sum.inr (i, i', j), (2 : Fin 3)) : Fn (Jn m)) = 1 + X (i', j) := by
          funext ξ; simp [phi, hi, X]
        exact this ▸ Submodule.add_mem _ h1 (hX (i', j))

/-- Pull-backs of the basic functions. -/
theorem pull_d_cover (i : Fin (m + 2)) (j : Fin (m + 1)) : pull (phi m) (dF (Sum.inl (i, j))) = 1 := by
  funext ξ; simp [pull, dF, X, phi]

theorem pull_u_cover (i : Fin (m + 2)) (j : Fin (m + 1)) : pull (phi m) (uF (Sum.inl (i, j))) = X (i, j) := by
  funext ξ; simp [pull, uF, dF, X, phi]

theorem pull_v (b : Bl m) : pull (phi m) (vF b) = 0 := by
  funext ξ
  rcases b with ⟨i, j⟩ | ⟨i, i', j⟩
  · simp [pull, vF, dF, X, phi]
  · by_cases hi : i = i' <;> simp [pull, vF, dF, X, phi, hi]

theorem pull_d_hole (i i' : Fin (m + 2)) (j : Fin (m + 1)) (hi : i ≠ i') :
    pull (phi m) (dF (Sum.inr (i, i', j))) = 1 + X (i', j) := by
  funext ξ; simp [pull, dF, X, phi, hi]

theorem pull_u_hole (i i' : Fin (m + 2)) (j : Fin (m + 1)) (hi : i ≠ i') :
    pull (phi m) (uF (Sum.inr (i, i', j))) = (1 + X (i', j)) * X (i, j) := by
  funext ξ; simp [pull, uF, dF, X, phi, hi]

theorem pull_d_deg (i : Fin (m + 2)) (j : Fin (m + 1)) : pull (phi m) (dF (Sum.inr (i, i, j))) = 0 := by
  funext ξ; simp [pull, dF, X, phi]

/-- Every generator has degree at most 2 and its pull-back is derived from the pigeonhole axioms. -/
theorem gens_ok (d : ℕ) (hd : 2 ≤ d) (g : Fn (In m)) (hg : g ∈ Gens m) :
    g ∈ P 2 ∧ pull (phi m) g ∈ PCd d (PHPax m) := by
  have hz : (0 : Fn (Jn m)) ∈ PCd d (PHPax m) := Submodule.zero_mem _
  rcases hg with ⟨b, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, i', j, hi, rfl⟩ | ⟨i, i', j, hi, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨vF_mem b, by rw [pull_v]; exact hz⟩
  · refine ⟨Submodule.add_mem _ (dF_mem _) (dF_mem _), ?_⟩
    rw [map_add, pull_d_cover, c0, pull_d_cover]
    have : (1 : Fn (Jn m)) + 1 = 0 := by funext ξ; exact two0 1
    rw [this]; exact hz
  · refine ⟨Submodule.add_mem _ (uF_mem _) (uF_mem _), ?_⟩
    rw [map_add, pull_u_hole i i' j hi, pull_u_cover]
    have : (1 + X (i', j)) * X (i, j) + X (i, j) = (X (i, j) * X (i', j) : Fn (Jn m)) := by
      funext ξ
      show (1 + ξ (i', j)) * ξ (i, j) + ξ (i, j) = ξ (i, j) * ξ (i', j)
      linear_combination two0 (ξ (i, j))
    rw [this]
    refine PCd_ax (Or.inr (Or.inl ⟨i, i', j, hi, rfl⟩)) ?_
    exact P_mono hd (P_mul (X_mem _) (X_mem _))
  · refine ⟨Submodule.add_mem _ (Submodule.add_mem _ (dF_mem _) (dF_mem _)) (uF_mem _), ?_⟩
    rw [map_add, map_add, pull_d_hole i i' j hi, c0, pull_d_cover, pull_u_cover]
    have : (1 + X (i', j) + 1 + X (i', j) : Fn (Jn m)) = 0 := by
      funext ξ
      show 1 + ξ (i', j) + 1 + ξ (i', j) = 0
      linear_combination two0 1 + two0 (ξ (i', j))
    rw [this]; exact hz
  · exact ⟨dF_mem _, by rw [pull_d_deg]; exact hz⟩
  · refine ⟨Submodule.add_mem _ (Submodule.sum_mem _ (fun j _ => uF_mem _)) (dF_mem _), ?_⟩
    rw [map_add, map_sum, c0, pull_d_cover]
    simp only [pull_u_cover]
    rw [add_comm]
    refine PCd_ax (Or.inl ⟨i, rfl⟩) ?_
    refine Submodule.add_mem _ (one_mem_P d) (Submodule.sum_mem _ (fun j _ => P_mono (by omega) (X_mem _)))

theorem Wn_ok (d : ℕ) (hd : 2 ≤ d) : ∀ g ∈ Wn m, g ∈ P 2 ∧ pull (phi m) g ∈ PCd d (PHPax m) := by
  intro g hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · intro x hx; exact gens_ok d hd x hx
  · exact ⟨Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _⟩
  · intro x y _ _ hx hy
    exact ⟨Submodule.add_mem _ hx.1 hy.1, by rw [map_add]; exact Submodule.add_mem _ hx.2 hy.2⟩
  · intro c x _ hx
    exact ⟨Submodule.smul_mem _ c hx.1, by rw [map_smul]; exact Submodule.smul_mem _ c hx.2⟩

/-- **The reduction.** If the closure of `W_n` contains `d_b` for the reference cover block, the pigeonhole
axioms are refuted in degree `2 D`. -/
theorem reduction (D : ℕ) (hD : 2 ≤ D) (h : dF c0 ∈ cl D (Wn m)) : (1 : Fn (Jn m)) ∈ PCd (2 * D) (PHPax m) := by
  classical
  have := pull_cl (phi m) (phi_deg) (PHPax m) D (2 * D) (by omega) (Wn m) (Wn_ok (2 * D) (by omega)) _ h
  rw [c0, pull_d_cover] at this
  exact this

/-- **The zero set of `W_n` is exactly the product graph.** -/
theorem zero_set (p : In m → ZMod 2) : (∀ g ∈ Wn m, g p = 0) ↔ ∀ b, dF b p = 0 := by
  constructor
  · intro h
    have hG : ∀ g ∈ Gens m, g p = 0 := fun g hg => h g (Submodule.subset_span hg)
    have hu : ∀ b, uF b p = dF b p * p (b, 0) := fun b => rfl
    -- cover blocks all carry the value A
    have hcov : ∀ i j, dF (Sum.inl (i, j)) p = dF (c0 (m := m)) p := by
      intro i j
      have := hG _ (Or.inr (Or.inl ⟨i, j, rfl⟩))
      have e : dF (Sum.inl (i, j)) p + dF (c0 (m := m)) p = 0 := this
      linear_combination e - two0 (dF (c0 (m := m)) p)
    rcases zmod2_cases (dF (c0 (m := m)) p) with hA | hA
    · -- A = 0: everything vanishes
      intro b
      rcases b with ⟨i, j⟩ | ⟨i, i', j⟩
      · rw [hcov, hA]
      · by_cases hi : i = i'
        · subst hi
          exact hG _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl⟩)))))
        · have := hG _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, i', j, hi, rfl⟩))))
          have e : dF (Sum.inr (i, i', j)) p + dF (c0 (m := m)) p + uF (Sum.inl (i', j)) p = 0 := this
          rw [hu, hcov, hA] at e
          simpa using e
    · -- A = 1: a pigeonhole contradiction
      exfalso
      have hx : ∀ i, ∃ j, uF (Sum.inl (i, j)) p = 1 := by
        intro i
        by_contra hno
        push_neg at hno
        have hzero : ∀ j, uF (Sum.inl (i, j)) p = 0 := fun j =>
          (zmod2_cases _).resolve_right (hno j)
        have := hG _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))))
        have e : (∑ j, uF (Sum.inl (i, j))) p + dF (c0 (m := m)) p = 0 := this
        rw [Finset.sum_apply, Finset.sum_eq_zero (fun j _ => hzero j), hA] at e
        simp at e
      choose f hf using hx
      have hinj : Function.Injective f := by
        intro i i' hff
        by_contra hi
        have h3 := hG _ (Or.inr (Or.inr (Or.inl ⟨i, i', f i, hi, rfl⟩)))
        have e3 : uF (Sum.inr (i, i', f i)) p + uF (Sum.inl (i, f i)) p = 0 := h3
        have h4 := hG _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, i', f i, hi, rfl⟩))))
        have e4 : dF (Sum.inr (i, i', f i)) p + dF (c0 (m := m)) p + uF (Sum.inl (i', f i)) p = 0 := h4
        have hi'1 : uF (Sum.inl (i', f i)) p = 1 := by rw [hff]; exact hf i'
        rw [hf i] at e3
        rw [hA, hi'1] at e4
        have hd0 : dF (Sum.inr (i, i', f i)) p = 0 := by linear_combination e4 - two0 1
        rw [hu, hd0] at e3
        simp at e3
      have := Fintype.card_le_of_injective f hinj
      simp at this
  · intro h g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · intro x hx
      have hu : ∀ b, uF b p = 0 := fun b => by show dF b p * p (b, 0) = 0; rw [h b, zero_mul]
      have hv : ∀ b, vF b p = 0 := fun b => by show dF b p * p (b, 1) = 0; rw [h b, zero_mul]
      rcases hx with ⟨b, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, i', j, hi, rfl⟩ | ⟨i, i', j, hi, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩
      · exact hv b
      · show dF _ p + dF _ p = 0; rw [h, h, add_zero]
      · show uF _ p + uF _ p = 0; rw [hu, hu, add_zero]
      · show dF _ p + dF _ p + uF _ p = 0; rw [h, h, hu]; simp
      · exact h _
      · show (∑ j, uF (Sum.inl (i, j))) p + dF _ p = 0
        rw [Finset.sum_apply, Finset.sum_eq_zero (fun j _ => hu _), h, add_zero]
    · rfl
    · intro x y _ _ hx hy; show x p + y p = 0; rw [hx, hy, add_zero]
    · intro c x _ hx; show c * x p = 0; rw [hx, mul_zero]

end family

end SP286


/-!
# Side project 293: the pigeonhole degree bound from the hub lemma L027, and `no_fixed_D` with no hypothesis

`SP286.PCd` measures degree on functions on the cube; the hub's `PCDerivable` works with polynomials, total
degree and the Boolean axioms. A function derivation of degree `d` is simulated in polynomial degree `d + 1`.
-/

namespace SP293

open PEqualNP.ProofComplexity PEqualNP.ProofComplexity.Helpers

/-- Polynomials over `ZMod 2`. -/
abbrev Pol (σ : Type) := MvPolynomial σ (ZMod 2)

/-- Cap every exponent at 1. -/
noncomputable def cap {σ : Type} (s : σ →₀ ℕ) : σ →₀ ℕ := s.mapRange (fun n => min n 1) (by simp)

theorem cap_apply {σ : Type} (s : σ →₀ ℕ) (i : σ) : cap s i = min (s i) 1 := by
  simp [cap]

theorem zpow (x : ZMod 2) (e : ℕ) : x ^ (min e 1) = x ^ e := by
  rcases Nat.eq_zero_or_pos e with h | h
  · subst h; simp
  · have h1 : min e 1 = 1 := by omega
    rw [h1, pow_one]
    rcases SP286.zmod2_cases x with hx | hx <;> subst hx
    · rw [zero_pow (by omega)]
    · rw [one_pow]

theorem eval_cap {σ : Type} (s : σ →₀ ℕ) (x : σ → ZMod 2) :
    MvPolynomial.eval x (MvPolynomial.monomial (cap s) (1 : ZMod 2)) =
      MvPolynomial.eval x (MvPolynomial.monomial s (1 : ZMod 2)) := by
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, cap,
    Finsupp.prod_mapRange_index (by intro a; simp)]
  congr 1
  exact Finsupp.prod_congr (fun a _ => zpow _ _)

theorem add_self {σ : Type} (q : Pol σ) : q + q = 0 := CharTwo.add_self_eq_zero q

theorem deg_bool {σ : Type} (a : σ) :
    (MvPolynomial.X a * MvPolynomial.X a + MvPolynomial.X a : Pol σ).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
  · rw [MvPolynomial.totalDegree_X]; norm_num

/-- **Reduce.** `monomial s + monomial (cap s)` is derivable from the Boolean axioms within degree `deg s`. -/
theorem reduce {σ : Type} {F : Set (Pol σ)} {B : ℕ}
    (hBool : ∀ v : σ, (MvPolynomial.X v * MvPolynomial.X v + MvPolynomial.X v : Pol σ) ∈ F) :
    ∀ n : ℕ, ∀ s : σ →₀ ℕ, (s.sum fun _ e => e) = n → n ≤ B →
      PCDerivable F B (MvPolynomial.monomial s (1 : ZMod 2) + MvPolynomial.monomial (cap s) 1) := by
  classical
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/61acf354c185/sp293/no_fixed_D.lean · wm__gh_jkivilin_21bf6991_8
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hB
    by_cases h : ∀ i, s i ≤ 1
    · have hc : cap s = s := by
        ext i; rw [cap_apply]; exact min_eq_left (h i)
      rw [hc, add_self]
      exact PCDerivable.zero
    · push Not at h
      obtain ⟨a, ha⟩ := h
      obtain ⟨w, rfl⟩ : ∃ w, s = Finsupp.single a 2 + w := by
        refine ⟨s - Finsupp.single a 2, ?_⟩
        ext i
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hi
        · subst hi; omega
        · omega
      have hdeg : 2 + (w.sum fun _ e => e) = n := by
        rw [← hs, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      have hdegt : ((Finsupp.single a 1 + w).sum fun _ e => e) = 1 + (w.sum fun _ e => e) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      have hcap : cap (Finsupp.single a 1 + w) = cap (Finsupp.single a 2 + w) := by
        ext i
        simp only [cap_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      have e : MvPolynomial.monomial (Finsupp.single a 2 + w) (1 : ZMod 2) +
            MvPolynomial.monomial (cap (Finsupp.single a 2 + w)) 1 =
          MvPolynomial.monomial w 1 * (MvPolynomial.X a * MvPolynomial.X a + MvPolynomial.X a) +
            (MvPolynomial.monomial (Finsupp.single a 1 + w) 1 +
              MvPolynomial.monomial (cap (Finsupp.single a 1 + w)) 1) := by
        rw [hcap, MvPolynomial.monomial_single_add, MvPolynomial.monomial_single_add]
        linear_combination (-1 : Pol σ) * add_self (MvPolynomial.X a * MvPolynomial.monomial w 1)
      rw [e]
      refine PCDerivable.add ?_ ?_
      · refine pcDerivable_monomial_mul w (PCDerivable.ax (hBool a) ((deg_bool a).trans (by omega))) ?_
        have := deg_bool (σ := σ) a
        omega
      · exact ih (n - 1) (by omega) _ (by rw [hdegt]; omega) (by omega)

/-- **Vanish.** A polynomial of degree at most `B` that is zero on the cube is derivable from the Boolean
axioms in degree `B`. -/
theorem vanish {σ : Type} [Finite σ] {F : Set (Pol σ)} {B : ℕ}
    (hBool : ∀ v : σ, (MvPolynomial.X v * MvPolynomial.X v + MvPolynomial.X v : Pol σ) ∈ F)
    (r : Pol σ) (hdeg : r.totalDegree ≤ B) (h0 : ∀ x, MvPolynomial.eval x r = 0) : PCDerivable F B r := by
  classical
  have hcoef : ∀ s ∈ r.support, r.coeff s = 1 := by
    intro s hs
    exact (SP286.zmod2_cases _).resolve_left (MvPolynomial.mem_support_iff.mp hs)
  have e1 : r = ∑ s ∈ r.support, MvPolynomial.monomial s (1 : ZMod 2) := by
    conv_lhs => rw [r.as_sum]
    exact Finset.sum_congr rfl (fun s hs => by rw [hcoef s hs])
  have hrc : (∑ s ∈ r.support, MvPolynomial.monomial (cap s) (1 : ZMod 2)) = 0 := by
    refine MvPolynomial.eq_zero_of_eval_eq_zero (σ := σ) (K := ZMod 2) _ ?_ ?_
    · intro x
      rw [map_sum]
      simp_rw [eval_cap]
      rw [← map_sum, ← e1]
      exact h0 x
    · have hc : Fintype.card (ZMod 2) - 1 = 1 := by rw [ZMod.card]
      rw [hc]
      refine Submodule.sum_mem _ (fun s _ => ?_)
      rw [MvPolynomial.mem_restrictDegree]
      intro u hu i
      have hu' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)
      rw [hu', cap_apply]
      exact min_le_right _ _
  have e2 : r = ∑ s ∈ r.support,
      (MvPolynomial.monomial s (1 : ZMod 2) + MvPolynomial.monomial (cap s) 1) := by
    rw [Finset.sum_add_distrib, hrc, add_zero]
    exact e1
  rw [e2]
  refine pcDerivable_sum _ _ (fun s hs => ?_)
  exact reduce hBool _ s rfl ((MvPolynomial.le_totalDegree hs).trans hdeg)

/-- **Low.** A function of degree at most `d` is the evaluation of a polynomial of total degree at most `d`. -/
theorem low {J : Type} (d : ℕ) (f : SP286.Fn J) (hf : f ∈ SP286.P d) :
    ∃ q : Pol J, q.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x q = f x := by
  refine Submodule.span_induction (p := fun f _ => ∃ q : Pol J, q.totalDegree ≤ d ∧
    ∀ x, MvPolynomial.eval x q = f x) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨∏ i ∈ s, MvPolynomial.X i, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      simp only [MvPolynomial.totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one]
      exact hs
    · intro x
      rw [map_prod]
      simp [SP286.M]
  · exact ⟨0, by simp, fun x => by simp⟩
  · rintro x y _ _ ⟨q1, h1, e1⟩ ⟨q2, h2, e2⟩
    refine ⟨q1 + q2, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2), fun z => ?_⟩
    rw [map_add, e1, e2]; rfl
  · rintro c x _ ⟨q, h1, e1⟩
    rcases SP286.zmod2_cases c with hc | hc <;> subst hc
    · exact ⟨0, by simp, fun z => by simp⟩
    · exact ⟨q, h1, fun z => by rw [e1]; simp⟩

private theorem wm__gh_jkivilin_21bf6991_8 : True := trivial

theorem hBoolPHP (m : ℕ) (v : Fin (m + 2) × Fin (m + 1)) :
    (MvPolynomial.X v * MvPolynomial.X v + MvPolynomial.X v : Pol (SP286.Jn m)) ∈ funPHPSystem (m + 2) (m + 1) :=
  Or.inl ⟨v, rfl⟩

theorem cancel {σ : Type} (a q : Pol σ) : a + (a + q) = q := by
  rw [← add_assoc, add_self, zero_add]

/-- From a derivable `a` of degree at most `B` and a polynomial `q` of degree at most `B` with the same values
on the cube, `q` is derivable. -/
theorem swap {σ : Type} [Finite σ] {F : Set (Pol σ)} {B : ℕ}
    (hBool : ∀ v : σ, (MvPolynomial.X v * MvPolynomial.X v + MvPolynomial.X v : Pol σ) ∈ F)
    {a q : Pol σ} (ha : PCDerivable F B a) (had : a.totalDegree ≤ B) (hq : q.totalDegree ≤ B)
    (he : ∀ x, MvPolynomial.eval x a = MvPolynomial.eval x q) : PCDerivable F B q := by
  rw [← cancel a q]
  refine PCDerivable.add ha (vanish hBool _ ((MvPolynomial.totalDegree_add _ _).trans (max_le had hq)) ?_)
  intro x
  rw [map_add, he x]
  exact SP286.two0 _

/-- **The simulation.** Every function derived in function degree `d ≥ 1` from the pigeonhole axioms is the
evaluation of a polynomial of degree at most `d` that the hub's polynomial calculus derives in degree `d + 1`. -/
theorem sim (m d : ℕ) (hd : 1 ≤ d) : ∀ f ∈ SP286.PCd d (SP286.PHPax m),
    ∃ p : Pol (SP286.Jn m), p.totalDegree ≤ d ∧ (∀ x, MvPolynomial.eval x p = f x) ∧
      PCDerivable (funPHPSystem (m + 2) (m + 1)) (d + 1) p := by
  let C : Submodule (ZMod 2) (SP286.Fn (SP286.Jn m)) :=
    { carrier := {f | ∃ p : Pol (SP286.Jn m), p.totalDegree ≤ d ∧ (∀ x, MvPolynomial.eval x p = f x) ∧
        PCDerivable (funPHPSystem (m + 2) (m + 1)) (d + 1) p}
      add_mem' := by
        rintro f g ⟨p, hp, ep, dp⟩ ⟨q, hq, eq, dq⟩
        exact ⟨p + q, (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq),
          fun x => by rw [map_add, ep, eq]; rfl, PCDerivable.add dp dq⟩
      zero_mem' := ⟨0, by simp, fun x => by simp, PCDerivable.zero⟩
      smul_mem' := by
        rintro c f ⟨p, hp, ep, dp⟩
        rcases SP286.zmod2_cases c with hc | hc <;> subst hc
        · exact ⟨0, by simp, fun x => by simp, PCDerivable.zero⟩
        · exact ⟨p, hp, fun x => by rw [ep]; simp, dp⟩ }
  have hC : SP286.PCd d (SP286.PHPax m) ≤ C := by
    refine sInf_le ⟨?_, ?_⟩
    · intro a ha hPd
      obtain ⟨q, hq, eq⟩ := low d a hPd
      -- the axiom as a polynomial of the hub system
      have hA : ∃ A : Pol (SP286.Jn m), A ∈ funPHPSystem (m + 2) (m + 1) ∧ A.totalDegree ≤ 2 ∧
          ∀ x, MvPolynomial.eval x A = a x := by
        rcases ha with ⟨i, rfl⟩ | ⟨i, i', j, hi, rfl⟩ | ⟨i, j, j', hj, rfl⟩
        · refine ⟨(∑ j, MvPolynomial.X (i, j)) + 1, Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)), ?_, ?_⟩
          · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
            refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
            rw [MvPolynomial.totalDegree_X]; norm_num
          · intro x
            rw [map_add, map_sum, map_one, add_comm]
            simp [SP286.X]
        · refine ⟨MvPolynomial.X (i, j) * MvPolynomial.X (i', j),
            Or.inr (Or.inr (Or.inl ⟨i, i', j, hi, rfl⟩)), ?_, ?_⟩
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
          · intro x; simp [SP286.X]
        · refine ⟨MvPolynomial.X (i, j) * MvPolynomial.X (i, j'),
            Or.inr (Or.inl ⟨i, j, j', hj, rfl⟩), ?_, ?_⟩
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
          · intro x; simp [SP286.X]
      obtain ⟨A, hAF, hAd, eA⟩ := hA
      refine ⟨q, hq, eq, ?_⟩
      exact swap (hBoolPHP m) (PCDerivable.ax hAF (by omega)) (by omega) (by omega)
        (fun x => by rw [eA, eq])
    · rintro f ⟨p, hp, ep, dp⟩ j hXf
      obtain ⟨q, hq, eq⟩ := low d _ hXf
      refine ⟨q, hq, eq, ?_⟩
      have hXd : (MvPolynomial.X j * p).totalDegree ≤ d + 1 := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]; omega
      refine swap (hBoolPHP m) (PCDerivable.mulX j dp hXd) hXd (by omega) (fun x => ?_)
      rw [map_mul, MvPolynomial.eval_X, ep, eq]
      rfl
  intro f hf
  exact hC hf

/-- **The pigeonhole degree bound in the form of 286**, from the hub lemma L027. -/
theorem hyp (m d : ℕ) (hd1 : 1 ≤ d) (hd : 2 * (d + 1) ≤ m + 2) :
    (1 : SP286.Fn (SP286.Jn m)) ∉ SP286.PCd d (SP286.PHPax m) := by
  intro h
  obtain ⟨p, hpd, hpe, hder⟩ := sim m d hd1 1 h
  have h1 : PCDerivable (funPHPSystem (m + 2) (m + 1)) (d + 1) (1 : Pol (SP286.Jn m)) := by
    refine swap (hBoolPHP m) hder (by omega) (by simp) (fun x => ?_)
    rw [hpe, map_one]; rfl
  exact L027 (m + 2) (m + 1) (d + 1) (by omega) (by omega) h1

/-- **No fixed degree works** (card 61acf354c185), with no hypothesis: for `D ≥ 2` and `n = 4 D + 1` holes the
closure `cl D` of `W_n` does not contain `d_b` of the reference block, so it is not everything. -/
theorem no_fixed_D (D : ℕ) (hD : 2 ≤ D) :
    SP286.dF (SP286.c0 (m := 4 * D)) ∉ SP286.cl D (SP286.Wn (4 * D)) := by
  intro h
  exact hyp (4 * D) (2 * D) (by omega) (by omega) (SP286.reduction D hD h)

end SP293

-- End of nexp-cards/rungs/61acf354c185/sp293/no_fixed_D.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_21bf6991
