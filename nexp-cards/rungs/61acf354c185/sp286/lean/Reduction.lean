import Mathlib

/-
  nexp-cards/rungs/61acf354c185/sp286/lean/Reduction.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_8ef861b9.
-/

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
  funext x; exact idem (x i)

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

-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/61acf354c185/sp286/lean/Reduction.lean · wm__gh_jkivilin_8ef861b9_1
private theorem wm__gh_jkivilin_8ef861b9_1 : True := trivial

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

/-- **No fixed degree works, given the pigeonhole degree bound.** The hypothesis is Theorem 2.9 of Impagliazzo,
Pudlák and Sgall (ECCC TR97-042) for `n = m + 1` holes and `m + 2` pigeons, in the form with degree measured on
functions on the cube. For `D ≥ 2` and `n = 4 D` holes the closure `cl D` of `W_n` is not everything. -/
theorem no_fixed_D
    (hyp : ∀ (m d : ℕ), d ≤ (m + 2) / 2 → (1 : Fn (Jn m)) ∉ PCd d (PHPax m))
    (D : ℕ) (hD : 2 ≤ D) : dF (c0 (m := 4 * D - 1)) ∉ cl D (Wn (4 * D - 1)) := by
  intro h
  exact hyp (4 * D - 1) (2 * D) (by omega) (reduction D hD h)

end family

end SP286

#print axioms SP286.pull_cl
#print axioms SP286.reduction
#print axioms SP286.zero_set
#print axioms SP286.no_fixed_D

-- End of nexp-cards/rungs/61acf354c185/sp286/lean/Reduction.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_8ef861b9
