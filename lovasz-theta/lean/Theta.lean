import Mathlib

/-
  lovasz-theta/lean/Theta.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_bea1a3b3.
-/

/-!
# The Lovász theta number and Tardos's function

`theta G` is the least value of an orthonormal representation of `G` with a handle. For a
finite graph: every independent set has at most `theta G` vertices, and `theta G` is at most the
number of colours of a colouring of the complement (`indep_le_theta`, `theta_le_colour`). So
`ω(G) ≤ theta Gᶜ ≤ χ(G)`, and Tardos's function `k ≤ theta Gᶜ` is monotone, true on graphs with
a `k`-clique and false on `(k-1)`-colourable graphs.
-/

namespace SP61

open Finset

theorem ifp {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifn {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

variable {V : Type*}

/-- `t` is the value of an orthonormal representation of `G` with a handle: unit vectors `u i`,
orthogonal for different non-adjacent vertices, and a unit vector `c` with
`1 / ⟨c, u i⟩² ≤ t` for every vertex. -/
def Feasible (G : SimpleGraph V) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)),
    ‖c‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i j, i ≠ j → ¬ G.Adj i j → inner ℝ (u i) (u j) = 0) ∧
    ∀ i, 1 ≤ t * (inner ℝ c (u i)) ^ 2

/-- The Lovász theta number. -/
noncomputable def theta (G : SimpleGraph V) : ℝ := sInf {t | Feasible G t}

theorem feasible_mono {G H : SimpleGraph V} (h : G ≤ H) {t : ℝ} (ht : Feasible G t) :
    Feasible H t := by
  obtain ⟨h0, d, u, c, hc, hu, ho, hv⟩ := ht
  exact ⟨h0, d, u, c, hc, hu, fun i j hij hn => ho i j hij (fun ha => hn (h ha)), hv⟩

/-- An independent set is no larger than any feasible value. -/
theorem indep_le (G : SimpleGraph V) (t : ℝ) (ht : Feasible G t) (I : Finset V)
    (hI : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj i j) : (I.card : ℝ) ≤ t := by
  classical
  obtain ⟨h0, d, u, c, hc, hu, ho, hv⟩ := ht
  have hon : Orthonormal ℝ (fun i : I => u i.1) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · rw [ifp hij, hij, real_inner_self_eq_norm_sq, hu]; norm_num
    · rw [ifn hij]
      exact ho i.1 j.1 (fun e => hij (Subtype.ext e)) (hI i.1 i.2 j.1 j.2 (fun e => hij (Subtype.ext e)))
  have bes := hon.sum_inner_products_le (x := c) (s := Finset.univ)
  rw [hc] at bes
  have e : ∑ i : I, ‖inner ℝ (u i.1) c‖ ^ 2 = ∑ i : I, (inner ℝ c (u i.1)) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  rw [e] at bes
  have h1 : (I.card : ℝ) ≤ ∑ i : I, t * (inner ℝ c (u i.1)) ^ 2 := by
    calc (I.card : ℝ) = ∑ _i : I, (1 : ℝ) := by simp
      _ ≤ ∑ i : I, t * (inner ℝ c (u i.1)) ^ 2 := Finset.sum_le_sum (fun i _ => hv i.1)
  rw [← Finset.mul_sum] at h1
  have h2 : t * ∑ i : I, (inner ℝ c (u i.1)) ^ 2 ≤ t * 1 :=
    mul_le_mul_of_nonneg_left (by simpa using bes) h0
  linarith

/-- A colouring of the complement with `k` colours gives the feasible value `k`. -/
theorem colour_feasible [Fintype V] (G : SimpleGraph V) (k : ℕ) (C : Gᶜ.Coloring (Fin k)) :
    Feasible G k := by
  classical
  refine ⟨Nat.cast_nonneg _, ?_⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hV : ∀ i : V, False := fun i => (C i).elim0
    exact ⟨1, fun i => (hV i).elim, (EuclideanSpace.basisFun (Fin 1) ℝ) 0,
      (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0, fun i => (hV i).elim,
      fun i => (hV i).elim, fun i => (hV i).elim⟩
  · set b := EuclideanSpace.basisFun (Fin k) ℝ with hb
    have hon := b.orthonormal
    have hite := orthonormal_iff_ite.mp hon
    have kr : (0 : ℝ) < k := by exact_mod_cast hk
    set s : ℝ := (Real.sqrt k)⁻¹ with hs
    have s2 : s * s * k = 1 := by
      rw [hs, ← mul_inv, Real.mul_self_sqrt kr.le]
      field_simp
    have hin : ∀ a : Fin k, inner ℝ (s • ∑ j, b j) (b a) = s := by
      intro a
      rw [inner_smul_left, sum_inner]
      simp [hite]
    refine ⟨k, fun i => b (C i), s • ∑ j, b j, ?_, fun i => hon.1 _, ?_, ?_⟩
    · have h1 : ‖s • ∑ j, b j‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_smul_right, inner_sum]
        simp only [hin]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      have h2 : 0 ≤ ‖s • ∑ j, b j‖ := norm_nonneg _
      nlinarith
    · intro i j hij hn
      have hadj : Gᶜ.Adj i j := (SimpleGraph.compl_adj G i j).mpr ⟨hij, hn⟩
      rw [hite, ifn (C.valid hadj)]
    · intro i
      rw [hin]
      nlinarith

theorem feasible_nonempty [Fintype V] (G : SimpleGraph V) : {t | Feasible G t}.Nonempty := by
  obtain ⟨C⟩ := SimpleGraph.colorable_of_fintype Gᶜ
  exact ⟨_, colour_feasible G _ C⟩

theorem feasible_bdd (G : SimpleGraph V) : BddBelow {t | Feasible G t} :=
  ⟨0, fun _ ht => ht.1⟩

/-- `α(G) ≤ ϑ(G)`. -/
theorem indep_le_theta [Fintype V] (G : SimpleGraph V) (I : Finset V)
    (hI : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj i j) : (I.card : ℝ) ≤ theta G :=
  le_csInf (feasible_nonempty G) (fun t ht => indep_le G t ht I hI)

/-- `ϑ(G) ≤ χ(Gᶜ)`. -/
theorem theta_le_colour [Fintype V] (G : SimpleGraph V) (k : ℕ) (h : Gᶜ.Colorable k) :
    theta G ≤ k := by
  obtain ⟨C⟩ := h
  exact csInf_le (feasible_bdd G) (colour_feasible G k C)

/-- More edges, smaller theta. -/
theorem theta_anti [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) : theta H ≤ theta G :=
  csInf_le_csInf (feasible_bdd H) (feasible_nonempty G) (fun _ ht => feasible_mono h ht)

/-- Tardos's function: `k ≤ ϑ(Gᶜ)`. -/
def tardos (k : ℕ) (G : SimpleGraph V) : Prop := (k : ℝ) ≤ theta Gᶜ

/-- It is monotone in the graph. -/
theorem tardos_mono [Fintype V] (k : ℕ) {G H : SimpleGraph V} (h : G ≤ H) (hG : tardos k G) :
    tardos k H :=
  le_trans hG (theta_anti (compl_le_compl h))

/-- It is true on every graph with a clique of `k` vertices. -/
theorem tardos_of_clique [Fintype V] (k : ℕ) (G : SimpleGraph V) (K : Finset V)
    (hK : K.card = k) (hc : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G.Adj i j) : tardos k G := by
  unfold tardos
  rw [← hK]
  exact indep_le_theta Gᶜ K (fun i hi j hj hij hadj =>
    ((SimpleGraph.compl_adj G i j).mp hadj).2 (hc i hi j hj hij))

/-- It is false on every graph that can be coloured with fewer than `k` colours. -/
theorem not_tardos_of_colourable [Fintype V] (k m : ℕ) (hm : m < k) (G : SimpleGraph V)
    (h : G.Colorable m) : ¬ tardos k G := by
  unfold tardos
  have h1 : theta Gᶜ ≤ m := theta_le_colour Gᶜ m (by rw [compl_compl]; exact h)
  have h2 : (m : ℝ) < k := by exact_mod_cast hm
  linarith

end SP61

#print axioms SP61.indep_le_theta
#print axioms SP61.theta_le_colour
#print axioms SP61.tardos_mono
#print axioms SP61.not_tardos_of_colourable

#print axioms SP61.indep_le_theta
#print axioms SP61.theta_le_colour
#print axioms SP61.tardos_mono

-- End of lovasz-theta/lean/Theta.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_bea1a3b3
