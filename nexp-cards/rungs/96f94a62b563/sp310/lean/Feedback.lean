import Mathlib

/-
  nexp-cards/rungs/96f94a62b563/sp310/lean/Feedback.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_90738987.
-/

/-!
# Quadratic self-feedback leaves no linear graph coordinates

`S` is the set of `(x, y, z)` with `z_j = (x_j + r_j(z)) y_j`, where `r_j(z) = z_j z_(c j)` on the coordinates
`j` with `I j` and `0` elsewhere. `core`: for all linear `α`, `β` there are `d ≠ 0` and two points of `S`
that differ by `(α d, β d, d)`. `no_graph`: every `n`-dimensional subspace contains a nonzero difference of two
points of `S`.
-/

namespace SP310

/-- The per-coordinate condition for a pair of points differing by `(a, b, c)`. -/
def pred (zj cj aj bj ρ ρ' : ZMod 2) : Prop :=
  (cj = 0 ∧ zj = 0) ∨ (cj = 0 ∧ zj = 1 ∧ bj = 0 ∧ aj = ρ + ρ') ∨ (cj = 1 ∧ (bj = 1 ∨ aj + ρ + ρ' = 1))

instance (zj cj aj bj ρ ρ' : ZMod 2) : Decidable (pred zj cj aj bj ρ ρ') := by unfold pred; infer_instance

theorem coord : ∀ zj cj aj bj ρ ρ' : ZMod 2, pred zj cj aj bj ρ ρ' →
    ∃ x y : ZMod 2, zj = (x + ρ) * y ∧ zj + cj = (x + aj + ρ') * (y + bj) := by decide

/-- The finite core: whatever the eight relevant entries of `α`, `β` and the bit `ε` are, one of the candidate
pairs passes the conditions at the two coordinates `i`, `k`. -/
theorem finite_core : ∀ aii aki aik akk bii bki bik bkk ε : ZMod 2, ∃ ci ck zi zk : ZMod 2,
    (ci ≠ 0 ∨ ck ≠ 0) ∧
    pred zi ci (ci * aii + ck * aik) (ci * bii + ck * bik) (zi * zk) ((zi + ci) * (zk + ck)) ∧
    pred zk ck (ci * aki + ck * akk) (ci * bki + ck * bkk) (ε * (zk * zi)) (ε * ((zk + ck) * (zi + ci))) := by
  decide

variable {n : ℕ} (I : Fin n → Prop) [DecidablePred I] (c : Fin n → Fin n)

/-- The feedback. -/
def r (j : Fin n) (z : Fin n → ZMod 2) : ZMod 2 := if I j then z j * z (c j) else 0

/-- The accept set. -/
def S (x y z : Fin n → ZMod 2) : Prop := ∀ j, z j = (x j + r I c j z) * y j

theorem real (α β : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (d z : Fin n → ZMod 2)
    (h : ∀ j, pred (z j) (d j) (α d j) (β d j) (r I c j z) (r I c j (z + d))) :
    ∃ x y : Fin n → ZMod 2, S I c x y z ∧ S I c (x + α d) (y + β d) (z + d) := by
  choose x y hxy using fun j => coord _ _ _ _ _ _ (h j)
  exact ⟨x, y, fun j => (hxy j).1, fun j => by simpa [Pi.add_apply] using (hxy j).2⟩

/-- **Core.** -/
theorem core (hc : ∀ j, c j ≠ j) (i : Fin n) (hi : I i)
    (α β : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    ∃ d : Fin n → ZMod 2, d ≠ 0 ∧ ∃ x y z : Fin n → ZMod 2,
      S I c x y z ∧ S I c (x + α d) (y + β d) (z + d) := by
  obtain ⟨k, hk⟩ : ∃ k, k = c i := ⟨_, rfl⟩
  have hki : k ≠ i := hk ▸ hc i
  let ei : Fin n → ZMod 2 := Pi.single i 1
  let ek : Fin n → ZMod 2 := Pi.single k 1
  let ε : ZMod 2 := if (I k ∧ c k = i) then 1 else 0
  obtain ⟨ci, ck, zi, zk, hne, hpi, hpk⟩ :=
    finite_core (α ei i) (α ei k) (α ek i) (α ek k) (β ei i) (β ei k) (β ek i) (β ek k) ε
  let d : Fin n → ZMod 2 := ci • ei + ck • ek
  let z : Fin n → ZMod 2 := zi • ei + zk • ek
  have di : d i = ci := by simp [d, ei, ek, hki.symm]
  have dk : d k = ck := by simp [d, ei, ek, hki]
  have dj : ∀ j, j ≠ i → j ≠ k → d j = 0 := by intro j h1 h2; simp [d, ei, ek, h1, h2]
  have zi' : z i = zi := by simp [z, ei, ek, hki.symm]
  have zk' : z k = zk := by simp [z, ei, ek, hki]
  have zj : ∀ j, j ≠ i → j ≠ k → z j = 0 := by intro j h1 h2; simp [z, ei, ek, h1, h2]
  have hα : ∀ j, α d j = ci * α ei j + ck * α ek j := by intro j; simp [d, map_add, map_smul]
  have hβ : ∀ j, β d j = ci * β ei j + ck * β ek j := by intro j; simp [d, map_add, map_smul]
  have ri : ∀ w : Fin n → ZMod 2, r I c i w = w i * w k := by
    intro w; unfold r; rw [if_pos hi, hk]
  have rk : ∀ w : Fin n → ZMod 2, (∀ j, j ≠ i → j ≠ k → w j = 0) → r I c k w = ε * (w k * w i) := by
    intro w hw
    unfold r
    by_cases hIk : I k
    · by_cases hck : c k = i
      · simp [ε, hIk, hck]
      · have : w (c k) = 0 := hw _ hck (hc k)
        simp [ε, hIk, hck, this]
    · simp [ε, hIk]
  have rj : ∀ j, j ≠ i → j ≠ k → ∀ w : Fin n → ZMod 2, w j = 0 → r I c j w = 0 := by
    intro j _ _ w hw; unfold r; split_ifs <;> simp [hw]
  have hzd : ∀ j, j ≠ i → j ≠ k → (z + d) j = 0 := by
    intro j h1 h2; simp [zj j h1 h2, dj j h1 h2]
  refine ⟨d, ?_, ?_⟩
  · intro h0
    have h1 : ci = 0 := by rw [← di, h0]; rfl
    have h2 : ck = 0 := by rw [← dk, h0]; rfl
    rcases hne with h | h
    · exact h h1
    · exact h h2
  · obtain ⟨x, y, h1, h2⟩ := real I c α β d z (by
      intro j
      by_cases hji : j = i
      · subst hji
        rw [zi', di, hα, hβ, ri, ri, Pi.add_apply, Pi.add_apply, zi', zk', di, dk]
        exact hpi
      · by_cases hjk : j = k
        · subst hjk
          rw [zk', dk, hα, hβ, rk z zj, rk (z + d) hzd, Pi.add_apply, Pi.add_apply, zi', zk', di, dk]
          exact hpk
        · left
          exact ⟨dj j hji hjk, zj j hji hjk⟩)
    exact ⟨x, y, z, h1, h2⟩

theorem neg_fun (v : Fin n → ZMod 2) : -v = v := by
  funext j
  have h : ∀ a : ZMod 2, -a = a := by decide
  exact h (v j)

theorem r_zero (j : Fin n) : r I c j 0 = 0 := by simp [r]

/-- **No linear graph coordinates.** Every `n`-dimensional subspace contains the difference of two different
points of `S`. -/
theorem no_graph (hc : ∀ j, c j ≠ j) (i : Fin n) (hi : I i)
    (Zs : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hdim : Module.finrank (ZMod 2) Zs = n) :
    ∃ x y z x' y' z' : Fin n → ZMod 2, S I c x y z ∧ S I c x' y' z' ∧
      (x, y, z) ≠ (x', y', z') ∧ (x' - x, y' - y, z' - z) ∈ Zs := by
  by_cases h : ∃ p ∈ Zs, p ≠ 0 ∧ p.2.2 = 0
  · obtain ⟨p, hp, hne, hz⟩ := h
    refine ⟨p.1, 0, 0, 0, p.2.1, 0, ?_, ?_, ?_, ?_⟩
    · intro j; simp
    · intro j; simp [r_zero]
    · intro heq
      apply hne
      have h1 : p.1 = 0 := congrArg Prod.fst heq
      have h2 : (0 : Fin n → ZMod 2) = p.2.1 := congrArg (fun t => t.2.1) heq
      exact Prod.ext h1 (Prod.ext h2.symm hz)
    · have : ((0 : Fin n → ZMod 2) - p.1, p.2.1 - (0 : Fin n → ZMod 2), (0 : Fin n → ZMod 2) - 0) = p := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [neg_fun]
        · simp
        · simp [hz]
      rw [this]; exact hp
  · push Not at h
    let π : Zs →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      (LinearMap.snd (ZMod 2) _ _).comp ((LinearMap.snd (ZMod 2) _ _).comp Zs.subtype)
    have hinj : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      have hq' : (q : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2)).2.2 = 0 := hq
      refine Subtype.ext ?_
      by_contra hne
      exact h q q.2 hne hq'
    have hfin : Module.finrank (ZMod 2) Zs = Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
      rw [hdim, Module.finrank_fin_fun]
    have hsurj : Function.Surjective π :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
    let e : Zs ≃ₗ[ZMod 2] (Fin n → ZMod 2) := LinearEquiv.ofBijective π ⟨hinj, hsurj⟩
    let α : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      (LinearMap.fst (ZMod 2) _ _).comp (Zs.subtype.comp e.symm.toLinearMap)
    let β : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      (LinearMap.fst (ZMod 2) _ _).comp ((LinearMap.snd (ZMod 2) _ _).comp (Zs.subtype.comp e.symm.toLinearMap))
    obtain ⟨d, hd, x, y, z, h1, h2⟩ := core I c hc i hi α β
    refine ⟨x, y, z, x + α d, y + β d, z + d, h1, h2, ?_, ?_⟩
    · intro heq
      apply hd
      have h3 : z = z + d := congrArg (fun t => t.2.2) heq
      have : z + d = z + 0 := by rw [add_zero]; exact h3.symm
      exact add_left_cancel this
    · have hd' : ((e.symm d : Zs) : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2)).2.2 = d := by
        have := e.apply_symm_apply d
        exact this
      have : (x + α d - x, y + β d - y, z + d - z) =
          ((e.symm d : Zs) : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2)) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [α]
        · simp [β]
        · simp [hd']
      rw [this]
      exact (e.symm d).2

end SP310

#print axioms SP310.core
#print axioms SP310.no_graph

-- End of nexp-cards/rungs/96f94a62b563/sp310/lean/Feedback.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_90738987
