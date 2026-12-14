import SP271.TableauFinal
import SP271.PUnion
import SP271.Closure
import SP271.FPT
import PEqualNP.Defs.MetaComplexity

/-
  machine-kit/SP271/Circuits.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_22bffe19.
-/

/-!
# Polynomial time has polynomial-size circuits

`P_subset_PPoly`, an input-substitution lemma for circuits (each input of the old circuit is fed by an input of
the new one or by a constant, at the cost of two gates), and `pair_circuit`: a polynomial-time relation on
`encodePair` has, for all lengths `n` and `ℓ`, a fan-in-two circuit of polynomial size on the `n + ℓ` inputs
`x ++ w` deciding `(x, w) ∈ R`. The tableau construction itself is `SP271.Tableau.dtime_size`, copied from
pequalnp-proofs main.
-/

namespace SP271

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271.Machines

/-- **P ⊆ P/poly** on the house definitions. -/
theorem P_subset_PPoly : PEqualNP.Library.P ⊆ PEqualNP.CircuitLowerBounds.PPoly := by
  intro L hL
  obtain ⟨k, hk⟩ := (SP271.P_eq_union_DTIME L).1 hL
  obtain ⟨c, hc⟩ := Tableau.dtime_size _ L hk
  refine ⟨Polynomial.C c * (Polynomial.X ^ k + Polynomial.C k + Polynomial.X + 1) ^ 3, ?_⟩
  have : (fun n : ℕ => (Polynomial.C c * (Polynomial.X ^ k + Polynomial.C k + Polynomial.X + 1) ^ 3).eval n) =
      fun n : ℕ => c * (n ^ k + k + n + 1) ^ 3 := by
    funext n; simp
  rw [this]
  exact hc

/-! ## Substituting the inputs of a circuit -/

/-- Where wire `r` of the old circuit (on `N` inputs) goes in the new one (on `M` inputs, then the constants
`true` at `M` and `false` at `M + 1`, then the gates). -/
def reW (N M : ℕ) (σ : ℕ → ℕ) (r : ℕ) : ℕ := if r < N then σ r else r - N + (M + 2)

/-- The circuit with its inputs substituted. -/
def substC (N M : ℕ) (σ : ℕ → ℕ) (C : Circuit) : Circuit :=
  ⟨⟨GateOp.not, []⟩ :: ⟨GateOp.not, [M]⟩ ::
    C.gates.map (fun g => ⟨g.op, g.inputs.map (reW N M σ)⟩), reW N M σ C.output⟩

theorem getD_snoc' (l : List Bool) (b : Bool) (r : ℕ) :
    (l ++ [b]).getD r false =
      if r < l.length then l.getD r false else if r = l.length then b else false := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem subst_fold (N M : ℕ) (σ : ℕ → ℕ) (hσ : ∀ r, r < N → σ r < M + 2) :
    ∀ (gs : List Gate) (W V : List Bool) (k : ℕ), W.length = N + k → V.length = M + 2 + k →
    (∀ r, V.getD (reW N M σ r) false = W.getD r false) →
    ∀ r, ((gs.map (fun g => (⟨g.op, g.inputs.map (reW N M σ)⟩ : Gate))).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) V).getD
          (reW N M σ r) false =
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W).getD r false
  | [], W, V, k, _, _, h => by simpa using h
  | g :: gs, W, V, k, hW, hV, h => by
      simp only [List.map_cons, List.foldl_cons]
      refine subst_fold N M σ hσ gs _ _ (k + 1) (by simp [hW]; omega) (by simp [hV]; omega) ?_
      intro r
      have hval : (List.map (fun i => V.getD i false) (List.map (reW N M σ) g.inputs)) =
          List.map (fun i => W.getD i false) g.inputs := by
        rw [List.map_map]
        exact List.map_congr_left (fun i _ => h i)
      rw [hval, getD_snoc', getD_snoc', hV, hW]
      by_cases hr : r < N
      · have h1 := hσ r hr
        have e : reW N M σ r = σ r := by simp [reW, hr]
        rw [e, if_pos (by omega), if_pos (by omega), ← e]
        exact h r
      · have e : reW N M σ r = r - N + (M + 2) := by simp [reW, hr]
        by_cases h2 : r < N + k
        · rw [if_pos (by rw [e]; omega), if_pos h2]
          exact h r
        · rw [if_neg (by rw [e]; omega), if_neg h2]
          by_cases h3 : r = N + k
          · rw [if_pos (by rw [e]; omega), if_pos h3]
          · rw [if_neg (by rw [e]; omega), if_neg h3]

/-- **Input substitution.** If every input `r < N` of `C` is fed from position `σ r` of `y ++ [true, false]`
and that position carries the bit `z[r]`, the substituted circuit on `y` computes what `C` computes on `z`. -/
theorem subst_eval (N M : ℕ) (σ : ℕ → ℕ) (C : Circuit) (y z : List Bool) (hy : y.length = M)
    (hz : z.length = N) (hσ : ∀ r, r < N → σ r < M + 2)
    (hv : ∀ r, r < N → (y ++ [true, false]).getD (σ r) false = z.getD r false) :
    (substC N M σ C).eval y = C.eval z := by
  simp only [Circuit.eval, Circuit.wires, substC, List.foldl_cons]
  have h0 : (y ++ [GateOp.not.eval (List.map (fun i => y.getD i false) [])]) ++
      [GateOp.not.eval (List.map (fun i =>
        (y ++ [GateOp.not.eval (List.map (fun i => y.getD i false) [])]).getD i false) [M])] =
      y ++ [true, false] := by
    simp [GateOp.eval, List.getD_eq_getElem?_getD, ← hy]
  rw [h0]
  refine subst_fold N M σ hσ C.gates z (y ++ [true, false]) 0 (by simp [hz]) (by simp [hy]) ?_ C.output
  intro r
  by_cases hr : r < N
  · have e : reW N M σ r = σ r := by simp [reW, hr]
    rw [e]; exact hv r hr
  · have e : reW N M σ r = r - N + (M + 2) := by simp [reW, hr]
    rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp [hy]), List.getElem?_eq_none (by simp [hz]; omega)]

theorem subst_fanIn (N M : ℕ) (σ : ℕ → ℕ) (C : Circuit) (h : FanInTwo C) :
    FanInTwo (substC N M σ C) := by
  intro g hg
  simp only [substC, List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | rfl | ⟨g', hg', rfl⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨(h g' hg').1, by simpa using (h g' hg').2⟩

theorem subst_size (N M : ℕ) (σ : ℕ → ℕ) (C : Circuit) : (substC N M σ C).size = C.size + 2 := by
  simp [substC, Circuit.size]

/-! ## Circuits for pair relations -/

theorem pr_getD : ∀ (x w : List Bool) (r : ℕ), (pr x w).getD r false =
    if r < 2 * x.length then (if r % 2 = 0 then true else x.getD (r / 2) false)
    else if r = 2 * x.length then false else w.getD (r - 2 * x.length - 1) false
  | [], w, 0 => by simp [pr]
  | [], w, r + 1 => by simp [pr]
  | b :: x, w, 0 => by
      have e : pr (b :: x) w = true :: b :: pr x w := by simp [pr]
      have c : 0 < 2 * (b :: x).length := by simp
      rw [e, if_pos c]
      simp
  | b :: x, w, 1 => by
      have e : pr (b :: x) w = true :: b :: pr x w := by simp [pr]
      have c : 1 < 2 * (b :: x).length := by simp; omega
      rw [e, if_pos c]
      simp
  | b :: x, w, r + 2 => by
      have ih := pr_getD x w r
      have e : pr (b :: x) w = true :: b :: pr x w := by simp [pr]
      rw [e, List.getD_cons_succ, List.getD_cons_succ, ih]
      have h1 : (r + 2) % 2 = r % 2 := by omega
      have h2 : (r + 2) / 2 = r / 2 + 1 := by omega
      have h3 : (b :: x).getD ((r + 2) / 2) false = x.getD (r / 2) false := by
        rw [h2, List.getD_cons_succ]
      have c1 : (r + 2 < 2 * (x.length + 1)) ↔ r < 2 * x.length := by omega
      have c2 : (r + 2 = 2 * (x.length + 1)) ↔ r = 2 * x.length := by omega
      have c3 : r + 2 - 2 * (x.length + 1) - 1 = r - 2 * x.length - 1 := by omega
      rw [h1, h3]
      simp only [List.length_cons, c1, c2, c3]

/-- The wiring from the inputs `x ++ w` (with `|x| = n`) to the code `pr x w`. -/
def prWire (n ℓ : ℕ) (r : ℕ) : ℕ :=
  if r < 2 * n then (if r % 2 = 0 then n + ℓ else r / 2)
  else if r = 2 * n then n + ℓ + 1 else n + (r - 2 * n - 1)

/-- **A polynomial-time relation on pairs has polynomial-size circuits on the concatenated inputs.** -/
theorem pair_circuit (R : Set (List Bool × List Bool))
    (hR : DecidableInPolyTime encodePair R) :
    ∃ c d : ℕ, ∀ n ℓ : ℕ, ∃ C : Circuit, FanInTwo C ∧ C.size ≤ c * (n + ℓ + 1) ^ d ∧
      ∀ x w : List Bool, x.length = n → w.length = ℓ → (C.eval (x ++ w) = true ↔ (x, w) ∈ R) := by
  obtain ⟨f, hf, hc⟩ := hR
  have hP : ({z : List Bool | f (fstS z, sndS z) = true} : Language Bool) ∈ P :=
    P_of_PT (b := fun z => f (fstS z, sndS z)) (PT.of_pair_dec hc)
  obtain ⟨p, hp⟩ := P_subset_PPoly hP
  refine ⟨(∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * 2 ^ p.natDegree + 2, p.natDegree,
    fun n ℓ => ?_⟩
  obtain ⟨C0, hfan, hsize, hdec⟩ := hp (2 * n + 1 + ℓ)
  refine ⟨substC (2 * n + 1 + ℓ) (n + ℓ) (prWire n ℓ) C0, subst_fanIn _ _ _ C0 hfan, ?_, ?_⟩
  · rw [subst_size]
    have h1 := poly_bound p (2 * n + 1 + ℓ)
    have h2 : (2 * n + 1 + ℓ + 1) ^ p.natDegree ≤ (2 * (n + ℓ + 1)) ^ p.natDegree :=
      Nat.pow_le_pow_left (by omega) _
    rw [mul_pow] at h2
    have h3 := Nat.mul_le_mul_left (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) h2
    have h4 : 1 ≤ (n + ℓ + 1) ^ p.natDegree := Nat.one_le_pow _ _ (by omega)
    have e : ((∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * 2 ^ p.natDegree + 2) *
        (n + ℓ + 1) ^ p.natDegree =
        (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) *
          (2 ^ p.natDegree * (n + ℓ + 1) ^ p.natDegree) + 2 * (n + ℓ + 1) ^ p.natDegree := by ring
    rw [e]
    have h5 : C0.size ≤ p.eval (2 * n + 1 + ℓ) := hsize
    omega
  · intro x w hx hw
    have hsub := subst_eval (2 * n + 1 + ℓ) (n + ℓ) (prWire n ℓ) C0 (x ++ w) (pr x w)
      (by simp [hx, hw]) (by rw [pr_length, hx, hw])
      (fun r hr => by unfold prWire; split_ifs <;> omega)
      (fun r hr => by
        rw [pr_getD, hx]
        unfold prWire
        simp only [List.getD_eq_getElem?_getD]
        by_cases h1 : r < 2 * n
        · rw [if_pos h1, if_pos h1]
          by_cases h2 : r % 2 = 0
          · rw [if_pos h2, if_pos h2, List.getElem?_append_right (by simp [hx, hw])]
            simp [hx, hw]
          · rw [if_neg h2, if_neg h2, List.append_assoc,
              List.getElem?_append_left (by rw [hx]; omega)]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : r = 2 * n
          · rw [if_pos h2, if_pos h2, List.getElem?_append_right (by simp [hx, hw])]
            simp [hx, hw]
          · rw [if_neg h2, if_neg h2, List.append_assoc,
              List.getElem?_append_right (by rw [hx]; omega),
              List.getElem?_append_left (by rw [hx, hw]; omega), hx]
            congr 2
            omega)
    rw [hsub, hdec (pr x w) (by rw [pr_length, hx, hw])]
    show f (fstS (pr x w), sndS (pr x w)) = true ↔ _
    rw [fstS_pr, sndS_pr]
    exact (hf (x, w)).symm

end SP271

#print axioms SP271.P_subset_PPoly
#print axioms SP271.subst_eval
#print axioms SP271.pair_circuit

-- End of machine-kit/SP271/Circuits.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_22bffe19
