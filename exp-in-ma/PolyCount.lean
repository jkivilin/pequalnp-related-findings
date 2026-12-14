import Mathlib

/-
  exp-in-ma/PolyCount.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_759cffbf.
-/

/-!
# The algebra for cut 3, in one file

Mathlib only. The contents of `SumCheck.lean` and `Arith.lean`, then: the multilinear
extension of a Boolean function of named variables as a sum over assignments (`mleL`), the
product over a list of local checks (`gprod`), its values on the cube (`gprod_eval`), its
degree (`gprod_deg`), and the cube sum as a count (`sum_cnt`, `cnt_le`, `cnt_pos`).
-/

namespace SP83

section sumcheck

open Polynomial

variable {F : Type} [Field F]

theorem ifp {c : Prop} [Decidable c] {β : Type} (a b : β) (h : c) : (if c then a else b) = a := by
  simp [h]
theorem ifn {c : Prop} [Decidable c] {β : Type} (a b : β) (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-- The verifier's run against the prover `P` from the prefix `pre` with claim `c`. -/
def acc (S : List F → F) (Φ : List F → F[X] → F) (d : ℕ → ℕ) (P : List F → F[X]) :
    List F → F → List F → Prop
  | pre, c, [] => c = S pre
  | pre, c, t :: rest =>
    (P pre).natDegree ≤ d pre.length ∧ Φ pre (P pre) = c ∧
      acc S Φ d P (pre ++ [t]) ((P pre).eval t) rest

/-- Two distinct polynomials of degree at most `D` agree at no more than `D` points. -/
theorem agree_card [Fintype F] [DecidableEq F] (p q : F[X]) (D : ℕ) (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (hne : p ≠ q) : (Finset.univ.filter (fun t : F => p.eval t = q.eval t)).card ≤ D := by
  have h0 : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : Finset.univ.filter (fun t : F => p.eval t = q.eval t) ⊆ (p - q).roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots h0, IsRoot.def, eval_sub, sub_eq_zero]
    exact (Finset.mem_filter.mp ht).2
  calc (Finset.univ.filter (fun t : F => p.eval t = q.eval t)).card
      ≤ (p - q).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (p - q).roots := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := card_roots' _
    _ ≤ D := (natDegree_sub_le p q).trans (max_le hp hq)

open scoped Classical in
/-- Soundness: a false claim is accepted for at most `(∑ d) |F|^(k-1)` challenge vectors. -/
theorem sound [Fintype F] [DecidableEq F] (S : List F → F) (Φ : List F → F[X] → F) (d : ℕ → ℕ) (P h : List F → F[X])
    (hd : ∀ pre, (h pre).natDegree ≤ d pre.length) (hΦ : ∀ pre, Φ pre (h pre) = S pre)
    (hev : ∀ pre t, (h pre).eval t = S (pre ++ [t])) :
    ∀ (k : ℕ) (pre : List F) (c : F), c ≠ S pre →
      (Finset.univ.filter (fun r : Fin k → F => acc S Φ d P pre c (List.ofFn r))).card
        ≤ (∑ i ∈ Finset.range k, d (pre.length + i)) * Fintype.card F ^ (k - 1) := by
  intro k
  induction k with
  | zero =>
    intro pre c hc
    have : Finset.univ.filter (fun r : Fin 0 → F => acc S Φ d P pre c (List.ofFn r)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro r _ hr
      rw [List.ofFn_zero] at hr
      exact hc hr
    rw [this]
    exact Nat.zero_le _
  | succ k ih =>
    intro pre c hc
    by_cases hok : (P pre).natDegree ≤ d pre.length ∧ Φ pre (P pre) = c
    swap
    · have : Finset.univ.filter
          (fun r : Fin (k + 1) → F => acc S Φ d P pre c (List.ofFn r)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro r _ hr
        rw [List.ofFn_succ] at hr
        exact hok ⟨hr.1, hr.2.1⟩
      rw [this]
      exact Nat.zero_le _
    have hne : P pre ≠ h pre := by
      intro he
      apply hc
      rw [← hok.2, he, hΦ]
    set Rt := Finset.univ.filter (fun t : F => (P pre).eval t = (h pre).eval t) with hRt
    have hR : Rt.card ≤ d pre.length := agree_card _ _ _ hok.1 (hd pre) hne
    set B := (∑ i ∈ Finset.range k, d (pre.length + 1 + i)) * Fintype.card F ^ (k - 1) with hB
    have htail : ∀ t : F, t ∉ Rt →
        (Finset.univ.filter (fun r' : Fin k → F =>
          acc S Φ d P (pre ++ [t]) ((P pre).eval t) (List.ofFn r'))).card ≤ B := by
      intro t ht
      have hcl : (P pre).eval t ≠ S (pre ++ [t]) := by
        rw [← hev]
        intro he
        exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      have := ih (pre ++ [t]) _ hcl
      rw [List.length_append, List.length_cons, List.length_nil] at this
      exact this
    set A := Finset.univ.filter
      (fun r : Fin (k + 1) → F => acc S Φ d P pre c (List.ofFn r)) with hA
    have hinj : ∀ a b : Fin (k + 1) → F, a 0 = b 0 → Fin.tail a = Fin.tail b → a = b := by
      intro a b h0 ht
      rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h0, ht]
    -- the part with a lucky first challenge
    have h1 : (A.filter (fun r => r 0 ∈ Rt)).card ≤ Rt.card * Fintype.card F ^ k := by
      have := Finset.card_le_card_of_injOn (s := A.filter (fun r => r 0 ∈ Rt))
        (t := Rt ×ˢ (Finset.univ : Finset (Fin k → F)))
        (fun r => (r 0, Fin.tail r))
        (fun r hr => Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2, Finset.mem_univ _⟩)
        (fun a _ b _ hab => hinj a b (congrArg Prod.fst hab) (congrArg Prod.snd hab))
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at this
      exact this
    -- the part where the claim stays false
    have h2 : (A.filter (fun r => r 0 ∉ Rt)).card ≤ Fintype.card F * B := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun r : Fin (k + 1) → F => r 0)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine (Finset.sum_le_card_nsmul _ _ B (fun t _ => ?_)).trans (by
        rw [Finset.card_univ, smul_eq_mul])
      by_cases ht : t ∈ Rt
      · have : (A.filter (fun r => r 0 ∉ Rt)).filter (fun r => r 0 = t) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro r hr h0
          exact (Finset.mem_filter.mp hr).2 (h0 ▸ ht)
        rw [this]
        exact Nat.zero_le _
      · refine (Finset.card_le_card_of_injOn (fun r => Fin.tail r) (fun r hr => ?_)
          (fun a ha b hb hab => ?_)).trans (htail t ht)
        · have hr' := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
          have hrA := (Finset.mem_filter.mp (Finset.mem_filter.mp hr'.1).1).2
          rw [List.ofFn_succ] at hrA
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [← hr'.2]
          exact hrA.2.2
        · have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          exact hinj a b (ha'.trans hb'.symm) hab
    have hsplit : A.card = (A.filter (fun r => r 0 ∈ Rt)).card
        + (A.filter (fun r => r 0 ∉ Rt)).card :=
      (Finset.card_filter_add_card_filter_not (s := A) (fun r => r 0 ∈ Rt)).symm
    have hsum : ∑ i ∈ Finset.range (k + 1), d (pre.length + i)
        = d pre.length + ∑ i ∈ Finset.range k, d (pre.length + 1 + i) := by
      rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1 i])
    have hq : Fintype.card F * B
        ≤ (∑ i ∈ Finset.range k, d (pre.length + 1 + i)) * Fintype.card F ^ k := by
      rw [hB]
      cases k with
      | zero => simp
      | succ j =>
        rw [Nat.add_sub_cancel, pow_succ]
        exact le_of_eq (by ring)
    rw [hsplit, hsum, Nat.add_sub_cancel, Nat.add_mul]
    exact Nat.add_le_add (h1.trans (Nat.mul_le_mul_right _ hR)) (h2.trans hq)

/-! ## The sum-check for a polynomial of individual degree at most `d` -/

/-- A point from a list of coordinates (zero beyond the list). -/
def pt (l : List F) : ℕ → F := fun j => l.getD j 0

/-- The sum over `k` further Boolean coordinates. -/
def sumB : ℕ → (List F → F) → List F → F
  | 0, f, pre => f pre
  | k + 1, f, pre => sumB k f (pre ++ [0]) + sumB k f (pre ++ [1])

/-- The value of `g` at the first `m` coordinates of a list. -/
noncomputable def gval (g : MvPolynomial ℕ F) (m : ℕ) (l : List F) : F :=
  MvPolynomial.eval (pt (l.take m)) g

/-- The true partial sum after the challenges `pre`. -/
noncomputable def Sg (g : MvPolynomial ℕ F) (m : ℕ) (pre : List F) : F :=
  sumB (m - pre.length) (gval g m) pre

noncomputable def ptP (l : List F[X]) : ℕ → F[X] := fun j => l.getD j 0

noncomputable def gvalP (g : MvPolynomial ℕ F) (m : ℕ) (l : List F[X]) : F[X] :=
  MvPolynomial.eval₂ C (ptP (l.take m)) g

noncomputable def sumBP : ℕ → (List F[X] → F[X]) → List F[X] → F[X]
  | 0, f, pre => f pre
  | k + 1, f, pre => sumBP k f (pre ++ [C 0]) + sumBP k f (pre ++ [C 1])

/-- The honest prover's polynomial. -/
noncomputable def hg (g : MvPolynomial ℕ F) (m : ℕ) (pre : List F) : F[X] :=
  if pre.length < m then sumBP (m - pre.length - 1) (gvalP g m) (pre.map C ++ [X])
  else C (Sg g m pre)

/-- The round check of the sum-check: `p(0) + p(1)`. -/
def Φg (m : ℕ) (pre : List F) (p : F[X]) : F :=
  if pre.length < m then p.eval 0 + p.eval 1 else p.eval 0

theorem getD_map_eval (t : F) (l : List F[X]) (j : ℕ) :
    (l.map (eval t)).getD j 0 = eval t (l.getD j 0) := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => simp
    | succ j => simpa using ih j

theorem gvalP_eval (g : MvPolynomial ℕ F) (m : ℕ) (t : F) (l : List F[X]) :
    (gvalP g m l).eval t = gval g m (l.map (eval t)) := by
  unfold gvalP gval
  show evalRingHom t (MvPolynomial.eval₂ C (ptP (l.take m)) g) = _
  rw [MvPolynomial.eval₂_comp_left]
  have h1 : (evalRingHom t).comp C = RingHom.id F := by
    ext a; simp
  have h2 : (evalRingHom t) ∘ ptP (l.take m) = pt ((l.map (eval t)).take m) := by
    funext j
    show eval t ((l.take m).getD j 0) = ((l.map (eval t)).take m).getD j 0
    rw [← List.map_take, getD_map_eval]
  rw [h1, h2]
  rfl

theorem sumBP_eval (G : List F[X] → F[X]) (Gv : List F → F) (t : F)
    (hG : ∀ l, (G l).eval t = Gv (l.map (eval t))) :
    ∀ (k : ℕ) (l : List F[X]), (sumBP k G l).eval t = sumB k Gv (l.map (eval t)) := by
  intro k
  induction k with
  | zero => intro l; exact hG l
  | succ k ih =>
    intro l
    rw [sumBP, sumB, eval_add, ih, ih, List.map_append, List.map_append]
    simp

theorem hg_eval (g : MvPolynomial ℕ F) (m : ℕ) (pre : List F) (t : F) :
    (hg g m pre).eval t = Sg g m (pre ++ [t]) := by
  unfold hg
  split
  · rename_i hlt
    rw [sumBP_eval _ _ t (gvalP_eval g m t)]
    unfold Sg
    have e1 : (pre.map C ++ [X]).map (eval t) = pre ++ [t] := by
      have hid : (eval t ∘ C : F → F) = id := by funext a; simp
      rw [List.map_append, List.map_map, hid, List.map_id]
      simp
    have e2 : m - (pre ++ [t]).length = m - pre.length - 1 := by
      rw [List.length_append, List.length_cons, List.length_nil]; omega
    rw [e1, e2]
  · rename_i hge
    rw [eval_C]
    unfold Sg
    have e1 : m - pre.length = 0 := by omega
    have e2 : m - (pre ++ [t]).length = 0 := by
      rw [List.length_append]; omega
    rw [e1, e2]
    show gval g m pre = gval g m (pre ++ [t])
    unfold gval
    rw [List.take_append_of_le_length (by omega)]

theorem hg_check (g : MvPolynomial ℕ F) (m : ℕ) (pre : List F) :
    Φg m pre (hg g m pre) = Sg g m pre := by
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/PolyCount.lean · wm__gh_jkivilin_759cffbf_1
  unfold Φg
  split
  · rename_i hlt
    rw [hg_eval, hg_eval]
    unfold Sg
    obtain ⟨k, hk⟩ : ∃ k, m - pre.length = k + 1 := ⟨m - pre.length - 1, by omega⟩
    have e0 : m - (pre ++ [(0 : F)]).length = k := by
      rw [List.length_append, List.length_cons, List.length_nil]; omega
    have e1 : m - (pre ++ [(1 : F)]).length = k := by
      rw [List.length_append, List.length_cons, List.length_nil]; omega
    rw [hk, e0, e1]
    rfl
  · rw [hg_eval]
    unfold Sg
    rename_i hge
    have e1 : m - pre.length = 0 := by omega
    have e2 : m - (pre ++ [(0 : F)]).length = 0 := by
      rw [List.length_append]; omega
    rw [e1, e2]
    show gval g m (pre ++ [0]) = gval g m pre
    unfold gval
    rw [List.take_append_of_le_length (by omega)]

/-- With constants in every variable but `i`, where the degree is at most one, the result has
degree at most the degree of `g` in the variable `i`. -/
theorem deg_eval₂ (g : MvPolynomial ℕ F) (v : ℕ → F[X]) (i : ℕ)
    (hc : ∀ j, j ≠ i → ∃ a : F, v j = C a) (hi : (v i).natDegree ≤ 1) :
    (MvPolynomial.eval₂ C v g).natDegree ≤ g.degreeOf i := by
  rw [MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  calc _ ≤ (∏ j ∈ s.support, v j ^ s j).natDegree := natDegree_C_mul_le _ _
    _ ≤ ∑ j ∈ s.support, (v j ^ s j).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ j ∈ s.support, (if j = i then s i else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = i
        · rw [ifp _ _ hj, hj]
          exact natDegree_pow_le.trans (by
            calc s i * (v i).natDegree ≤ s i * 1 := Nat.mul_le_mul_left _ hi
              _ = s i := Nat.mul_one _)
        · rw [ifn _ _ hj]
          obtain ⟨a, ha⟩ := hc j hj
          rw [ha, ← C_pow, natDegree_C]
    _ ≤ s i := by
        rw [Finset.sum_ite_eq']
        split <;> simp
    _ ≤ g.degreeOf i := MvPolynomial.monomial_le_degreeOf i hs

private theorem wm__gh_jkivilin_759cffbf_1 : True := trivial

theorem entry (A B : List F) (m j : ℕ) :
    (j ≠ A.length → ∃ a : F, ((A.map C ++ X :: B.map C).take m).getD j 0 = C a) ∧
      (((A.map C ++ X :: B.map C).take m).getD j 0).natDegree ≤ 1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take]
  by_cases hm : j < m
  swap
  · rw [ifn _ _ hm]
    exact ⟨fun _ => ⟨0, by simp⟩, by simp⟩
  rw [ifp _ _ hm]
  rcases Nat.lt_trichotomy j A.length with h | h | h
  · rw [List.getElem?_append_left (by rw [List.length_map]; exact h), List.getElem?_map,
      List.getElem?_eq_getElem h]
    exact ⟨fun _ => ⟨A[j], rfl⟩, by simp⟩
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, h,
      Nat.sub_self]
    exact ⟨fun hne => absurd rfl hne, by simp⟩
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map]
    obtain ⟨u, hu⟩ : ∃ u, j - A.length = u + 1 := ⟨j - A.length - 1, by omega⟩
    rw [hu, List.getElem?_cons_succ, List.getElem?_map]
    cases B[u]? with
    | none => exact ⟨fun _ => ⟨0, by simp⟩, by simp⟩
    | some b => exact ⟨fun _ => ⟨b, rfl⟩, by simp⟩

theorem sumBP_deg (g : MvPolynomial ℕ F) (m : ℕ) (A : List F) :
    ∀ (k : ℕ) (B : List F),
      (sumBP k (gvalP g m) (A.map C ++ X :: B.map C)).natDegree ≤ g.degreeOf A.length := by
  intro k
  induction k with
  | zero =>
    intro B
    exact deg_eval₂ g _ A.length (fun j hj => (entry A B m j).1 hj) (entry A B m A.length).2
  | succ k ih =>
    intro B
    have e (c : F) : (A.map C ++ X :: B.map C) ++ [C c] = A.map C ++ X :: (B ++ [c]).map C := by
      simp
    rw [sumBP, e, e]
    exact (natDegree_add_le _ _).trans (max_le (ih _) (ih _))

theorem hg_deg (g : MvPolynomial ℕ F) (m d : ℕ) (hdeg : ∀ i, i < m → g.degreeOf i ≤ d)
    (pre : List F) : (hg g m pre).natDegree ≤ d := by
  unfold hg
  split
  · rename_i hlt
    have := sumBP_deg g m pre (m - pre.length - 1) []
    exact this.trans (hdeg _ hlt)
  · rw [natDegree_C]
    exact Nat.zero_le _

/-- At the end the verifier's comparison value is `g` at the challenges. -/
theorem Sg_full (g : MvPolynomial ℕ F) (m : ℕ) (r : List F) (hr : r.length = m) :
    Sg g m r = MvPolynomial.eval (pt r) g := by
  unfold Sg
  rw [hr, Nat.sub_self]
  show gval g m r = _
  unfold gval
  rw [List.take_of_length_le hr.le]

open scoped Classical in
/-- Sum-check soundness. `g` has degree at most `d` in each of its first `m` variables;
`Sg g m []` is the sum of `g` over `{0,1}^m` (`sumB`). If the claim `c` is not that sum, then
against any prover `P` the verifier (round check `p(0) + p(1) = claim`, degree at most `d`,
final check against `g` at the challenges, `Sg_full`) accepts for at most `m d |F|^(m-1)` of
the `|F|^m` challenge vectors. -/
theorem sumcheck_sound [Fintype F] [DecidableEq F] (g : MvPolynomial ℕ F) (m d : ℕ) (hdeg : ∀ i, i < m → g.degreeOf i ≤ d)
    (P : List F → F[X]) (c : F) (hc : c ≠ Sg g m []) :
    (Finset.univ.filter (fun r : Fin m → F =>
        acc (Sg g m) (Φg m) (fun _ => d) P [] c (List.ofFn r))).card
      ≤ m * d * Fintype.card F ^ (m - 1) := by
  have h := sound (Sg g m) (Φg m) (fun _ => d) P (hg g m) (hg_deg g m d hdeg) (hg_check g m)
    (hg_eval g m) m [] c hc
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  exact h

end sumcheck

section arith

open MvPolynomial

variable {F : Type} [Field F]

/-- A truth value as a field element. -/
def b2f (b : Bool) : F := if b then 1 else 0

theorem b2f_true : (b2f true : F) = 1 := rfl
theorem b2f_false : (b2f false : F) = 0 := rfl

/-- A Boolean assignment as a point. -/
def bpt {ι : Type} (σ : ι → Bool) : ι → F := fun i => b2f (σ i)

/-! ## Formulas -/

def litEval (σ : ℕ → Bool) (l : ℕ × Bool) : Bool := σ l.1 == l.2
def clauseEval (σ : ℕ → Bool) (c : List (ℕ × Bool)) : Bool := c.any (litEval σ)
def cnfEval (σ : ℕ → Bool) (φ : List (List (ℕ × Bool))) : Bool := φ.all (clauseEval σ)

noncomputable def aLit (l : ℕ × Bool) : MvPolynomial ℕ F := if l.2 then X l.1 else 1 - X l.1

noncomputable def aClause (c : List (ℕ × Bool)) : MvPolynomial ℕ F :=
  1 - (c.map (fun l => 1 - aLit l)).prod

noncomputable def aCNF (φ : List (List (ℕ × Bool))) : MvPolynomial ℕ F :=
  (φ.map aClause).prod

theorem aLit_eval (σ : ℕ → Bool) (l : ℕ × Bool) :
    eval (bpt σ) (aLit l : MvPolynomial ℕ F) = b2f (litEval σ l) := by
  obtain ⟨i, p⟩ := l
  unfold aLit litEval bpt
  cases p <;> cases h : σ i <;> simp [b2f, h]

theorem aClause_eval (σ : ℕ → Bool) (c : List (ℕ × Bool)) :
    eval (bpt σ) (aClause c : MvPolynomial ℕ F) = b2f (clauseEval σ c) := by
  have h : eval (bpt σ) ((c.map (fun l => 1 - (aLit l : MvPolynomial ℕ F))).prod)
      = b2f (!clauseEval σ c) := by
    unfold clauseEval
    induction c with
    | nil => simp [b2f]
    | cons l c ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, map_sub, map_one, aLit_eval, List.any_cons]
      cases litEval σ l <;> cases c.any (litEval σ) <;> simp [b2f]
  unfold aClause
  rw [map_sub, map_one, h]
  cases clauseEval σ c <;> simp [b2f]

/-- The polynomial of a formula agrees with the formula on Boolean points. -/
theorem aCNF_eval (σ : ℕ → Bool) (φ : List (List (ℕ × Bool))) :
    eval (bpt σ) (aCNF φ : MvPolynomial ℕ F) = b2f (cnfEval σ φ) := by
  unfold aCNF cnfEval
  induction φ with
  | nil => simp [b2f]
  | cons c φ ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, aClause_eval, List.all_cons]
    cases clauseEval σ c <;> cases φ.all (clauseEval σ) <;> simp [b2f]

theorem aLit_degree (l : ℕ × Bool) : (aLit l : MvPolynomial ℕ F).totalDegree ≤ 1 := by
  unfold aLit
  split
  · exact (totalDegree_X _).le
  · refine (totalDegree_sub _ _).trans (max_le ?_ (totalDegree_X _).le)
    rw [totalDegree_one]; exact Nat.zero_le _

theorem aClause_degree (c : List (ℕ × Bool)) :
    (aClause c : MvPolynomial ℕ F).totalDegree ≤ c.length := by
  have h : ((c.map (fun l => 1 - (aLit l : MvPolynomial ℕ F))).prod).totalDegree ≤ c.length := by
    induction c with
    | nil => simp
    | cons l c ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (1 - (aLit l : MvPolynomial ℕ F)).totalDegree ≤ 1 := by
        refine (totalDegree_sub _ _).trans (max_le ?_ (aLit_degree l))
        rw [totalDegree_one]; exact Nat.zero_le _
      omega
  unfold aClause
  refine (totalDegree_sub _ _).trans (max_le ?_ h)
  rw [totalDegree_one]; exact Nat.zero_le _

/-- The total degree is at most the number of literals of the formula. -/
theorem aCNF_degree (φ : List (List (ℕ × Bool))) :
    (aCNF φ : MvPolynomial ℕ F).totalDegree ≤ (φ.map List.length).sum := by
  unfold aCNF
  induction φ with
  | nil => simp
  | cons c φ ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (aClause_degree c) ih)

/-! ## The multilinear extension -/

/-- The multilinear extension of a function on the cube. -/
noncomputable def mle {n : ℕ} (f : (Fin n → Bool) → F) : MvPolynomial (Fin n) F :=
  ∑ b : Fin n → Bool, C (f b) * ∏ i : Fin n, (if b i then X i else 1 - X i)

theorem mle_eval {n : ℕ} (f : (Fin n → Bool) → F) (b : Fin n → Bool) :
    eval (bpt b) (mle f) = f b := by
  unfold mle
  rw [map_sum, Finset.sum_eq_single b]
  · rw [map_mul, eval_C, map_prod]
    have : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        eval (bpt b) (if b i then (X i : MvPolynomial (Fin n) F) else 1 - X i) = 1 := by
      intro i _
      unfold bpt
      cases h : b i <;> simp [b2f, h]
    rw [Finset.prod_congr rfl this]
    simp
  · intro b' _ hne
    rw [map_mul, map_prod]
    obtain ⟨i, hi⟩ : ∃ i, b' i ≠ b i := by
      by_contra hc
      exact hne (funext (fun i => by_contra (fun h => hc ⟨i, h⟩)))
    have : eval (bpt b) (if b' i then (X i : MvPolynomial (Fin n) F) else 1 - X i) = 0 := by
      unfold bpt
      cases h : b i <;> cases h' : b' i <;> simp_all [b2f]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) this, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

theorem mle_deg {n : ℕ} (f : (Fin n → Bool) → F) (i : Fin n) : (mle f).degreeOf i ≤ 1 := by
  unfold mle
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le (fun b _ => ?_))
  refine (degreeOf_C_mul_le _ i _).trans ((degreeOf_prod_le i _ _).trans ?_)
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/PolyCount.lean · wm__gh_jkivilin_759cffbf_2
  have : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if b j then (X j : MvPolynomial (Fin n) F) else 1 - X j).degreeOf i
        ≤ if j = i then 1 else 0 := by
    intro j _
    have hX : (X j : MvPolynomial (Fin n) F).degreeOf i ≤ if j = i then 1 else 0 := by
      rw [degreeOf_X]
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]
    split
    · exact hX
    · refine (degreeOf_sub_le i _ _).trans (max_le ?_ hX)
      rw [degreeOf_one]; exact Nat.zero_le _
  refine (Finset.sum_le_sum this).trans ?_
  simp

/-- A polynomial of degree at most one in each variable is determined by its values on the
cube: it is the multilinear extension of those values. -/
theorem mle_unique {n : ℕ} (f : (Fin n → Bool) → F) (p : MvPolynomial (Fin n) F)
    (hdeg : ∀ i, p.degreeOf i ≤ 1) (hval : ∀ b : Fin n → Bool, eval (bpt b) p = f b) :
    p = mle f := by
  classical
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_zero_at_prod_finset (p - mle f) (fun _ => ({0, 1} : Finset F))
  · intro i
    have h2 : ({0, 1} : Finset F).card = 2 := Finset.card_pair zero_ne_one
    rw [h2]
    exact lt_of_le_of_lt ((degreeOf_sub_le i _ _).trans (max_le (hdeg i) (mle_deg f i)))
      (by norm_num)
  · intro x hx
    have hb : x = bpt (fun i => decide (x i = 1)) := by
      funext i
      unfold bpt b2f
      have := hx i
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h <;> simp [h]
    rw [hb, map_sub, hval, mle_eval, sub_self]

/-! ## Shamir's operators -/

/-- Substitute the constant `c` for the variable `i`. -/
noncomputable def sub1 (i : ℕ) (c : F) (g : MvPolynomial ℕ F) : MvPolynomial ℕ F :=
  eval₂ C (fun j => if j = i then C c else X j) g

private theorem wm__gh_jkivilin_759cffbf_2 : True := trivial

theorem sub1_eval (i : ℕ) (c : F) (g : MvPolynomial ℕ F) (x : ℕ → F) :
    eval x (sub1 i c g) = eval (Function.update x i c) g := by
  unfold sub1
  rw [eval₂_comp_left (eval x)]
  have h1 : (eval x).comp C = RingHom.id F := by
    ext a; simp
  have h2 : (eval x) ∘ (fun j => if j = i then (C c : MvPolynomial ℕ F) else X j)
      = Function.update x i c := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [h1, h2]
  rfl

theorem sub1_deg (i : ℕ) (c : F) (g : MvPolynomial ℕ F) : (sub1 i c g).degreeOf i = 0 := by
  unfold sub1
  rw [eval₂_eq]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le (fun s _ => ?_))
  refine (degreeOf_C_mul_le _ i _).trans ((degreeOf_prod_le i _ _).trans ?_)
  apply Nat.le_of_eq
  apply Finset.sum_eq_zero
  intro j _
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_pow_le i _ _).trans ?_
  by_cases h : j = i
  · simp [h, degreeOf_C]
  · have : (X j : MvPolynomial ℕ F).degreeOf i = 0 := by
      rw [degreeOf_X]; simp [Ne.symm h]
    simp [h, this]

/-- The operator for ∃ over the variable `i`. -/
noncomputable def opE (i : ℕ) (g : MvPolynomial ℕ F) : MvPolynomial ℕ F :=
  1 - (1 - sub1 i 0 g) * (1 - sub1 i 1 g)

/-- The operator for ∀ over the variable `i`. -/
noncomputable def opA (i : ℕ) (g : MvPolynomial ℕ F) : MvPolynomial ℕ F :=
  sub1 i 0 g * sub1 i 1 g

/-- Linearization in the variable `i`. -/
noncomputable def opL (i : ℕ) (g : MvPolynomial ℕ F) : MvPolynomial ℕ F :=
  X i * sub1 i 1 g + (1 - X i) * sub1 i 0 g

/-- ∃: if `g` has Boolean values `a`, `b` at `x_i = 0`, `x_i = 1`, the result has `a || b`. -/
theorem opE_eval (i : ℕ) (g : MvPolynomial ℕ F) (x : ℕ → F) (a b : Bool)
    (h0 : eval (Function.update x i 0) g = b2f a) (h1 : eval (Function.update x i 1) g = b2f b) :
    eval x (opE i g) = b2f (a || b) := by
  unfold opE
  rw [map_sub, map_mul, map_sub, map_sub, map_one, sub1_eval, sub1_eval, h0, h1]
  cases a <;> cases b <;> simp [b2f]

/-- ∀: if `g` has Boolean values `a`, `b` at `x_i = 0`, `x_i = 1`, the result has `a && b`. -/
theorem opA_eval (i : ℕ) (g : MvPolynomial ℕ F) (x : ℕ → F) (a b : Bool)
    (h0 : eval (Function.update x i 0) g = b2f a) (h1 : eval (Function.update x i 1) g = b2f b) :
    eval x (opA i g) = b2f (a && b) := by
  unfold opA
  rw [map_mul, sub1_eval, sub1_eval, h0, h1]
  cases a <;> cases b <;> simp [b2f]

/-- Linearization does not change the value where `x_i` is Boolean. -/
theorem opL_eval (i : ℕ) (g : MvPolynomial ℕ F) (x : ℕ → F) (hx : x i = 0 ∨ x i = 1) :
    eval x (opL i g) = eval x g := by
  unfold opL
  rw [map_add, map_mul, map_mul, map_sub, map_one, eval_X, sub1_eval, sub1_eval]
  rcases hx with h | h
  · rw [h, zero_mul, zero_add, sub_zero, one_mul, ← h, Function.update_eq_self]
  · rw [h, one_mul, sub_self, zero_mul, add_zero, ← h, Function.update_eq_self]

/-- After linearization the degree in the variable is at most one. -/
theorem opL_deg (i : ℕ) (g : MvPolynomial ℕ F) : (opL i g).degreeOf i ≤ 1 := by
  unfold opL
  have hX : (X i : MvPolynomial ℕ F).degreeOf i ≤ 1 := by rw [degreeOf_X]; simp
  have h1X : (1 - X i : MvPolynomial ℕ F).degreeOf i ≤ 1 := by
    refine (degreeOf_sub_le i _ _).trans (max_le ?_ hX)
    rw [degreeOf_one]; exact Nat.zero_le _
  refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le i _ _).trans ?_
    rw [sub1_deg]; exact hX
  · refine (degreeOf_mul_le i _ _).trans ?_
    rw [sub1_deg]; exact h1X

/-- The results of ∃ and ∀ do not depend on the bound variable. -/
theorem opE_indep (i : ℕ) (g : MvPolynomial ℕ F) (x : ℕ → F) (c : F) :
    eval (Function.update x i c) (opE i g) = eval x (opE i g) := by
  unfold opE
  simp only [map_sub, map_mul, map_one, sub1_eval, Function.update_idem]

theorem opA_indep (i : ℕ) (g : MvPolynomial ℕ F) (x : ℕ → F) (c : F) :
    eval (Function.update x i c) (opA i g) = eval x (opA i g) := by
  unfold opA
  simp only [map_mul, sub1_eval, Function.update_idem]

end arith

/-! # The product of the multilinear extensions of local checks, and its cube sum -/

section product

open MvPolynomial

variable {F : Type} [Field F]

/-- The number whose bits are the values of `σ` on the list `S`. -/
def codeA : List ℕ → (ℕ → Bool) → ℕ
  | [], _ => 0
  | v :: S, σ => (if σ v then 1 else 0) + 2 * codeA S σ

theorem codeA_lt : ∀ (S : List ℕ) (σ : ℕ → Bool), codeA S σ < 2 ^ S.length
  | [], _ => by simp [codeA]
  | v :: S, σ => by
    have := codeA_lt S σ
    rw [codeA, List.length_cons, pow_succ]
    split <;> omega

theorem testBit_codeA : ∀ (S : List ℕ) (σ : ℕ → Bool) (i : ℕ), i < S.length →
    (codeA S σ).testBit i = σ (S.getD i 0)
  | [], _, i, h => by simp at h
  | v :: S, σ, 0, _ => by
    rw [codeA, Nat.testBit_zero]
    show decide (((if σ v = true then 1 else 0) + 2 * codeA S σ) % 2 = 1) = σ v
    by_cases hσ : σ v = true
    · rw [ifp _ _ hσ, hσ]
      exact decide_eq_true (by omega)
    · have hf : σ v = false := by simpa using hσ
      rw [ifn _ _ hσ, hf]
      exact decide_eq_false (by omega)
  | v :: S, σ, i + 1, h => by
    rw [codeA, Nat.testBit_succ]
    have e : ((if σ v = true then 1 else 0) + 2 * codeA S σ) / 2 = codeA S σ := by
      split <;> omega
    rw [e, testBit_codeA S σ i (by simpa using h)]
    rfl

/-- The assignment given by the bits of `a` on the variables of `S` (false elsewhere). -/
def asg (S : List ℕ) (a : ℕ) : ℕ → Bool :=
  fun v => if S.idxOf v < S.length then a.testBit (S.idxOf v) else false

theorem asg_codeA (S : List ℕ) (σ : ℕ → Bool) (v : ℕ) (hv : v ∈ S) :
    asg S (codeA S σ) v = σ v := by
  have h := List.idxOf_lt_length_of_mem hv
  unfold asg
  rw [ifp _ _ h, testBit_codeA S σ _ h, List.getD_eq_getElem _ _ h, List.getElem_idxOf]

/-- The multilinear extension of a Boolean function of the variables in `S`, as a sum over the
`2^|S|` assignments. -/
noncomputable def mleL (S : List ℕ) (f : (ℕ → Bool) → Bool) : MvPolynomial ℕ F :=
  ∑ a ∈ Finset.range (2 ^ S.length), C (b2f (f (asg S a))) *
    ∏ i ∈ Finset.range S.length, (if a.testBit i then X (S.getD i 0) else 1 - X (S.getD i 0))

theorem mleL_eval (S : List ℕ) (f : (ℕ → Bool) → Bool)
    (hdep : ∀ σ σ' : ℕ → Bool, (∀ v ∈ S, σ v = σ' v) → f σ = f σ') (σ : ℕ → Bool) :
    eval (bpt σ) (mleL S f : MvPolynomial ℕ F) = b2f (f σ) := by
  unfold mleL
  rw [map_sum, Finset.sum_eq_single (codeA S σ)]
  · rw [map_mul, eval_C, map_prod]
    have h1 : ∀ i ∈ Finset.range S.length, eval (bpt σ)
        (if (codeA S σ).testBit i then (X (S.getD i 0) : MvPolynomial ℕ F)
          else 1 - X (S.getD i 0)) = 1 := by
      intro i hi
      rw [testBit_codeA S σ i (Finset.mem_range.mp hi)]
      generalize S.getD i 0 = w
      unfold bpt
      cases h : σ w <;> simp [b2f, h]
    rw [Finset.prod_congr rfl h1, Finset.prod_const_one, mul_one,
      hdep (asg S (codeA S σ)) σ (fun v hv => asg_codeA S σ v hv)]
  · intro a ha hne
    rw [map_mul, map_prod]
    have hex : ∃ i, i < S.length ∧ a.testBit i ≠ σ (S.getD i 0) := by
      by_contra hc
      apply hne
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < S.length
      · rw [testBit_codeA S σ i hi]
        by_contra hd
        exact hc ⟨i, hi, hd⟩
      · have hp : 2 ^ S.length ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Finset.mem_range.mp ha) hp),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (codeA_lt S σ) hp)]
    obtain ⟨i, hi, hd⟩ := hex
    have h0 : eval (bpt σ) (if a.testBit i then (X (S.getD i 0) : MvPolynomial ℕ F)
        else 1 - X (S.getD i 0)) = 0 := by
      generalize S.getD i 0 = w at hd ⊢
      unfold bpt
      cases h : σ w <;> cases h' : a.testBit i <;> simp_all [b2f]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hi) h0, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (codeA_lt S σ)) h

theorem mleL_deg (S : List ℕ) (f : (ℕ → Bool) → Bool) (v : ℕ) :
    (mleL S f : MvPolynomial ℕ F).degreeOf v ≤ S.length := by
  unfold mleL
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le (fun a _ => ?_))
  refine (degreeOf_C_mul_le _ v _).trans ((degreeOf_prod_le v _ _).trans ?_)
  have h1 : ∀ i ∈ Finset.range S.length,
      (if a.testBit i then (X (S.getD i 0) : MvPolynomial ℕ F) else 1 - X (S.getD i 0)).degreeOf v
        ≤ 1 := by
    intro i _
    have hX : (X (S.getD i 0) : MvPolynomial ℕ F).degreeOf v ≤ 1 := by
      rw [degreeOf_X]; split <;> omega
    split
    · exact hX
    · refine (degreeOf_sub_le v _ _).trans (max_le ?_ hX)
      rw [degreeOf_one]; exact Nat.zero_le _
  refine (Finset.sum_le_sum h1).trans ?_
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/PolyCount.lean · wm__gh_jkivilin_759cffbf_3
  simp

/-- The product over a list of checks. -/
noncomputable def gprod {ι : Type} (L : List ι) (S : ι → List ℕ) (f : ι → (ℕ → Bool) → Bool) :
    MvPolynomial ℕ F :=
  (L.map (fun c => mleL (S c) (f c))).prod

private theorem wm__gh_jkivilin_759cffbf_3 : True := trivial

theorem gprod_eval {ι : Type} (L : List ι) (S : ι → List ℕ) (f : ι → (ℕ → Bool) → Bool)
    (hdep : ∀ c ∈ L, ∀ σ σ' : ℕ → Bool, (∀ v ∈ S c, σ v = σ' v) → f c σ = f c σ')
    (σ : ℕ → Bool) :
    eval (bpt σ) (gprod L S f : MvPolynomial ℕ F) = b2f (L.all (fun c => f c σ)) := by
  unfold gprod
  induction L with
  | nil => simp [b2f]
  | cons c L ih =>
    rw [List.map_cons, List.prod_cons, map_mul,
      ih (fun c' hc' => hdep c' (List.mem_cons_of_mem _ hc')),
      mleL_eval (S c) (f c) (hdep c List.mem_cons_self), List.all_cons]
    cases f c σ <;> cases L.all (fun c => f c σ) <;> simp [b2f]

theorem gprod_deg {ι : Type} (L : List ι) (S : ι → List ℕ) (f : ι → (ℕ → Bool) → Bool) (v : ℕ) :
    (gprod L S f : MvPolynomial ℕ F).degreeOf v ≤ (L.map (fun c => (S c).length)).sum := by
  unfold gprod
  induction L with
  | nil => simp [degreeOf_one]
  | cons c L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact (degreeOf_mul_le v _ _).trans (Nat.add_le_add (mleL_deg (S c) (f c) v) ih)

/-- The number of Boolean extensions of `pre` by `k` bits that satisfy `G`. -/
def cnt : ℕ → (List Bool → Bool) → List Bool → ℕ
  | 0, G, pre => if G pre then 1 else 0
  | k + 1, G, pre => cnt k G (pre ++ [false]) + cnt k G (pre ++ [true])

theorem cnt_le (G : List Bool → Bool) : ∀ (k : ℕ) (pre : List Bool), cnt k G pre ≤ 2 ^ k
  | 0, pre => by rw [cnt]; split <;> simp
  | k + 1, pre => by
    have h1 := cnt_le G k (pre ++ [false])
    have h2 := cnt_le G k (pre ++ [true])
    rw [cnt, pow_succ]
    omega

theorem cnt_pos (G : List Bool → Bool) : ∀ (k : ℕ) (pre : List Bool),
    cnt k G pre ≠ 0 ↔ ∃ l : List Bool, l.length = k ∧ G (pre ++ l) = true
  | 0, pre => by
    rw [cnt]
    constructor
    · intro h
      refine ⟨[], rfl, ?_⟩
      rw [List.append_nil]
      by_contra hc
      rw [ifn _ _ hc] at h
      exact h rfl
    · rintro ⟨l, hl, hG⟩
      rw [List.length_eq_zero_iff.mp hl, List.append_nil] at hG
      rw [ifp _ _ hG]
      exact Nat.one_ne_zero
  | k + 1, pre => by
    have h1 := cnt_pos G k (pre ++ [false])
    have h2 := cnt_pos G k (pre ++ [true])
    rw [cnt]
    constructor
    · intro h
      have : cnt k G (pre ++ [false]) ≠ 0 ∨ cnt k G (pre ++ [true]) ≠ 0 := by omega
      rcases this with h | h
      · obtain ⟨l, hl, hG⟩ := h1.mp h
        exact ⟨false :: l, by rw [List.length_cons, hl], by
          rw [List.append_assoc] at hG; exact hG⟩
      · obtain ⟨l, hl, hG⟩ := h2.mp h
        exact ⟨true :: l, by rw [List.length_cons, hl], by
          rw [List.append_assoc] at hG; exact hG⟩
    · rintro ⟨l, hl, hG⟩
      cases l with
      | nil => simp at hl
      | cons b l =>
        have hl' : l.length = k := by simpa using hl
        have hG' : G ((pre ++ [b]) ++ l) = true := by rw [List.append_assoc]; exact hG
        cases b with
        | false =>
          have := h1.mpr ⟨l, hl', hG'⟩
          omega
        | true =>
          have := h2.mpr ⟨l, hl', hG'⟩
          omega

/-- The assignment read off a list of bits. -/
def sigOf (l : List Bool) : ℕ → Bool := fun v => l.getD v false

theorem pt_bool (l : List Bool) : pt (l.map (b2f : Bool → F)) = bpt (sigOf l) := by
  funext v
  unfold pt bpt sigOf
  induction l generalizing v with
  | nil => simp [b2f]
  | cons a l ih =>
    cases v with
    | zero => simp
    | succ v => simpa using ih v

/-- The sum of a polynomial over the Boolean cube is the count of the points where it is 1,
when its values on the cube are 0 or 1 as `G` says. -/
theorem sum_cnt (g : MvPolynomial ℕ F) (m : ℕ) (G : List Bool → Bool)
    (h : ∀ l : List Bool, l.length = m → eval (bpt (sigOf l)) g = b2f (G l)) :
    ∀ (k : ℕ) (pre : List Bool), pre.length + k = m →
      sumB k (gval g m) (pre.map b2f) = ((cnt k G pre : ℕ) : F) := by
  intro k
  induction k with
  | zero =>
    intro pre hp
    show gval g m (pre.map b2f) = _
    unfold gval
    rw [List.take_of_length_le (by rw [List.length_map]; omega), pt_bool, h pre (by omega), cnt]
    cases G pre <;> simp [b2f]
  | succ k ih =>
    intro pre hp
    have e0 : pre.map (b2f : Bool → F) ++ [0] = (pre ++ [false]).map b2f := by simp [b2f]
    have e1 : pre.map (b2f : Bool → F) ++ [1] = (pre ++ [true]).map b2f := by simp [b2f]
    rw [sumB, e0, e1, ih _ (by rw [List.length_append]; simp; omega),
      ih _ (by rw [List.length_append]; simp; omega), cnt, Nat.cast_add]

end product

end SP83

#print axioms SP83.gprod_eval
#print axioms SP83.sum_cnt
#print axioms SP83.cnt_pos

-- End of exp-in-ma/PolyCount.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_759cffbf
