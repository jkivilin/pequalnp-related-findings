import Mathlib

/-
  exp-in-ma/SumCheck.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_cd07997e.
-/

/-!
# Soundness of sum-check style protocols, as a counting statement

Mathlib only. The protocol is abstract in the round check, so that the plain sum-check and
Shamir's protocol (rounds for ∃, ∀ and linearization) are instances:

* `S pre` is the true value after the challenges `pre`;
* `h pre` is the honest prover's polynomial: `(h pre).eval t = S (pre ++ [t])`, of degree at
  most `d pre.length`;
* `Φ pre p` is the value a round polynomial `p` stands for (`p(0) + p(1)` in the sum-check),
  and `Φ pre (h pre) = S pre`.

The verifier (`acc`) checks, in each round, the degree and `Φ pre p = c`, and moves to the
claim `p.eval t` with a fresh field element `t`; at the end it compares the claim with `S`.
`sound`: against any prover, a false claim survives for at most `(∑ d) |F|^(k-1)` of the
`|F|^k` challenge vectors.
-/

namespace SP83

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
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/SumCheck.lean · wm__gh_jkivilin_cd07997e_1
    rw [e1, e2]
    show gval g m pre = gval g m (pre ++ [t])
    unfold gval
    rw [List.take_append_of_le_length (by omega)]

private theorem wm__gh_jkivilin_cd07997e_1 : True := trivial

theorem hg_check (g : MvPolynomial ℕ F) (m : ℕ) (pre : List F) :
    Φg m pre (hg g m pre) = Sg g m pre := by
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

end SP83

#print axioms SP83.sound
#print axioms SP83.sumcheck_sound

-- End of exp-in-ma/SumCheck.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_cd07997e
