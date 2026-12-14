import Mathlib
import PEqualNP.Defs.Classes
import PEqualNP.Defs.MetaComplexity

/-
  nexp-front/HardPrefix.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_9f62d3e8.
-/

/-!
# Hard prefixes from the census specification

If a pair relation `R` meets the census specification of hub card ec9782f7518a for a language `L`, and `L` is
outside `PPoly`, then for every `k` there are arbitrarily large `n` with a census `x` of `n + 1` bits such that
some transcript passes and the first `2 ^ n` bits of every passing transcript are a truth table with no circuit
of at most `n ^ k` gates.

Part A proves, from the definitions alone, that every language has some fan-in-two circuit at every length
(no size bound is needed); Part B is the transfer.
-/

namespace SP272

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-! ## Part A: every language has a circuit at every length -/

/-- Wire values of a gate list on an input (the fold of `Circuit.wires`). -/
def W (G : List Gate) (x : List Bool) : List Bool :=
  G.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

/-- AND, OR, NOT gates of fan-in at most two. -/
def Good (G : List Gate) : Prop :=
  ∀ g ∈ G, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem W_snoc (G : List Gate) (g : Gate) (x : List Bool) :
    W (G ++ [g]) x = W G x ++ [g.op.eval (g.inputs.map fun i => (W G x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (G : List Gate) (x : List Bool) : (W G x).length = x.length + G.length := by
  induction G using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton G g ih => rw [W_snoc]; simp [ih]; omega

theorem W_prefix (G : List Gate) (x : List Bool) (i : ℕ) (v : Bool) (h : (W G x)[i]? = some v) :
    ∀ E : List Gate, (W (G ++ E) x)[i]? = some v := by
  intro E
  induction E using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton E g ih =>
    rw [← List.append_assoc, W_snoc]
    have hi : i < (W (G ++ E) x).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at ih
      exact absurd ih (by simp)
    rw [List.getElem?_append_left hi]
    exact ih

/-- Wire `i` of `G` carries `F` on inputs of length `n`. -/
def Has (n : ℕ) (G : List Gate) (i : ℕ) (F : List Bool → Bool) : Prop :=
  ∀ x : List Bool, x.length = n → (W G x)[i]? = some (F x)

/-- Any good gate list can be extended to one carrying `F`. -/
def Reach (n : ℕ) (F : List Bool → Bool) : Prop :=
  ∀ G : List Gate, Good G → ∃ (E : List Gate) (i : ℕ), Good E ∧ Has n (G ++ E) i F

theorem Has.getD {n : ℕ} {G : List Gate} {i : ℕ} {F : List Bool → Bool} (h : Has n G i F)
    (x : List Bool) (hx : x.length = n) : (W G x).getD i false = F x := by
  rw [List.getD_eq_getElem?_getD, h x hx]
  rfl

theorem good_append {G E : List Gate} (hG : Good G) (hE : Good E) : Good (G ++ E) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hG g h
  · exact hE g h

theorem reach_congr {n : ℕ} {F F' : List Bool → Bool} (h : ∀ x, x.length = n → F x = F' x)
    (hF : Reach n F) : Reach n F' := by
  intro G hG
  obtain ⟨E, i, hE, hH⟩ := hF G hG
  exact ⟨E, i, hE, fun x hx => by rw [← h x hx]; exact hH x hx⟩

/-- One more gate reading two carried wires. -/
theorem reach_gate {n : ℕ} {F1 F2 : List Bool → Bool} (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : Reach n F1) (h2 : Reach n F2) : Reach n (fun x => op.eval [F1 x, F2 x]) := by
  intro G hG
  obtain ⟨E1, i1, hE1, hH1⟩ := h1 G hG
  obtain ⟨E2, i2, hE2, hH2⟩ := h2 (G ++ E1) (good_append hG hE1)
  have hH1' : Has n (G ++ E1 ++ E2) i1 F1 := fun x hx => W_prefix _ x i1 _ (hH1 x hx) E2
  refine ⟨E1 ++ E2 ++ [⟨op, [i1, i2]⟩], n + (G ++ E1 ++ E2).length, ?_, ?_⟩
  · refine good_append (good_append hE1 hE2) ?_
    intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    exact ⟨hop, by simp⟩
  · intro x hx
    have e : G ++ (E1 ++ E2 ++ [⟨op, [i1, i2]⟩]) = (G ++ E1 ++ E2) ++ [⟨op, [i1, i2]⟩] := by
      simp [List.append_assoc]
    rw [e, W_snoc]
    have hl : (W (G ++ E1 ++ E2) x).length = n + (G ++ E1 ++ E2).length := by
      rw [W_length, hx]
    rw [← hl, List.getElem?_concat_length]
    simp only [List.map_cons, List.map_nil, hH1'.getD x hx, hH2.getD x hx]

theorem reach_and {n : ℕ} {F1 F2 : List Bool → Bool} (h1 : Reach n F1) (h2 : Reach n F2) :
    Reach n (fun x => F1 x && F2 x) :=
  reach_congr (fun x _ => by simp [GateOp.eval]) (reach_gate GateOp.and (by simp) h1 h2)

theorem reach_or {n : ℕ} {F1 F2 : List Bool → Bool} (h1 : Reach n F1) (h2 : Reach n F2) :
    Reach n (fun x => F1 x || F2 x) :=
  reach_congr (fun x _ => by simp [GateOp.eval]) (reach_gate GateOp.or (by simp) h1 h2)

theorem reach_not {n : ℕ} {F : List Bool → Bool} (h : Reach n F) : Reach n (fun x => !F x) :=
  reach_congr (fun x _ => by simp [GateOp.eval]) (reach_gate GateOp.not (by simp) h h)

theorem reach_input {n : ℕ} (i : ℕ) (hi : i < n) : Reach n (fun x => x.getD i false) := by
  intro G _
  refine ⟨[], i, fun g hg => by simp at hg, fun x hx => ?_⟩
  have h0 : (W [] x)[i]? = some (x.getD i false) := by
    have : i < x.length := by omega
    simp [W, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  simpa using W_prefix [] x i _ h0 G

theorem reach_const {n : ℕ} (hn : 0 < n) (b : Bool) : Reach n (fun _ => b) := by
  have h0 := reach_input (n := n) 0 hn
  cases b
  · exact reach_congr (fun x _ => by simp) (reach_and h0 (reach_not h0))
  · exact reach_congr (fun x _ => by simp) (reach_or h0 (reach_not h0))

/-- Shannon expansion on the first `m` coordinates. -/
theorem reach_dep {n : ℕ} (hn : 0 < n) : ∀ m : ℕ, m ≤ n → ∀ F : List Bool → Bool,
    (∀ x y : List Bool, x.length = n → y.length = n → x.take m = y.take m → F x = F y) →
    Reach n F
  | 0, _, F, hF =>
    reach_congr (fun x hx => (hF x (List.replicate n false) hx (by simp) (by simp)).symm)
      (reach_const hn (F (List.replicate n false)))
  | m + 1, hm, F, hF => by
    have hdep : ∀ b : Bool, ∀ x y : List Bool, x.length = n → y.length = n →
        x.take m = y.take m → F (x.set m b) = F (y.set m b) := by
      intro b x y hx hy hxy
      refine hF _ _ (by simp [hx]) (by simp [hy]) ?_
      have hxm : m < x.length := by omega
      have hym : m < y.length := by omega
      rw [List.take_succ, List.take_succ, List.take_set_of_le (le_refl m),
        List.take_set_of_le (le_refl m), hxy]
      simp [hxm, hym]
    have r0 := reach_dep hn m (by omega) (fun x => F (x.set m false)) (hdep false)
    have r1 := reach_dep hn m (by omega) (fun x => F (x.set m true)) (hdep true)
    have ri := reach_input (n := n) m (by omega)
    refine reach_congr ?_ (reach_or (reach_and ri r1) (reach_and (reach_not ri) r0))
    intro x hx
    have hxm : m < x.length := by omega
    have hset : x.set m (x.getD m false) = x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxm]
      simp
    cases hb : x.getD m false
    · rw [hb] at hset; simp [hset]
    · rw [hb] at hset; simp [hset]

/-- Every language is decided at every length by some fan-in-two circuit. -/
theorem exists_circuit (L : Language Bool) (n : ℕ) :
    ∃ C : Circuit, FanInTwo C ∧ C.Decides L n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases h : ([] : List Bool) ∈ L
    · refine ⟨⟨[⟨GateOp.and, []⟩], 0⟩, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_singleton] at hg
        subst hg
        exact ⟨by simp, by simp⟩
      · intro x hx
        have : x = [] := List.length_eq_zero_iff.mp hx
        subst this
        simp [Circuit.eval, Circuit.wires, GateOp.eval, h]
    · refine ⟨⟨[], 0⟩, fun g hg => by simp at hg, ?_⟩
      intro x hx
      have : x = [] := List.length_eq_zero_iff.mp hx
      subst this
      simp [Circuit.eval, Circuit.wires, h]
  · obtain ⟨E, i, hE, hH⟩ := reach_dep hn n le_rfl (fun x => decide (x ∈ L))
      (fun x y hx hy h => by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h
        rw [h]) [] (fun g hg => by simp at hg)
    refine ⟨⟨E, i⟩, hE, fun x hx => ?_⟩
    have := Has.getD hH x hx
    simp only [List.nil_append] at this
    show (W E x).getD i false = true ↔ _
    rw [this]
    simp

/-! ## Part B: the transfer -/

/-- **Hard prefixes from the census specification.** -/
theorem hard_prefix (L : Language Bool) (hL : L ∉ PPoly)
    (R : Set (List Bool × List Bool)) (a : ℕ)
    (spec : ∀ n : ℕ, 2 ≤ n → ∀ S : Finset (Fin n → Bool),
          (∀ y, y ∈ S ↔ List.ofFn y ∈ L) →
          ∃ x : List Bool, x.length = n+1 ∧
          (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ a) + a ∧ (x,w) ∈ R) ∧
          ∀ w : List Bool, (x,w) ∈ R → 2 ^ n ≤ w.length ∧
            ∃ U : Finset (Fin n → Bool), U ⊆ S ∧ S.card ≤ U.card ∧
              ∀ y, PEqualNP.MetaComplexity.tableFun n (w.take (2 ^ n)) y = true ↔ y ∈ U) :
    ∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ x : List Bool, x.length = n + 1 ∧
      (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ a) + a ∧ (x, w) ∈ R) ∧
      ∀ w : List Bool, (x, w) ∈ R → 2 ^ n ≤ w.length ∧
        ¬ PEqualNP.MetaComplexity.HasCircuitSize n
          (PEqualNP.MetaComplexity.tableFun n (w.take (2 ^ n))) (n ^ k) := by
  classical
  intro k N
  by_contra hcon
  apply hL
  -- circuits for the short lengths
  choose D hD using fun n => exists_circuit L n
  refine ⟨Polynomial.X ^ k + Polynomial.C (∑ m ∈ Finset.range (max N 2), (D m).size), fun n => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hn : n < max N 2
  · exact ⟨D n, (hD n).1, (Finset.single_le_sum (f := fun m => (D m).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)).trans (Nat.le_add_left _ _), (hD n).2⟩
  · have hN : N ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    by_contra hno
    apply hcon
    obtain ⟨x, hx, hw, hall⟩ := spec n h2 (Finset.univ.filter fun y => List.ofFn y ∈ L)
      (fun y => by simp)
    refine ⟨n, hN, x, hx, hw, fun w hRw => ⟨(hall w hRw).1, fun hc => hno ?_⟩⟩
    obtain ⟨-, U, hUS, hcard, hU⟩ := hall w hRw
    have hUeq : U = Finset.univ.filter fun y : Fin n → Bool => List.ofFn y ∈ L :=
      Finset.eq_of_subset_of_card_le hUS hcard
    obtain ⟨C, hfan, hsize, hev⟩ := hc
    refine ⟨C, hfan, hsize.trans (Nat.le_add_right _ _), fun z hz => ?_⟩
    subst hz
    have hz' : List.ofFn (fun i : Fin z.length => z[i]) = z := List.ofFn_getElem
    have h1 := hev (fun i => z[i])
    rw [hz'] at h1
    rw [h1, hU, hUeq]
    simp [hz']

end SP272

#print axioms SP272.exists_circuit
#print axioms SP272.hard_prefix

-- End of nexp-front/HardPrefix.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_9f62d3e8
