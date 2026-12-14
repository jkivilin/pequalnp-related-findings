import Mathlib
import PEqualNP.Defs.CircuitLowerBounds

/-
  depth-reduction/lean/PV.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_e76dd68e.
-/

/-!
# Paterson and Valiant: small depth for every fan-in 2 circuit

A circuit of AND, OR and NOT gates of fan-in at most 2 with `s` gates has an equivalent one of
depth at most `4 r s / k + 2^(k-r) + 2` whenever `s + 1 ≤ 2^k` and `r ≤ k` (`pv`). With
`k = ⌈log₂ (s+1)⌉` and `r = ⌊log₂ k⌋` this is `O(s log log s / log s)`.
-/

namespace SP59

open Finset
open PEqualNP.CircuitLowerBounds

theorem ifp {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifn {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

/-! ## Averaging: the `r` smallest of `k` classes -/

theorem small_classes_aux {ι : Type*} [DecidableEq ι] (K : Finset ι) (c : ι → ℕ) :
    ∀ d, d ≤ K.card → ∃ J ⊆ K, J.card = K.card - d ∧
      K.card * ∑ j ∈ J, c j ≤ (K.card - d) * ∑ j ∈ K, c j := by
  intro d
  induction d with
  | zero => intro _; exact ⟨K, Subset.refl _, by simp, by simp⟩
  | succ d ih =>
    intro hd
    obtain ⟨J, hJK, hcard, hsum⟩ := ih (by omega)
    have hne : J.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image J c hne
    obtain ⟨r, hr⟩ : ∃ r, K.card - d = r + 1 := ⟨K.card - d - 1, by omega⟩
    have hr' : K.card - (d + 1) = r := by omega
    have hce : (J.erase j0).card = r := by rw [Finset.card_erase_of_mem hj0]; omega
    refine ⟨J.erase j0, (Finset.erase_subset _ _).trans hJK, by rw [hce, hr'], ?_⟩
    have hS : ∑ j ∈ J.erase j0, c j + c j0 = ∑ j ∈ J, c j := Finset.sum_erase_add _ _ hj0
    have hM : ∑ j ∈ J.erase j0, c j ≤ r * c j0 := by
      have := Finset.sum_le_card_nsmul (J.erase j0) c (c j0)
        (fun x hx => hmax x (Finset.mem_of_mem_erase hx))
      rw [hce, smul_eq_mul] at this
      exact this
    rw [hr'] 
    rw [hr, ← hS] at hsum
    generalize ∑ j ∈ J.erase j0, c j = S at hM hsum ⊢
    generalize ∑ j ∈ K, c j = T at hsum ⊢
    generalize K.card = k at hsum ⊢
    have h1 : k * S ≤ k * (r * c j0) := Nat.mul_le_mul_left _ hM
    have h2 : r * (k * (S + c j0)) ≤ r * ((r + 1) * T) := Nat.mul_le_mul_left _ hsum
    have h3 : (r + 1) * (k * S) ≤ (r + 1) * (r * T) := by nlinarith [h1, h2]
    exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos r)

/-- Among classes indexed by `K` there are `r` classes carrying at most an `r / |K|` share. -/
theorem small_classes {ι : Type*} [DecidableEq ι] (K : Finset ι) (c : ι → ℕ) (r : ℕ)
    (hr : r ≤ K.card) :
    ∃ J ⊆ K, J.card = r ∧ K.card * ∑ j ∈ J, c j ≤ r * ∑ j ∈ K, c j := by
  obtain ⟨J, h1, h2, h3⟩ := small_classes_aux K c (K.card - r) (by omega)
  have e : K.card - (K.card - r) = r := by omega
  rw [e] at h2 h3
  exact ⟨J, h1, h2, h3⟩

/-! ## Bits: deleting the positions in `J` -/

/-- The number whose bits are the bits of `x` below position `i`, with the positions in `J`
deleted and the rest closed up. -/
def comp (J : Finset ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if i ∈ J then comp J x i
      else comp J x i + 2 ^ ((range i \ J).card) * (x.testBit i).toNat

theorem keep_mem (J : Finset ℕ) (i : ℕ) (h : i ∈ J) :
    (range (i + 1) \ J).card = (range i \ J).card := by
  rw [Finset.range_add_one, Finset.insert_sdiff_of_mem _ h]

theorem keep_not_mem (J : Finset ℕ) (i : ℕ) (h : i ∉ J) :
    (range (i + 1) \ J).card = (range i \ J).card + 1 := by
  rw [Finset.range_add_one, Finset.insert_sdiff_of_notMem _ h, Finset.card_insert_of_notMem]
  simp

theorem comp_lt (J : Finset ℕ) (x : ℕ) : ∀ i, comp J x i < 2 ^ ((range i \ J).card)
  | 0 => by simp [comp]
  | i + 1 => by
    have ih := comp_lt J x i
    by_cases h : i ∈ J
    · rw [comp, ifp h, keep_mem J i h]; exact ih
    · rw [comp, ifn h, keep_not_mem J i h, pow_succ]
      have h1 : (x.testBit i).toNat ≤ 1 := Bool.toNat_le _
      have h2 : 2 ^ ((range i \ J).card) * (x.testBit i).toNat ≤ 2 ^ ((range i \ J).card) * 1 :=
        Nat.mul_le_mul_left _ h1
      omega

theorem comp_lex (J : Finset ℕ) (x y j : ℕ) (hj : j ∉ J) (hx : x.testBit j = false)
    (hy : y.testBit j = true) :
    ∀ K, j < K → (∀ i, j < i → i < K → x.testBit i = y.testBit i) → comp J x K < comp J y K := by
  intro K
  induction K with
  | zero => intro h; omega
  | succ K ih =>
    intro hjK hag
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjK with h | h
    · have ih' := ih h (fun i h1 h2 => hag i h1 (by omega))
      by_cases hK : K ∈ J
      · rw [comp, comp, ifp hK, ifp hK]; exact ih'
      · rw [comp, comp, ifn hK, ifn hK, hag K h (by omega)]; omega
    · subst h
      have hlt := comp_lt J x j
      rw [comp, comp, ifn hj, ifn hj, hx, hy]
      simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero]
      omega

/-- The highest position where the bits of `x` and `y` differ, below `k`. -/
def lab (k x y : ℕ) : ℕ := Nat.findGreatest (fun i => x.testBit i ≠ y.testBit i) k

theorem lab_spec (k x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) (hxy : x < y) :
    lab k x y < k ∧ x.testBit (lab k x y) = false ∧ y.testBit (lab k x y) = true ∧
      ∀ i, lab k x y < i → x.testBit i = y.testBit i := by
  have hbig : ∀ i, k ≤ i → x.testBit i = y.testBit i := by
    intro i hi
    have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  have hex : ∃ i, x.testBit i ≠ y.testBit i := by
    by_contra h
    push Not at h
    have := Nat.eq_of_testBit_eq h
    omega
  obtain ⟨i0, hi0⟩ := hex
  have hi0k : i0 ≤ k := by
    by_contra h
    exact hi0 (hbig i0 (by omega))
  have hP : x.testBit (lab k x y) ≠ y.testBit (lab k x y) :=
    Nat.findGreatest_spec (P := fun i => x.testBit i ≠ y.testBit i) hi0k hi0
  have hle : lab k x y ≤ k := Nat.findGreatest_le k
  have hlt : lab k x y < k := by
    rcases Nat.lt_or_ge (lab k x y) k with h | h
    · exact h
    · exact absurd (hbig _ h) hP
  have hag : ∀ i, lab k x y < i → x.testBit i = y.testBit i := by
    intro i hi
    rcases Nat.lt_or_ge k i with h | h
    · exact hbig i (by omega)
    · have := Nat.findGreatest_is_greatest (P := fun i => x.testBit i ≠ y.testBit i) hi h
      simpa using this
  refine ⟨hlt, ?_, ?_, hag⟩
  · cases hxj : x.testBit (lab k x y) with
    | false => rfl
    | true =>
      cases hyj : y.testBit (lab k x y) with
      | false =>
        have := Nat.lt_of_testBit (lab k x y) hyj hxj (fun i hi => (hag i hi).symm)
        omega
      | true => rw [hxj, hyj] at hP; exact absurd rfl hP
  · cases hyj : y.testBit (lab k x y) with
    | true => rfl
    | false =>
      cases hxj : x.testBit (lab k x y) with
      | true =>
        have := Nat.lt_of_testBit (lab k x y) hyj hxj (fun i hi => (hag i hi).symm)
        omega
      | false => rw [hxj, hyj] at hP; exact absurd rfl hP

/-! ## Depth reduction -/

variable {V : Type*}

/-- A depth labelling below `D`: labels below `D` that increase along every edge. For a finite
acyclic digraph this says that every path has fewer than `D` edges (`lab_iff_paths`). -/
def Lab (E : Finset (V × V)) (D : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ e ∈ E, f e.1 < f e.2) ∧ ∀ v, f v < D

theorem Lab.mono {E : Finset (V × V)} {D D' : ℕ} (h : Lab E D) (hD : D ≤ D') : Lab E D' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, h1, fun v => lt_of_lt_of_le (h2 v) hD⟩

/-- Valiant's depth reduction: from a depth labelling below `2^k`, remove an `r / k` share of
the edges and get a depth labelling below `2^(k-r)`. -/
theorem depth_reduction [DecidableEq V] (E : Finset (V × V)) (k r : ℕ) (hr : r ≤ k)
    (h : Lab E (2 ^ k)) :
    ∃ R ⊆ E, k * R.card ≤ r * E.card ∧ Lab (E \ R) (2 ^ (k - r)) := by
  obtain ⟨f, hf, hfb⟩ := h
  let L : V × V → ℕ := fun e => lab k (f e.1) (f e.2)
  have hL : ∀ e ∈ E, L e < k ∧ (f e.1).testBit (L e) = false ∧ (f e.2).testBit (L e) = true ∧
      ∀ i, L e < i → (f e.1).testBit i = (f e.2).testBit i :=
    fun e he => lab_spec k _ _ (hfb _) (hfb _) (hf e he)
  obtain ⟨J, hJ, hJc, hJs⟩ := small_classes (range k)
    (fun j => (E.filter (fun e => L e = j)).card) r (by simpa using hr)
  refine ⟨E.filter (fun e => L e ∈ J), Finset.filter_subset _ _, ?_, ?_⟩
  · have h1 : E.card = ∑ j ∈ range k, (E.filter (fun e => L e = j)).card :=
      Finset.card_eq_sum_card_fiberwise (fun e he => by
        have := (hL e (Finset.mem_coe.mp he)).1
        simpa using this)
    have h2 : (E.filter (fun e => L e ∈ J)).card =
        ∑ j ∈ J, ((E.filter (fun e => L e ∈ J)).filter (fun e => L e = j)).card :=
      Finset.card_eq_sum_card_fiberwise (fun e he =>
        Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)
    have h3 : ∀ j ∈ J, ((E.filter (fun e => L e ∈ J)).filter (fun e => L e = j)).card =
        (E.filter (fun e => L e = j)).card := by
      intro j hj
      congr 1
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, b ▸ hj⟩, b⟩
    rw [h2, Finset.sum_congr rfl h3, h1]
    rw [Finset.card_range] at hJs
    exact hJs
  · refine ⟨fun v => comp J (f v) k, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_sdiff, Finset.mem_filter] at he
      obtain ⟨heE, hne⟩ := he
      have hnJ : L e ∉ J := fun h => hne ⟨heE, h⟩
      obtain ⟨h1, h2, h3, h4⟩ := hL e heE
      exact comp_lex J _ _ (L e) hnJ h2 h3 k h1 (fun i hi _ => h4 i hi)
    · intro v
      have := comp_lt J (f v) k
      have hc : (range k \ J).card = k - r := by
        rw [Finset.card_sdiff_of_subset hJ, Finset.card_range, hJc]
      rwa [hc] at this

/-! ## The wires of a circuit -/

/-- One gate more: its value on the wires so far. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- One gate more: its depth. -/
def dstep (d : List ℕ) (g : Gate) : List ℕ :=
  d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]

theorem gd_left {α : Type} (l l' : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem gd_last {α : Type} (l : List α) (a d : α) : (l ++ [a]).getD l.length d = a := by
  simp

theorem gd_out {α : Type} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem depths_eq (C : Circuit) (n : ℕ) :
    C.depths n = C.gates.foldl dstep (List.replicate n 0) := rfl

theorem run_length (G : List Gate) : ∀ w : List Bool, (G.foldl step w).length = w.length + G.length := by
-- github.com/jkivilin/pequalnp-related-findings · depth-reduction/lean/PV.lean · wm__gh_jkivilin_e76dd68e_1
  induction G with
  | nil => intro w; simp
  | cons g G ih =>
    intro w
    rw [List.foldl_cons, ih]
    simp [step]
    omega

private theorem wm__gh_jkivilin_e76dd68e_1 : True := trivial

theorem run_prefix (G : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (G.foldl step w).getD i false = w.getD i false := by
  induction G with
  | nil => intro w i _; rfl
  | cons g G ih =>
    intro w i hi
    rw [List.foldl_cons, ih (step w g) i (by simp [step]; omega)]
    exact gd_left w _ i false hi

theorem drun_length (G : List Gate) : ∀ d : List ℕ, (G.foldl dstep d).length = d.length + G.length := by
  induction G with
  | nil => intro d; simp
  | cons g G ih =>
    intro d
    rw [List.foldl_cons, ih]
    simp [dstep]
    omega

theorem drun_prefix (G : List Gate) : ∀ (d : List ℕ) (i : ℕ), i < d.length →
    (G.foldl dstep d).getD i 0 = d.getD i 0 := by
  induction G with
  | nil => intro d i _; rfl
  | cons g G ih =>
    intro d i hi
    rw [List.foldl_cons, ih (dstep d g) i (by simp [dstep]; omega)]
    exact gd_left d _ i 0 hi

/-- The value of gate `j`: its operation on the wires before it; a wire that does not exist
yet reads `false`. -/
theorem run_gate (G : List Gate) : ∀ (w : List Bool) (j : ℕ) (hj : j < G.length),
    (G.foldl step w).getD (w.length + j) false
      = G[j].op.eval (G[j].inputs.map fun i =>
          if i < w.length + j then (G.foldl step w).getD i false else false) := by
  induction G with
  | nil => intro w j hj; simp at hj
  | cons g G ih =>
    intro w j hj
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : (G.foldl step (step w g)).getD (w.length + 0) false
          = (step w g).getD (w.length) false := by
        rw [Nat.add_zero]
        exact run_prefix G (step w g) w.length (by simp [step])
      rw [h1]
      have h2 : (step w g).getD w.length false
          = g.op.eval (g.inputs.map fun i => w.getD i false) := gd_last w _ false
      rw [h2]
      simp only [List.getElem_cons_zero, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ifp hi, run_prefix G (step w g) i (by simp [step]; omega)]
        exact (gd_left w _ i false hi).symm
      · rw [ifn hi]
        exact gd_out w i false (Nat.le_of_not_lt hi)
    | succ j =>
      have hj' : j < G.length := by simpa using hj
      have := ih (step w g) j hj'
      have e : (step w g).length + j = w.length + (j + 1) := by simp [step]; omega
      rw [e] at this
      rw [this]
      simp only [List.getElem_cons_succ]

/-! ## Trees and their circuits -/

/-- A formula over AND, OR, NOT with constants, reading wires by index. -/
inductive Tr : Type
  | inp (i : ℕ) : Tr
  | cst (b : Bool) : Tr
  | neg (t : Tr) : Tr
  | and (t u : Tr) : Tr
  | or (t u : Tr) : Tr

def Tr.ev : Tr → (ℕ → Bool) → Bool
  | Tr.inp i, v => v i
  | Tr.cst b, _ => b
  | Tr.neg t, v => !t.ev v
  | Tr.and t u, v => t.ev v && u.ev v
  | Tr.or t u, v => t.ev v || u.ev v

def Tr.dp : Tr → ℕ
  | Tr.inp _ => 0
  | Tr.cst _ => 0
  | Tr.neg t => t.dp + 1
  | Tr.and t u => max t.dp u.dp + 1
  | Tr.or t u => max t.dp u.dp + 1

/-- Every wire read is one of the first `n`. -/
def Tr.wf (n : ℕ) : Tr → Prop
  | Tr.inp i => i < n
  | Tr.cst _ => True
  | Tr.neg t => t.wf n
  | Tr.and t u => t.wf n ∧ u.wf n
  | Tr.or t u => t.wf n ∧ u.wf n

/-- The gates of a tree, appended after `m` existing wires, and the wire of its value. -/
def tcomp : Tr → ℕ → List Gate × ℕ
  | Tr.inp i, _ => ([], i)
  | Tr.cst true, m => ([⟨GateOp.and, []⟩], m)
  | Tr.cst false, m => ([⟨GateOp.or, []⟩], m)
  | Tr.neg t, m => ((tcomp t m).1 ++ [⟨GateOp.not, [(tcomp t m).2]⟩], m + (tcomp t m).1.length)
  | Tr.and t u, m =>
      ((tcomp t m).1 ++ (tcomp u (m + (tcomp t m).1.length)).1
        ++ [⟨GateOp.and, [(tcomp t m).2, (tcomp u (m + (tcomp t m).1.length)).2]⟩],
       m + (tcomp t m).1.length + (tcomp u (m + (tcomp t m).1.length)).1.length)
  | Tr.or t u, m =>
      ((tcomp t m).1 ++ (tcomp u (m + (tcomp t m).1.length)).1
        ++ [⟨GateOp.or, [(tcomp t m).2, (tcomp u (m + (tcomp t m).1.length)).2]⟩],
       m + (tcomp t m).1.length + (tcomp u (m + (tcomp t m).1.length)).1.length)

/-- AND, OR and NOT gates of fan-in at most 2. -/
def Basis (G : List Gate) : Prop :=
  ∀ g ∈ G, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem basis_append {G H : List Gate} (hG : Basis G) (hH : Basis H) : Basis (G ++ H) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hG g h
  · exact hH g h

theorem tcomp_spec (n : ℕ) (v : ℕ → Bool) (t : Tr) : ∀ (m : ℕ) (w : List Bool) (d : List ℕ),
    t.wf n → n ≤ m → w.length = m → d.length = m → (∀ i < n, w.getD i false = v i) →
    (∀ i < n, d.getD i 0 = 0) →
    (tcomp t m).2 < m + (tcomp t m).1.length ∧ Basis (tcomp t m).1 ∧
      ((tcomp t m).1.foldl step w).getD (tcomp t m).2 false = t.ev v ∧
      ((tcomp t m).1.foldl dstep d).getD (tcomp t m).2 0 ≤ t.dp + 1 := by
  induction t with
  | inp i =>
    intro m w d hwf hnm hw hd hv hd0
    simp only [Tr.wf] at hwf
    refine ⟨by simp only [tcomp, List.length_nil]; omega, fun g hg => by simp [tcomp] at hg, ?_, ?_⟩
    · simp only [tcomp, List.foldl_nil, Tr.ev]; exact hv i hwf
    · simp only [tcomp, List.foldl_nil]; rw [hd0 i hwf]; omega
  | cst b =>
    intro m w d _ _ hw hd _ _
    cases b with
    | true =>
      refine ⟨by simp [tcomp], fun g hg => ?_, ?_, ?_⟩
      · simp only [tcomp, List.mem_singleton] at hg
        rw [hg]; simp
      · simp only [tcomp, List.foldl_cons, List.foldl_nil, Tr.ev]
        rw [← hw]
        exact gd_last w _ false
      · simp only [tcomp, List.foldl_cons, List.foldl_nil, Tr.dp]
        rw [← hd]
        show (d ++ [_]).getD d.length 0 ≤ _
        rw [gd_last]
        simp
    | false =>
      refine ⟨by simp [tcomp], fun g hg => ?_, ?_, ?_⟩
      · simp only [tcomp, List.mem_singleton] at hg
        rw [hg]; simp
      · simp only [tcomp, List.foldl_cons, List.foldl_nil, Tr.ev]
        rw [← hw]
        exact gd_last w _ false
      · simp only [tcomp, List.foldl_cons, List.foldl_nil, Tr.dp]
        rw [← hd]
        show (d ++ [_]).getD d.length 0 ≤ _
        rw [gd_last]
        simp
  | neg t ih =>
    intro m w d hwf hnm hw hd hv hd0
    obtain ⟨h1, h2, h3, h4⟩ := ih m w d hwf hnm hw hd hv hd0
    have lw : ((tcomp t m).1.foldl step w).length = m + (tcomp t m).1.length := by
      rw [run_length, hw]
    have ld : ((tcomp t m).1.foldl dstep d).length = m + (tcomp t m).1.length := by
      rw [drun_length, hd]
    refine ⟨by simp only [tcomp, List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩
    · simp only [tcomp]
      refine basis_append h2 (fun g hg => ?_)
      simp only [List.mem_singleton] at hg
      rw [hg]; simp
    · simp only [tcomp, List.foldl_append, List.foldl_cons, List.foldl_nil, Tr.ev]
      rw [← lw]
      show (_ ++ [_]).getD _ false = _
      rw [gd_last]
      simp only [List.map_cons, List.map_nil, h3]
      simp [GateOp.eval]
    · simp only [tcomp, List.foldl_append, List.foldl_cons, List.foldl_nil, Tr.dp]
      rw [← ld]
      show (_ ++ [_]).getD _ 0 ≤ _
      rw [gd_last]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      omega
  | and t u iht ihu =>
    intro m w d hwf hnm hw hd hv hd0
    obtain ⟨hwt, hwu⟩ := hwf
    obtain ⟨h1, h2, h3, h4⟩ := iht m w d hwt hnm hw hd hv hd0
    have lw : ((tcomp t m).1.foldl step w).length = m + (tcomp t m).1.length := by
      rw [run_length, hw]
    have ld : ((tcomp t m).1.foldl dstep d).length = m + (tcomp t m).1.length := by
      rw [drun_length, hd]
    obtain ⟨k1, k2, k3, k4⟩ := ihu (m + (tcomp t m).1.length) ((tcomp t m).1.foldl step w)
      ((tcomp t m).1.foldl dstep d) hwu (by omega) lw ld
      (fun i hi => by rw [run_prefix _ w i (by omega)]; exact hv i hi)
      (fun i hi => by rw [drun_prefix _ d i (by omega)]; exact hd0 i hi)
    have lw2 : ((tcomp u (m + (tcomp t m).1.length)).1.foldl step
        ((tcomp t m).1.foldl step w)).length
        = m + (tcomp t m).1.length + (tcomp u (m + (tcomp t m).1.length)).1.length := by
      rw [run_length, lw]
    have ld2 : ((tcomp u (m + (tcomp t m).1.length)).1.foldl dstep
        ((tcomp t m).1.foldl dstep d)).length
        = m + (tcomp t m).1.length + (tcomp u (m + (tcomp t m).1.length)).1.length := by
      rw [drun_length, ld]
    have e1 := run_prefix (tcomp u (m + (tcomp t m).1.length)).1 ((tcomp t m).1.foldl step w)
      (tcomp t m).2 (by omega)
    have f1 := drun_prefix (tcomp u (m + (tcomp t m).1.length)).1 ((tcomp t m).1.foldl dstep d)
      (tcomp t m).2 (by omega)
    refine ⟨by simp only [tcomp, List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩
    · simp only [tcomp]
      refine basis_append (basis_append h2 k2) (fun g hg => ?_)
      simp only [List.mem_singleton] at hg
      rw [hg]; simp
    · simp only [tcomp, List.foldl_append, List.foldl_cons, List.foldl_nil, Tr.ev]
      rw [← lw2]
      show (_ ++ [_]).getD _ false = _
      rw [gd_last]
      simp only [List.map_cons, List.map_nil, e1, h3, k3]
      simp [GateOp.eval]
    · simp only [tcomp, List.foldl_append, List.foldl_cons, List.foldl_nil, Tr.dp]
      rw [← ld2]
      show (_ ++ [_]).getD _ 0 ≤ _
      rw [gd_last]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, f1]
      omega
  | or t u iht ihu =>
    intro m w d hwf hnm hw hd hv hd0
    obtain ⟨hwt, hwu⟩ := hwf
    obtain ⟨h1, h2, h3, h4⟩ := iht m w d hwt hnm hw hd hv hd0
    have lw : ((tcomp t m).1.foldl step w).length = m + (tcomp t m).1.length := by
      rw [run_length, hw]
    have ld : ((tcomp t m).1.foldl dstep d).length = m + (tcomp t m).1.length := by
      rw [drun_length, hd]
    obtain ⟨k1, k2, k3, k4⟩ := ihu (m + (tcomp t m).1.length) ((tcomp t m).1.foldl step w)
      ((tcomp t m).1.foldl dstep d) hwu (by omega) lw ld
      (fun i hi => by rw [run_prefix _ w i (by omega)]; exact hv i hi)
      (fun i hi => by rw [drun_prefix _ d i (by omega)]; exact hd0 i hi)
    have lw2 : ((tcomp u (m + (tcomp t m).1.length)).1.foldl step
        ((tcomp t m).1.foldl step w)).length
        = m + (tcomp t m).1.length + (tcomp u (m + (tcomp t m).1.length)).1.length := by
-- github.com/jkivilin/pequalnp-related-findings · depth-reduction/lean/PV.lean · wm__gh_jkivilin_e76dd68e_2
      rw [run_length, lw]
    have ld2 : ((tcomp u (m + (tcomp t m).1.length)).1.foldl dstep
        ((tcomp t m).1.foldl dstep d)).length
        = m + (tcomp t m).1.length + (tcomp u (m + (tcomp t m).1.length)).1.length := by
      rw [drun_length, ld]
    have e1 := run_prefix (tcomp u (m + (tcomp t m).1.length)).1 ((tcomp t m).1.foldl step w)
      (tcomp t m).2 (by omega)
    have f1 := drun_prefix (tcomp u (m + (tcomp t m).1.length)).1 ((tcomp t m).1.foldl dstep d)
      (tcomp t m).2 (by omega)
    refine ⟨by simp only [tcomp, List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩
    · simp only [tcomp]
      refine basis_append (basis_append h2 k2) (fun g hg => ?_)
      simp only [List.mem_singleton] at hg
      rw [hg]; simp
    · simp only [tcomp, List.foldl_append, List.foldl_cons, List.foldl_nil, Tr.ev]
      rw [← lw2]
      show (_ ++ [_]).getD _ false = _
      rw [gd_last]
      simp only [List.map_cons, List.map_nil, e1, h3, k3]
      simp [GateOp.eval]
    · simp only [tcomp, List.foldl_append, List.foldl_cons, List.foldl_nil, Tr.dp]
      rw [← ld2]
      show (_ ++ [_]).getD _ 0 ≤ _
      rw [gd_last]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, f1]
      omega

/-- A tree on the first `n` wires has a circuit of AND, OR, NOT gates of fan-in at most 2 with
the same value and depth at most one more. -/
theorem tree_circuit (n : ℕ) (t : Tr) (ht : t.wf n) :
    ∃ C' : Circuit, Basis C'.gates ∧
      (∀ x : List Bool, x.length = n → C'.eval x = t.ev (fun i => x.getD i false)) ∧
      C'.depth n ≤ t.dp + 1 := by
  refine ⟨⟨(tcomp t n).1, (tcomp t n).2⟩, ?_, ?_, ?_⟩
  · exact (tcomp_spec n (fun _ => false) t n (List.replicate n false) (List.replicate n 0) ht
      le_rfl (by simp) (by simp) (fun i hi => by simp [hi]) (fun i hi => by simp [hi])).2.1
  · intro x hx
    exact (tcomp_spec n (fun i => x.getD i false) t n x (List.replicate n 0) ht
      le_rfl hx (by simp) (fun i _ => rfl) (fun i hi => by simp [hi])).2.2.1
  · exact (tcomp_spec n (fun _ => false) t n (List.replicate n false) (List.replicate n 0) ht
      le_rfl (by simp) (by simp) (fun i hi => by simp [hi]) (fun i hi => by simp [hi])).2.2.2

/-! ## The trees of a circuit with some wires cut -/

/-- The tree of a gate with at most two inputs. -/
def mk : GateOp → List Tr → Tr
  | GateOp.and, [] => Tr.cst true
  | GateOp.and, [a] => a
  | GateOp.and, a :: b :: _ => Tr.and a b
  | GateOp.or, [] => Tr.cst false
  | GateOp.or, [a] => a
  | GateOp.or, a :: b :: _ => Tr.or a b
  | GateOp.not, [] => Tr.cst true
  | GateOp.not, a :: _ => Tr.neg a
  | _, _ => Tr.cst false

private theorem wm__gh_jkivilin_e76dd68e_2 : True := trivial

theorem mk_ev (op : GateOp) (cs : List Tr) (v : ℕ → Bool)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hl : cs.length ≤ 2) :
    (mk op cs).ev v = op.eval (cs.map fun c => c.ev v) := by
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · rcases hop with h | h | h <;> subst h <;> simp [mk, Tr.ev, GateOp.eval]
  · rcases hop with h | h | h <;> subst h <;> simp [mk, Tr.ev, GateOp.eval]
  · rcases hop with h | h | h <;> subst h <;> simp [mk, Tr.ev, GateOp.eval]
  · simp at hl

theorem mk_dp (op : GateOp) (cs : List Tr) (D : ℕ) (h : ∀ c ∈ cs, c.dp ≤ D) :
    (mk op cs).dp ≤ D + 1 := by
  rcases cs with _ | ⟨a, _ | ⟨b, cs⟩⟩
  · cases op <;> simp [mk, Tr.dp]
  · have ha := h a (by simp)
    cases op <;> simp [mk, Tr.dp] <;> omega
  · have ha := h a (by simp)
    have hb := h b (by simp)
    cases op <;> simp [mk, Tr.dp] <;> omega

theorem mk_wf (n : ℕ) (op : GateOp) (cs : List Tr) (h : ∀ c ∈ cs, c.wf n) : (mk op cs).wf n := by
  rcases cs with _ | ⟨a, _ | ⟨b, cs⟩⟩
  · cases op <;> simp [mk, Tr.wf]
  · have ha := h a (by simp)
    cases op <;> simp [mk, Tr.wf, ha]
  · have ha := h a (by simp)
    have hb := h b (by simp)
    cases op <;> simp [mk, Tr.wf, ha, hb]

def dflt : Gate := ⟨GateOp.or, []⟩

def gateAt (C : Circuit) (j : ℕ) : Gate := C.gates.getD j dflt

theorem gateAt_eq (C : Circuit) (j : ℕ) (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  unfold gateAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

/-- The wires of the circuit: `(i, w)` when the gate at wire `w` reads the earlier wire `i`. -/
def edges (C : Circuit) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range C.gates.length).biUnion (fun j =>
    (((gateAt C j).inputs.toFinset).filter (fun i => i < n + j)).image (fun i => (i, n + j)))

theorem mem_edges (C : Circuit) (n j i : ℕ) (hj : j < C.gates.length)
    (hi : i ∈ (gateAt C j).inputs) (hlt : i < n + j) : (i, n + j) ∈ edges C n := by
  unfold edges
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_image.mpr ⟨i, ?_, rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hlt⟩

theorem edges_spec (C : Circuit) (n : ℕ) (e : ℕ × ℕ) (he : e ∈ edges C n) :
    e.1 < e.2 ∧ ∃ j, j < C.gates.length ∧ e.2 = n + j := by
  unfold edges at he
  obtain ⟨j, hj, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
  exact ⟨(Finset.mem_filter.mp hi).2, j, Finset.mem_range.mp hj, rfl⟩

theorem edges_card (C : Circuit) (n : ℕ) (hB : Basis C.gates) :
    (edges C n).card ≤ 2 * C.gates.length := by
  unfold edges
  refine le_trans Finset.card_biUnion_le ?_
  have : ∀ j ∈ Finset.range C.gates.length,
      ((((gateAt C j).inputs.toFinset).filter (fun i => i < n + j)).image
        (fun i => (i, n + j))).card ≤ 2 := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hg := (hB (C.gates[j]) (List.getElem_mem hj')).2
    rw [← gateAt_eq C j hj'] at hg
    exact le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _)
      (le_trans (List.toFinset_card_le _) hg))
  calc ∑ j ∈ Finset.range C.gates.length, _ ≤ ∑ _j ∈ Finset.range C.gates.length, 2 :=
        Finset.sum_le_sum this
    _ = 2 * C.gates.length := by simp [mul_comm]

theorem edges_lab (C : Circuit) (n : ℕ) : Lab (edges C n) (C.gates.length + 1) := by
  refine ⟨fun w => if w < n then 0 else min (w - n + 1) C.gates.length, ?_, ?_⟩
  · intro e he
    obtain ⟨hlt, j, hj, he2⟩ := edges_spec C n e he
    simp only [he2] at hlt ⊢
    rw [ifn (by omega : ¬ n + j < n)]
    by_cases h1 : e.1 < n
    · rw [ifp h1]; omega
    · rw [ifn h1]; omega
  · intro v
    show (if v < n then 0 else min (v - n + 1) C.gates.length) < C.gates.length + 1
    by_cases h1 : v < n
    · rw [ifp h1]; omega
    · rw [ifn h1]; omega

/-- The tree of wire `w` when the wires in `R` are cut and read the guessed values `α`;
`f` is fuel, enough when `w < f`. -/
def bt (C : Circuit) (n : ℕ) (R : Finset (ℕ × ℕ)) (α : ℕ → Bool) : ℕ → ℕ → Tr
  | 0, _ => Tr.cst false
  | f + 1, w =>
    if w < n then Tr.inp w
    else if w < n + C.gates.length then
      mk (gateAt C (w - n)).op ((gateAt C (w - n)).inputs.map (fun i =>
        if i < w then (if (i, w) ∈ R then Tr.cst (α i) else bt C n R α f i) else Tr.cst false))
    else Tr.cst false

theorem bt_wf (C : Circuit) (n : ℕ) (R : Finset (ℕ × ℕ)) (α : ℕ → Bool) :
    ∀ f w, (bt C n R α f w).wf n := by
  intro f
  induction f with
  | zero => intro w; simp [bt, Tr.wf]
  | succ f ih =>
    intro w
    simp only [bt]
    by_cases h1 : w < n
    · rw [ifp h1]; exact h1
    · rw [ifn h1]
      by_cases h2 : w < n + C.gates.length
      · rw [ifp h2]
        apply mk_wf
        intro c hc
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
        by_cases h3 : i < w
        · rw [ifp h3]
          by_cases h4 : (i, w) ∈ R
          · rw [ifp h4]; trivial
          · rw [ifn h4]; exact ih i
        · rw [ifn h3]; trivial
      · rw [ifn h2]; trivial

theorem bt_dp (C : Circuit) (n : ℕ) (R : Finset (ℕ × ℕ)) (α : ℕ → Bool) (g : ℕ → ℕ)
    (hg : ∀ e ∈ edges C n \ R, g e.1 < g e.2) : ∀ f w, (bt C n R α f w).dp ≤ g w + 1 := by
  intro f
  induction f with
  | zero => intro w; simp [bt, Tr.dp]
  | succ f ih =>
    intro w
    simp only [bt]
    by_cases h1 : w < n
    · rw [ifp h1]; simp [Tr.dp]
    · rw [ifn h1]
      by_cases h2 : w < n + C.gates.length
      · rw [ifp h2]
        apply mk_dp
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
        by_cases h3 : i < w
        · rw [ifp h3]
          by_cases h4 : (i, w) ∈ R
          · rw [ifp h4]; simp [Tr.dp]
          · rw [ifn h4]
            have hw : w = n + (w - n) := by omega
            have hE : (i, w) ∈ edges C n := by
              rw [hw]
              exact mem_edges C n (w - n) i (by omega) hi (by omega)
            have := hg (i, w) (Finset.mem_sdiff.mpr ⟨hE, h4⟩)
            have := ih i
            simp only at *
            omega
        · rw [ifn h3]; simp [Tr.dp]
      · rw [ifn h2]; simp [Tr.dp]

/-- If each guessed value is right, or agrees with the tree of its wire, then every tree has
the value of its wire. -/
theorem bt_true (C : Circuit) (n : ℕ) (hB : Basis C.gates) (R : Finset (ℕ × ℕ)) (α : ℕ → Bool)
    (x : List Bool) (hx : x.length = n)
    (Hrem : ∀ i w, (i, w) ∈ R → i < w → w < n + C.gates.length →
      α i = (C.wires x).getD i false ∨
        (bt C n R α (n + C.gates.length) i).ev (fun i => x.getD i false) = α i) :
    ∀ w, w < n + C.gates.length → ∀ f, w < f →
      (bt C n R α f w).ev (fun i => x.getD i false) = (C.wires x).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [bt]
    by_cases h1 : w < n
    · rw [ifp h1]
      simp only [Tr.ev]
      rw [wires_eq, run_prefix _ x w (by omega)]
    · rw [ifn h1, ifp hw]
      have hj : w - n < C.gates.length := by omega
      have hgB := hB (C.gates[w - n]) (List.getElem_mem hj)
      rw [← gateAt_eq C (w - n) hj] at hgB
      rw [mk_ev _ _ _ hgB.1 (by rw [List.length_map]; exact hgB.2)]
      have rg := run_gate C.gates x (w - n) hj
      have e : x.length + (w - n) = w := by omega
      rw [e, ← gateAt_eq C (w - n) hj] at rg
      rw [wires_eq, rg, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      by_cases h3 : i < w
      · rw [ifp h3, ifp h3]
        by_cases h4 : (i, w) ∈ R
        · rw [ifp h4]
          simp only [Tr.ev]
          rcases Hrem i w h4 h3 hw with h | h
          · exact h
          · rw [← h]
-- github.com/jkivilin/pequalnp-related-findings · depth-reduction/lean/PV.lean · wm__gh_jkivilin_e76dd68e_3
            exact ih i h3 (by omega) _ (by omega)
        · rw [ifn h4]
          exact ih i h3 (by omega) f' (by omega)
      · rw [ifn h3, ifn h3]
        rfl

/-! ## Guessing the cut wires -/

/-- `h` when `b` is true, its negation otherwise. -/
def lit (b : Bool) (h : Tr) : Tr := if b then h else Tr.neg h

private theorem wm__gh_jkivilin_e76dd68e_3 : True := trivial

theorem lit_ev (b : Bool) (h : Tr) (v : ℕ → Bool) : (lit b h).ev v = true ↔ h.ev v = b := by
  cases b <;> simp [lit, Tr.ev]

theorem lit_dp (b : Bool) (h : Tr) : (lit b h).dp ≤ h.dp + 1 := by
  cases b <;> simp [lit, Tr.dp]

theorem lit_wf (n : ℕ) (b : Bool) (h : Tr) (hh : h.wf n) : (lit b h).wf n := by
  cases b <;> simp [lit, Tr.wf, hh]

/-- The AND of a list of trees and one more, as a chain. -/
def andL : List Tr → Tr → Tr
  | [], z => z
  | x :: xs, z => Tr.and x (andL xs z)

theorem andL_ev (xs : List Tr) (z : Tr) (v : ℕ → Bool) :
    (andL xs z).ev v = true ↔ (∀ x ∈ xs, x.ev v = true) ∧ z.ev v = true := by
  induction xs with
  | nil => simp [andL]
  | cons x xs ih => simp [andL, Tr.ev, ih, and_assoc]

theorem andL_dp (xs : List Tr) (z : Tr) (B : ℕ) (h : ∀ x ∈ xs, x.dp ≤ B) (hz : z.dp ≤ B) :
    (andL xs z).dp ≤ xs.length + B := by
  induction xs with
  | nil => simpa [andL] using hz
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [andL, Tr.dp, List.length_cons]
    omega

theorem andL_wf (n : ℕ) (xs : List Tr) (z : Tr) (h : ∀ x ∈ xs, x.wf n) (hz : z.wf n) :
    (andL xs z).wf n := by
  induction xs with
  | nil => simpa [andL] using hz
  | cons x xs ih =>
    exact ⟨h x (by simp), ih (fun y hy => h y (by simp [hy]))⟩

/-- The OR over all values of the guesses at the wires of the list. -/
def allA (bodyf : (ℕ → Bool) → Tr) : List ℕ → (ℕ → Bool) → Tr
  | [], α => bodyf α
  | t :: l, α =>
    Tr.or (allA bodyf l (Function.update α t false)) (allA bodyf l (Function.update α t true))

theorem allA_ev (bodyf : (ℕ → Bool) → Tr) (v : ℕ → Bool) : ∀ (l : List ℕ) (α : ℕ → Bool),
    (allA bodyf l α).ev v = true ↔ ∃ β : ℕ → Bool, (∀ i, i ∉ l → β i = α i) ∧
      (bodyf β).ev v = true := by
  intro l
  induction l with
  | nil =>
    intro α
    constructor
    · intro h; exact ⟨α, fun _ _ => rfl, h⟩
    · rintro ⟨β, hβ, h⟩
      have : β = α := funext (fun i => hβ i (by simp))
      rw [← this]; exact h
  | cons t l ih =>
    intro α
    simp only [allA, Tr.ev, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨β, hβ, h⟩ | ⟨β, hβ, h⟩)
      · refine ⟨β, fun i hi => ?_, h⟩
        rw [hβ i (fun hl => hi (List.mem_cons_of_mem _ hl)),
          Function.update_of_ne (fun e => hi (by rw [e]; exact List.mem_cons_self))]
      · refine ⟨β, fun i hi => ?_, h⟩
        rw [hβ i (fun hl => hi (List.mem_cons_of_mem _ hl)),
          Function.update_of_ne (fun e => hi (by rw [e]; exact List.mem_cons_self))]
    · rintro ⟨β, hβ, h⟩
      cases hb : β t with
      | false =>
        left
        refine ⟨β, fun i hi => ?_, h⟩
        by_cases e : i = t
        · rw [e, hb, Function.update_self]
        · rw [Function.update_of_ne e]
          exact hβ i (fun hm => by
            rcases List.mem_cons.mp hm with h1 | h1
            · exact e h1
            · exact hi h1)
      | true =>
        right
        refine ⟨β, fun i hi => ?_, h⟩
        by_cases e : i = t
        · rw [e, hb, Function.update_self]
        · rw [Function.update_of_ne e]
          exact hβ i (fun hm => by
            rcases List.mem_cons.mp hm with h1 | h1
            · exact e h1
            · exact hi h1)

theorem allA_dp (bodyf : (ℕ → Bool) → Tr) (B : ℕ) (h : ∀ β, (bodyf β).dp ≤ B) :
    ∀ (l : List ℕ) (α : ℕ → Bool), (allA bodyf l α).dp ≤ l.length + B := by
  intro l
  induction l with
  | nil => intro α; simpa [allA] using h α
  | cons t l ih =>
    intro α
    have h1 := ih (Function.update α t false)
    have h2 := ih (Function.update α t true)
    simp only [allA, Tr.dp, List.length_cons]
    omega

theorem allA_wf (n : ℕ) (bodyf : (ℕ → Bool) → Tr) (h : ∀ β, (bodyf β).wf n) :
    ∀ (l : List ℕ) (α : ℕ → Bool), (allA bodyf l α).wf n := by
  intro l
  induction l with
  | nil => intro α; exact h α
  | cons t l ih => intro α; exact ⟨ih _, ih _⟩

/-- Cut the wires `R`, guess their values, check the guesses, and read the output: a tree for
the circuit of depth at most `2 |R| + D + 1` when the rest has depth labels below `D`. -/
theorem guess (C : Circuit) (n : ℕ) (hB : Basis C.gates) (R : Finset (ℕ × ℕ))
    (hR : R ⊆ edges C n) (g : ℕ → ℕ) (hg : ∀ e ∈ edges C n \ R, g e.1 < g e.2) (D : ℕ)
    (hgb : ∀ v, g v < D) (hout : C.output < n + C.gates.length) :
    ∃ t : Tr, t.wf n ∧ (∀ x : List Bool, x.length = n →
      t.ev (fun i => x.getD i false) = C.eval x) ∧ t.dp ≤ 2 * R.card + D + 1 := by
  classical
  set T : List ℕ := (R.image Prod.fst).toList with hT
  have Tlen : T.length ≤ R.card := by
    rw [hT, Finset.length_toList]
    exact Finset.card_image_le
  have Tmem : ∀ i w, (i, w) ∈ R → i ∈ T := by
    intro i w h
    rw [hT, Finset.mem_toList]
    exact Finset.mem_image.mpr ⟨(i, w), h, rfl⟩
  have Tlt : ∀ t ∈ T, t < n + C.gates.length := by
    intro t ht
    rw [hT, Finset.mem_toList] at ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h1, j, hj, h2⟩ := edges_spec C n e (hR he)
    omega
  set F : ℕ := n + C.gates.length with hF
  set bodyf : (ℕ → Bool) → Tr := fun β =>
    andL (T.map (fun t => lit (β t) (bt C n R β F t))) (bt C n R β F C.output) with hbody
  refine ⟨allA bodyf T (fun _ => false), ?_, ?_, ?_⟩
  · apply allA_wf
    intro β
    apply andL_wf
    · intro c hc
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
      exact lit_wf n _ _ (bt_wf C n R β F t)
    · exact bt_wf C n R β F C.output
  · intro x hx
    have key : (allA bodyf T (fun _ => false)).ev (fun i => x.getD i false) = true
        ↔ C.eval x = true := by
      rw [allA_ev]
      constructor
      · rintro ⟨β, _, hb⟩
        rw [hbody] at hb
        simp only at hb
        rw [andL_ev] at hb
        obtain ⟨h1, h2⟩ := hb
        have cons : ∀ t ∈ T, (bt C n R β F t).ev (fun i => x.getD i false) = β t := by
          intro t ht
          exact (lit_ev _ _ _).mp (h1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
        have tr := bt_true C n hB R β x hx
          (fun i w hiw _ _ => Or.inr (cons i (Tmem i w hiw))) C.output hout F hout
        rw [tr] at h2
        exact h2
      · intro hval
        set β : ℕ → Bool := fun i => if i ∈ T then (C.wires x).getD i false else false with hβ
        have tr := bt_true C n hB R β x hx
          (fun i w hiw _ _ => Or.inl (by simp only [hβ]; rw [ifp (Tmem i w hiw)]))
        refine ⟨β, fun i hi => by simp only [hβ]; rw [ifn hi], ?_⟩
        rw [hbody]
        simp only
        rw [andL_ev]
        refine ⟨fun c hc => ?_, ?_⟩
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
          rw [lit_ev, tr t (Tlt t ht) F (Tlt t ht)]
          simp only [hβ]
          rw [ifp ht]
        · rw [tr C.output hout F hout]
          exact hval
    cases h1 : (allA bodyf T (fun _ => false)).ev (fun i => x.getD i false) <;>
      cases h2 : C.eval x <;> simp_all
  · have hb : ∀ β, (bodyf β).dp ≤ T.length + (D + 1) := by
      intro β
      rw [hbody]
      simp only
      have := andL_dp (T.map (fun t => lit (β t) (bt C n R β F t))) (bt C n R β F C.output)
        (D + 1) (fun c hc => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
          have h1 := lit_dp (β t) (bt C n R β F t)
          have h2 := bt_dp C n R β g hg F t
          have h3 := hgb t
          omega) (by
          have h2 := bt_dp C n R β g hg F C.output
          have h3 := hgb C.output
          omega)
      rw [List.length_map] at this
      exact this
    have := allA_dp bodyf (T.length + (D + 1)) hb T (fun _ => false)
    omega

/-- Paterson and Valiant, with a log log factor: a circuit of AND, OR and NOT gates of fan-in
at most 2 with `s` gates, `s + 1 ≤ 2^k`, has an equivalent circuit of the same kind of depth at
most `2 (2 r s / k) + 2^(k-r) + 2`, for every `r ≤ k`. -/
theorem pv (C : Circuit) (hB : Basis C.gates) (n k r : ℕ) (hr : r ≤ k) (hk : 1 ≤ k)
    (hs : C.size + 1 ≤ 2 ^ k) :
    ∃ C' : Circuit, Basis C'.gates ∧ (∀ x : List Bool, x.length = n → C'.eval x = C.eval x) ∧
      C'.depth n ≤ 2 * (r * (2 * C.size) / k) + 2 ^ (k - r) + 2 := by
  by_cases hout : C.output < n + C.gates.length
  · obtain ⟨R, hRsub, hRc, g, hg, hgb⟩ := depth_reduction (edges C n) k r hr
      ((edges_lab C n).mono hs)
    obtain ⟨t, htw, hte, htd⟩ := guess C n hB R hRsub g hg (2 ^ (k - r)) hgb hout
    obtain ⟨C', hB', he', hd'⟩ := tree_circuit n t htw
    refine ⟨C', hB', fun x hx => by rw [he' x hx, hte x hx], ?_⟩
    have hcard := edges_card C n hB
    have hR : R.card ≤ r * (2 * C.size) / k := by
      rw [Nat.le_div_iff_mul_le hk]
      calc R.card * k = k * R.card := Nat.mul_comm _ _
        _ ≤ r * (edges C n).card := hRc
        _ ≤ r * (2 * C.size) := Nat.mul_le_mul_left _ hcard
    generalize r * (2 * C.size) / k = X at hR ⊢
    omega
  · obtain ⟨C', hB', he', hd'⟩ := tree_circuit n (Tr.cst false) trivial
    refine ⟨C', hB', fun x hx => ?_, ?_⟩
    · rw [he' x hx]
      show false = (C.wires x).getD C.output false
      rw [gd_out]
      rw [wires_eq, run_length, hx]
      omega
    · simp only [Tr.dp] at hd'
      exact le_trans hd' (by
        generalize r * (2 * C.size) / k = X
        generalize 2 ^ (k - r) = P
        omega)

/-- The same with `k = ⌈log₂ (s+1)⌉` and `r = ⌊log₂ k⌋`: depth at most
`(4 s (log₂ k + 1)) / k + 2`, that is `O(s log log s / log s)`. -/
theorem pv_log (C : Circuit) (hB : Basis C.gates) (n : ℕ) (hs : 1 ≤ C.size) :
    ∃ C' : Circuit, Basis C'.gates ∧ (∀ x : List Bool, x.length = n → C'.eval x = C.eval x) ∧
      Nat.clog 2 (C.size + 1) * C'.depth n
        ≤ 4 * C.size * (Nat.log 2 (Nat.clog 2 (C.size + 1)) + 1)
          + 2 * Nat.clog 2 (C.size + 1) := by
  set k := Nat.clog 2 (C.size + 1) with hk
  set r := Nat.log 2 k with hr
  have hk1 : 1 ≤ k := Nat.clog_pos (by norm_num) (by omega)
  have hsk : C.size + 1 ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
-- github.com/jkivilin/pequalnp-related-findings · depth-reduction/lean/PV.lean · wm__gh_jkivilin_e76dd68e_4
  have hrk : r ≤ k := by
    have h1 : 2 ^ r ≤ k := Nat.pow_log_le_self 2 (by omega)
    have h2 : r < 2 ^ r := Nat.lt_two_pow_self
    omega
  obtain ⟨C', hB', he', hd'⟩ := pv C hB n k r hrk hk1 hsk
  refine ⟨C', hB', he', ?_⟩
  have h1 : k * (r * (2 * C.size) / k) ≤ r * (2 * C.size) := Nat.mul_div_le _ _
  have h2 : 2 ^ (k - 1) < C.size + 1 := Nat.pow_pred_clog_lt_self 2 (by omega)
  have h3 : k < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have h4 : 2 ^ (k - r) * 2 ^ r = 2 ^ k := by rw [← pow_add]; congr 1; omega
  have h5 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h6 : k * 2 ^ (k - r) ≤ 4 * C.size := by
    have a1 : k * 2 ^ (k - r) ≤ 2 ^ (r + 1) * 2 ^ (k - r) := Nat.mul_le_mul_right _ h3.le
    have a2 : 2 ^ (r + 1) * 2 ^ (k - r) = 2 * 2 ^ k := by rw [pow_succ, ← h4]; ring
    omega
  have h7 := Nat.mul_le_mul_left k hd'
  have e : k * (2 * (r * (2 * C.size) / k) + 2 ^ (k - r) + 2)
      = 2 * (k * (r * (2 * C.size) / k)) + k * 2 ^ (k - r) + 2 * k := by ring
  rw [e] at h7
  have e2 : 4 * C.size * (r + 1) = 2 * (r * (2 * C.size)) + 4 * C.size := by ring
  rw [e2]
  generalize k * (r * (2 * C.size) / k) = Y at h1 h7
  generalize r * (2 * C.size) = Z at h1 ⊢
  generalize k * 2 ^ (k - r) = Q at h6 h7
  generalize C'.depth n = dd at h7 ⊢
  have h8 : k * dd ≤ 2 * Y + Q + 2 * k := h7
  nlinarith

end SP59

#print axioms SP59.pv
#print axioms SP59.pv_log

#print axioms SP59.pv
#print axioms SP59.pv_log

-- End of depth-reduction/lean/PV.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_e76dd68e
