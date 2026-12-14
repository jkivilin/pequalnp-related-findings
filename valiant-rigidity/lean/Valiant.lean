import Mathlib

/-
  valiant-rigidity/lean/Valiant.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_990073a1.
-/

/-!
# Valiant 1977: depth reduction, linear circuits and rigidity

* `depth_reduction`: a digraph with a depth labelling below `2^k` has a set `R` of edges with
  `k * |R| ≤ r * |E|` whose removal leaves a depth labelling below `2^(k-r)`.
* `valiant_decomp`: a matrix computed by a fan-in 2 linear circuit with `s` gates and depth below
  `2^k` is `B + C` with `k * rank B ≤ r * 2s` and at most `2^(2^(k-r)) / 2` nonzeros in each row
  of `C`.
* `valiant`, `valiant_explicit`: a rigid matrix has no small circuit of small depth.
-/

namespace SP54

open Finset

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

/-- `Path E v l`: there is a path with `l` edges that ends in `v`. -/
inductive Path (E : Finset (V × V)) : V → ℕ → Prop
  | nil (v : V) : Path E v 0
  | cons {u v : V} {l : ℕ} : Path E u l → (u, v) ∈ E → Path E v (l + 1)

/-- A depth labelling below `D` exists exactly when every path has fewer than `D` edges. -/
theorem lab_iff_paths (E : Finset (V × V)) (D : ℕ) :
    Lab E D ↔ ∀ v l, Path E v l → l < D := by
  classical
  constructor
  · rintro ⟨f, hf, hb⟩ v l hp
    have : l ≤ f v := by
      induction hp with
      | nil v => exact Nat.zero_le _
      | cons _ he ih => have := hf _ he; simp only at this; omega
    exact lt_of_le_of_lt this (hb v)
  · intro h
    have hP : ∀ v, Path E v (Nat.findGreatest (fun l => Path E v l) D) := fun v =>
      Nat.findGreatest_spec (P := fun l => Path E v l) (Nat.zero_le D) (Path.nil v)
    refine ⟨fun v => Nat.findGreatest (fun l => Path E v l) D, ?_, fun v => h v _ (hP v)⟩
    intro e he
    have hp : Path E e.2 (Nat.findGreatest (fun l => Path E e.1 l) D + 1) := Path.cons (hP e.1) he
    have hlt := h _ _ hp
    show Nat.findGreatest (fun l => Path E e.1 l) D < Nat.findGreatest (fun l => Path E e.2 l) D
    exact Nat.lt_of_succ_le (Nat.le_findGreatest (P := fun l => Path E e.2 l) (by omega) hp)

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

-- github.com/jkivilin/pequalnp-related-findings · valiant-rigidity/lean/Valiant.lean · wm__gh_jkivilin_990073a1_1
/-! ## Linear circuits of fan-in 2 -/

/-- A linear circuit with `n` inputs on the nodes `V`: a node `w` is the input `i` when
`inp w = some i`; otherwise it is a gate computing `a w` times node `l w` plus `b w` times node
`r w`. -/
structure LinCircuit (F : Type*) (n : ℕ) (V : Type*) where
  inp : V → Option (Fin n)
  l : V → V
  r : V → V
  a : V → F
  b : V → F

variable {F : Type*} [Field F] [Fintype V] [DecidableEq V] {n m : ℕ}

/-- The gates. -/
def gates (c : LinCircuit F n V) : Finset V := univ.filter (fun w => c.inp w = none)

/-- The size: the number of gates. -/
def size (c : LinCircuit F n V) : ℕ := (gates c).card

/-- The wires, as pairs (from, to). -/
def edges (c : LinCircuit F n V) : Finset (V × V) :=
  (gates c).image (fun w => (c.l w, w)) ∪ (gates c).image (fun w => (c.r w, w))

/-- `val w` is the linear form computed at the node `w`, as its vector of coefficients. -/
def Eval (c : LinCircuit F n V) (val : V → Fin n → F) : Prop :=
  (∀ w i, c.inp w = some i → val w = Pi.single i 1) ∧
    ∀ w, c.inp w = none → val w = c.a w • val (c.l w) + c.b w • val (c.r w)

/-- The circuit computes `x ↦ A x` at the output nodes `out`: row `o` of `A` is the linear form
at `out o`. -/
def Computes (c : LinCircuit F n V) (out : Fin m → V) (A : Matrix (Fin m) (Fin n) F) : Prop :=
  ∃ val, Eval c val ∧ ∀ o, val (out o) = A o

omit [Field F] in
theorem mem_edges_l (c : LinCircuit F n V) (w : V) (h : c.inp w = none) :
    (c.l w, w) ∈ edges c :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)

omit [Field F] in
theorem mem_edges_r (c : LinCircuit F n V) (w : V) (h : c.inp w = none) :
    (c.r w, w) ∈ edges c :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)

omit [Field F] in
theorem edges_card_le (c : LinCircuit F n V) : (edges c).card ≤ 2 * size c := by
  have h1 := Finset.card_union_le ((gates c).image (fun w => (c.l w, w)))
    ((gates c).image (fun w => (c.r w, w)))
  have h2 : ((gates c).image (fun w => (c.l w, w))).card ≤ (gates c).card := Finset.card_image_le
  have h3 : ((gates c).image (fun w => (c.r w, w))).card ≤ (gates c).card := Finset.card_image_le
  unfold edges size
  omega

/-- With a depth labelling, the linear forms at the nodes are determined by the circuit. -/
theorem eval_unique (c : LinCircuit F n V) (D : ℕ) (h : Lab (edges c) D)
    (v1 v2 : V → Fin n → F) (h1 : Eval c v1) (h2 : Eval c v2) : v1 = v2 := by
  obtain ⟨f, hf, _⟩ := h
  funext w
  induction hN : f w using Nat.strong_induction_on generalizing w with
  | _ N ih =>
    cases hi : c.inp w with
    | some i => rw [h1.1 w i hi, h2.1 w i hi]
    | none =>
      have hl := hf _ (mem_edges_l c w hi)
      have hr := hf _ (mem_edges_r c w hi)
      simp only at hl hr
      rw [h1.2 w hi, h2.2 w hi, ih _ (by omega) (c.l w) rfl, ih _ (by omega) (c.r w) rfl]

/-- After removing the wires `R`, with a depth labelling `g` of the rest: the form at a node is
a combination of the forms at the tails of removed wires, plus a form on at most `2^(g w)`
inputs. -/
theorem span_decomp (c : LinCircuit F n V) (val : V → Fin n → F) (hv : Eval c val)
    (R : Finset (V × V)) (g : V → ℕ) (hg : ∀ e ∈ edges c \ R, g e.1 < g e.2) (w : V) :
    ∃ S : Finset (Fin n), S.card ≤ 2 ^ g w ∧ ∃ x y : Fin n → F,
      x ∈ Submodule.span F ((fun e : V × V => val e.1) '' (R : Set (V × V))) ∧
      val w = x + y ∧ ∀ i, i ∉ S → y i = 0 := by
  classical
  induction hN : g w using Nat.strong_induction_on generalizing w with
  | _ N ih =>
    cases hi : c.inp w with
    | some i =>
      refine ⟨{i}, by rw [Finset.card_singleton]; exact Nat.one_le_two_pow, 0, val w,
        Submodule.zero_mem _, (zero_add _).symm, ?_⟩
      intro j hj
      have hji : j ≠ i := by simpa using hj
      rw [hv.1 w i hi]
      simp [hji]
    | none =>
      have child : ∀ u, (u, w) ∈ edges c → ∃ S : Finset (Fin n), 2 * S.card ≤ 2 ^ N ∧
          ∃ x y : Fin n → F,
            x ∈ Submodule.span F ((fun e : V × V => val e.1) '' (R : Set (V × V))) ∧
            val u = x + y ∧ ∀ i, i ∉ S → y i = 0 := by
        intro u hu
        by_cases hR : (u, w) ∈ R
        · exact ⟨∅, by simp, val u, 0, Submodule.subset_span ⟨(u, w), hR, rfl⟩, (add_zero _).symm,
            fun _ _ => rfl⟩
        · have hlt : g u < g w := hg (u, w) (Finset.mem_sdiff.mpr ⟨hu, hR⟩)
          obtain ⟨S, hS, x, y, hx, hxy, hy⟩ := ih (g u) (by omega) u rfl
          refine ⟨S, ?_, x, y, hx, hxy, hy⟩
          calc 2 * S.card ≤ 2 * 2 ^ g u := Nat.mul_le_mul_left 2 hS
            _ = 2 ^ (g u + 1) := by ring
            _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
      obtain ⟨S1, hS1, x1, y1, hx1, e1, hy1⟩ := child _ (mem_edges_l c w hi)
      obtain ⟨S2, hS2, x2, y2, hx2, e2, hy2⟩ := child _ (mem_edges_r c w hi)
      refine ⟨S1 ∪ S2, ?_, c.a w • x1 + c.b w • x2, c.a w • y1 + c.b w • y2,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hx1) (Submodule.smul_mem _ _ hx2), ?_, ?_⟩
      · have := Finset.card_union_le S1 S2
        omega
      · rw [hv.2 w hi, e1, e2]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · intro i hi'
        rw [Finset.mem_union, not_or] at hi'
        simp [hy1 i hi'.1, hy2 i hi'.2]

/-- Valiant's decomposition: a matrix computed by a circuit with a depth labelling below `2^k`
is low rank plus row-sparse. -/
theorem valiant_decomp (c : LinCircuit F n V) (out : Fin m → V) (A : Matrix (Fin m) (Fin n) F)
    (hA : Computes c out A) (k r : ℕ) (hr : r ≤ k) (hd : Lab (edges c) (2 ^ k)) :
    ∃ B C : Matrix (Fin m) (Fin n) F, A = B + C ∧ k * B.rank ≤ r * (2 * size c) ∧
      ∀ o, 2 * {j | C o j ≠ 0}.ncard ≤ 2 ^ (2 ^ (k - r)) := by
  classical
  obtain ⟨val, hv, hout⟩ := hA
  obtain ⟨R, hRE, hRc, g, hg, hgb⟩ := depth_reduction (edges c) k r hr hd
  have key := fun w => span_decomp c val hv R g hg w
  choose S hS x y hx hxy hy using key
  refine ⟨Matrix.of (fun o => x (out o)), Matrix.of (fun o => y (out o)), ?_, ?_, ?_⟩
  · ext o j
    have := congrFun (hout o) j
    rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, ← this, hxy]
    rfl
  · have h1 : (Matrix.of (fun o => x (out o))).rank ≤
        Module.finrank F (Submodule.span F ((fun e : V × V => val e.1) '' (R : Set (V × V)))) := by
      rw [Matrix.rank_eq_finrank_span_row]
      apply Submodule.finrank_mono
      rw [Submodule.span_le]
      rintro _ ⟨o, rfl⟩
      exact hx (out o)
    have h2 : Module.finrank F
        (Submodule.span F ((fun e : V × V => val e.1) '' (R : Set (V × V)))) ≤ R.card := by
      rw [← Finset.coe_image]
      exact (finrank_span_finset_le_card _).trans Finset.card_image_le
    have h3 := edges_card_le c
    calc k * (Matrix.of (fun o => x (out o))).rank ≤ k * R.card :=
          Nat.mul_le_mul_left _ (h1.trans h2)
      _ ≤ r * (edges c).card := hRc
      _ ≤ r * (2 * size c) := Nat.mul_le_mul_left _ h3
  · intro o
    have hsub : {j | Matrix.of (fun o => y (out o)) o j ≠ 0} ⊆ (S (out o) : Set (Fin n)) := by
      intro j hj
      by_contra hn
      exact hj (hy (out o) j hn)
    have h4 : {j | Matrix.of (fun o => y (out o)) o j ≠ 0}.ncard ≤ (S (out o)).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    have h5 := hS (out o)
    have h6 := hgb (out o)
    calc 2 * {j | Matrix.of (fun o => y (out o)) o j ≠ 0}.ncard ≤ 2 * 2 ^ g (out o) := by omega
      _ = 2 ^ (g (out o) + 1) := by ring
      _ ≤ 2 ^ (2 ^ (k - r)) := Nat.pow_le_pow_right (by norm_num) h6

/-! ## Rigidity -/

/-- The number of nonzero entries. -/
noncomputable def nnz (C : Matrix (Fin m) (Fin n) F) : ℕ := {p : Fin m × Fin n | C p.1 p.2 ≠ 0}.ncard

/-- `A` is `(ρ, t)`-rigid: changing at most `t` entries never brings the rank down to `ρ`. -/
def Rigid (A : Matrix (Fin m) (Fin n) F) (ρ t : ℕ) : Prop :=
  ∀ B C : Matrix (Fin m) (Fin n) F, A = B + C → B.rank ≤ ρ → t < nnz C

private theorem wm__gh_jkivilin_990073a1_1 : True := trivial

theorem nnz_le (C : Matrix (Fin m) (Fin n) F) (t : ℕ) (h : ∀ o, {j | C o j ≠ 0}.ncard ≤ t) :
    nnz C ≤ m * t := by
  classical
  have hrow : ∀ o, (univ.filter (fun j => C o j ≠ 0)).card ≤ t := by
    intro o
    have e : ({j | C o j ≠ 0} : Set (Fin n)) = ↑(univ.filter (fun j => C o j ≠ 0)) := by
      ext j; simp
    have := h o
    rwa [e, Set.ncard_coe_finset] at this
  have hsub : {p : Fin m × Fin n | C p.1 p.2 ≠ 0} ⊆
      ↑((univ : Finset (Fin m)).biUnion
        (fun o => (univ.filter (fun j => C o j ≠ 0)).image (fun j => (o, j)))) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨p.1, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩⟩
  have h1 : nnz C ≤ ((univ : Finset (Fin m)).biUnion
        (fun o => (univ.filter (fun j => C o j ≠ 0)).image (fun j => (o, j)))).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have h2 : ∑ o : Fin m, ((univ.filter (fun j => C o j ≠ 0)).image (fun j => (o, j))).card
      ≤ ∑ _o : Fin m, t :=
    Finset.sum_le_sum (fun o _ => Finset.card_image_le.trans (hrow o))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  exact h1.trans (Finset.card_biUnion_le.trans h2)

/-- Valiant's theorem: a circuit with depth labelling below `2^k` for a matrix that is rigid
for rank `2 r s / k` and `m 2^(2^(k-r))` changes has more than `s` gates. -/
theorem valiant (c : LinCircuit F n V) (out : Fin m → V) (A : Matrix (Fin m) (Fin n) F)
    (hA : Computes c out A) (k r s : ℕ) (hk : 0 < k) (hr : r ≤ k) (hd : Lab (edges c) (2 ^ k))
    (hrig : Rigid A (r * (2 * s) / k) (m * 2 ^ (2 ^ (k - r)))) : s < size c := by
  by_contra hs
  obtain ⟨B, C, hABC, hB, hC⟩ := valiant_decomp c out A hA k r hr hd
  have h1 : B.rank ≤ r * (2 * s) / k := by
    rw [Nat.le_div_iff_mul_le hk, mul_comm]
    exact hB.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have h2 := hrig B C hABC h1
  have h3 := nnz_le C (2 ^ (2 ^ (k - r))) (fun o => by have := hC o; omega)
  omega

theorem Rigid.mono {A : Matrix (Fin m) (Fin n) F} {ρ ρ' t t' : ℕ} (h : Rigid A ρ t)
    (hρ : ρ' ≤ ρ) (ht : t' ≤ t) : Rigid A ρ' t' :=
  fun B C hABC hB => lt_of_le_of_lt ht (h B C hABC (hB.trans hρ))

/-- With explicit constants. Write `L = ⌊log₂ n⌋`, `k = ⌊log₂ (d L)⌋ + 1` and
`r = ⌈log₂ (d q)⌉ + 1`. If `A` is rigid for rank `2 r c n / k` and `n 2^(L/q)` changes (at most
`n^(1 + 1/q)`, see `changes_le`), then every circuit for `A` of depth at most `d L` has more
than `c n` gates. The condition `r ≤ k` holds for all large `n`. -/
theorem valiant_explicit (c : LinCircuit F n V) (out : Fin n → V) (A : Matrix (Fin n) (Fin n) F)
    (hA : Computes c out A) (cc d q : ℕ) (hq : 0 < q) (hdL : 0 < d * Nat.log 2 n)
    (hrk : Nat.clog 2 (d * q) + 1 ≤ Nat.log 2 (d * Nat.log 2 n) + 1)
    (hd : Lab (edges c) (d * Nat.log 2 n + 1))
    (hrig : Rigid A (2 * (Nat.clog 2 (d * q) + 1) * (cc * n) / (Nat.log 2 (d * Nat.log 2 n) + 1))
      (n * 2 ^ (Nat.log 2 n / q))) : cc * n < size c := by
  set L := Nat.log 2 n with hL
  set k := Nat.log 2 (d * L) + 1 with hk
  set r := Nat.clog 2 (d * q) + 1 with hr
  have hk1 : d * L < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) _
  have hk2 : 2 ^ (k - 1) ≤ d * L := by
    rw [hk, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self 2 (by omega)
  have hr1 : d * q ≤ 2 ^ (r - 1) := by
    rw [hr, Nat.add_sub_cancel]
    exact Nat.le_pow_clog (by norm_num) _
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right hdL
  have hsplit : 2 ^ (k - r) * 2 ^ (r - 1) = 2 ^ (k - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hD : 2 ^ (k - r) ≤ L / q := by
    rw [Nat.le_div_iff_mul_le hq]
    have h1 : d * (2 ^ (k - r) * q) ≤ d * L := by
      calc d * (2 ^ (k - r) * q) = 2 ^ (k - r) * (d * q) := by ring
        _ ≤ 2 ^ (k - r) * 2 ^ (r - 1) := Nat.mul_le_mul_left _ hr1
        _ = 2 ^ (k - 1) := hsplit
        _ ≤ d * L := hk2
    exact Nat.le_of_mul_le_mul_left h1 hd0
  have hrig' : Rigid A (r * (2 * (cc * n)) / k) (n * 2 ^ (2 ^ (k - r))) := by
    refine hrig.mono (le_of_eq ?_) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hD))
-- github.com/jkivilin/pequalnp-related-findings · valiant-rigidity/lean/Valiant.lean · wm__gh_jkivilin_990073a1_2
    congr 1
    ring
  exact valiant c out A hA k r (cc * n) (by omega) hrk (hd.mono (by omega)) hrig'

/-- The number of changes in `valiant_explicit` is at most `n^(1 + 1/q)`. -/
theorem changes_le (n q : ℕ) (hn : 0 < n) : (n * 2 ^ (Nat.log 2 n / q)) ^ q ≤ n ^ (q + 1) := by
  rw [mul_pow, pow_succ, ← pow_mul]
  apply Nat.mul_le_mul_left
  calc 2 ^ (Nat.log 2 n / q * q) ≤ 2 ^ Nat.log 2 n :=
        Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ _)
    _ ≤ n := Nat.pow_log_le_self 2 (by omega)

end SP54

#print axioms SP54.depth_reduction
#print axioms SP54.lab_iff_paths
#print axioms SP54.valiant_decomp
#print axioms SP54.valiant_explicit
#print axioms SP54.changes_le
#print axioms SP54.eval_unique

#print axioms SP54.valiant
#print axioms SP54.valiant_explicit

-- End of valiant-rigidity/lean/Valiant.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_990073a1
