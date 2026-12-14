import Mathlib
import PEqualNP.Defs.CircuitLowerBounds

/-
  nexp-cards/rungs/e3ff69199c03/sp311/Tseitin.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_3768e9af.
-/

/-!
# A gate list and its gate-by-gate CNF have the same count

For a circuit `C` (hub definition) whose gates read at most two wires, on `r` inputs, `tseitin_count` gives a CNF
on `r + C.size` variables (one per wire), with at most `4 * C.size + 1` clauses of width at most 3, whose
satisfying assignments are in bijection with the accepting inputs of `C`.
-/

namespace SP311

open PEqualNP.CircuitLowerBounds

/-- A clause: literals `(variable, wanted value)`. -/
abbrev Clause := List (ℕ × Bool)

/-- `a` satisfies every clause. -/
def SatN (a : ℕ → Bool) (φ : List Clause) : Prop := ∀ cl ∈ φ, ∃ l ∈ cl, a l.1 = l.2

theorem satN_append (a : ℕ → Bool) (φ ψ : List Clause) : SatN a (φ ++ ψ) ↔ SatN a φ ∧ SatN a ψ := by
  unfold SatN
  constructor
  · intro h
    exact ⟨fun cl hc => h cl (List.mem_append_left _ hc), fun cl hc => h cl (List.mem_append_right _ hc)⟩
  · rintro ⟨h1, h2⟩ cl hc
    rcases List.mem_append.mp hc with h | h
    · exact h1 cl h
    · exact h2 cl h

/-- All Boolean lists of length `k`. -/
def allL : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allL k).flatMap fun t => [false :: t, true :: t]

theorem mem_allL : ∀ (k : ℕ) (t : List Bool), t ∈ allL k ↔ t.length = k := by
  intro k
  induction k with
  | zero => intro t; simp [allL]
  | succ k ih =>
    intro t
    simp only [allL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨s, hs, rfl | rfl⟩ <;> simp [(ih s).mp hs]
    · intro ht
      match t, ht with
      | b :: s, ht =>
        refine ⟨s, (ih s).mpr (by simpa using ht), ?_⟩
        cases b <;> simp

theorem length_allL : ∀ k : ℕ, (allL k).length = 2 ^ k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allL, List.length_flatMap, List.length_cons, List.length_nil]
    simp [ih, pow_succ]

/-- The clause forbidding the values `bs` on the variables `vs`. -/
def forbid (vs : List ℕ) (bs : List Bool) : Clause := vs.zip (bs.map (!·))

theorem sat_forbid (a : ℕ → Bool) : ∀ (vs : List ℕ) (bs : List Bool), vs.length = bs.length →
    ((∃ l ∈ forbid vs bs, a l.1 = l.2) ↔ vs.map a ≠ bs) := by
  intro vs
  induction vs with
  | nil => intro bs h; cases bs <;> simp_all [forbid]
  | cons v vs ih =>
    intro bs h
    match bs, h with
    | b :: bs, h =>
      have h' : vs.length = bs.length := by simpa using h
      have := ih bs h'
      simp only [forbid, List.map_cons, List.zip_cons_cons, List.mem_cons, exists_eq_or_imp] at this ⊢
      rw [this]
      constructor
      · rintro (h1 | h1)
        · intro h2
          have : a v = b := by simpa using congrArg List.head? h2
          rw [this] at h1
          cases b <;> simp at h1
        · intro h2
          exact h1 (by simpa using congrArg List.tail h2)
      · intro h1
        by_cases hv : a v = b
        · right
          intro h2
          exact h1 (by rw [hv, h2])
        · left
          cases hb : b <;> cases ha : a v <;> simp_all

/-- Values for the wires a gate reads: `none` is a wire that does not exist yet (reads `false`). -/
def fill : List (Option ℕ) → List Bool → List Bool
  | [], _ => []
  | none :: s, bs => false :: fill s bs
  | some _ :: s, b :: bs => b :: fill s bs
  | some _ :: s, [] => false :: fill s []

theorem fill_spec (a : ℕ → Bool) : ∀ s : List (Option ℕ),
    fill s ((s.filterMap id).map a) = s.map fun o => o.elim false a := by
  intro s
  induction s with
  | nil => rfl
  | cons o s ih =>
    cases o with
    | none => simpa [fill] using ih
    | some i => simpa [fill] using ih

/-- The wires a gate at position `off` reads. -/
def srcs (off : ℕ) (g : Gate) : List (Option ℕ) := g.inputs.map fun i => if i < off then some i else none

/-- One step of `Circuit.wires`. -/
def wstep (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem pre_getD (a : ℕ → Bool) (off i : ℕ) :
    ((List.range off).map a).getD i false = (if i < off then some i else none).elim false a := by
  by_cases h : i < off
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, if_pos h]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), if_neg h]
    rfl

theorem gate_val (a : ℕ → Bool) (off : ℕ) (g : Gate) :
    (g.inputs.map fun i => ((List.range off).map a).getD i false) = (srcs off g).map fun o => o.elim false a := by
  unfold srcs
  rw [List.map_map]
  exact List.map_congr_left fun i _ => pre_getD a off i

/-- The clauses of the gate at position `off`. -/
def gateClauses (off : ℕ) (g : Gate) : List Clause :=
  (allL ((srcs off g).filterMap id).length).map fun t =>
    forbid (off :: (srcs off g).filterMap id) ((!(g.op.eval (fill (srcs off g) t))) :: t)

theorem sat_gate (a : ℕ → Bool) (off : ℕ) (g : Gate) :
    SatN a (gateClauses off g) ↔
      a off = g.op.eval (g.inputs.map fun i => ((List.range off).map a).getD i false) := by
  rw [gate_val, ← fill_spec]
  unfold SatN gateClauses
  constructor
  · intro h
    have h1 := h _ (List.mem_map.mpr ⟨((srcs off g).filterMap id).map a, (mem_allL _ _).mpr (by simp), rfl⟩)
    rw [sat_forbid a _ _ (by simp)] at h1
    by_contra hne
    apply h1
    simp only [List.map_cons]
    congr 1
    cases h2 : a off <;> cases h3 : g.op.eval (fill (srcs off g) (((srcs off g).filterMap id).map a)) <;> simp_all
  · intro h cl hcl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hcl
    rw [sat_forbid a _ _ (by simp [(mem_allL _ _).mp ht])]
    intro heq
    simp only [List.map_cons, List.cons.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    rw [← h2, ← h] at h1
    cases h3 : a off <;> rw [h3] at h1 <;> exact absurd h1 (by decide)

/-- The clauses of a gate list starting at position `off`. -/
def cls : List Gate → ℕ → List Clause
  | [], _ => []
  | g :: gs, off => gateClauses off g ++ cls gs (off + 1)

theorem wstep_length (w : List Bool) (g : Gate) : (wstep w g).length = w.length + 1 := by
  unfold wstep; rw [List.length_append]; rfl

theorem wstep_getD (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (wstep w g).getD i false = w.getD i false := by
  unfold wstep
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wstep_last (w : List Bool) (g : Gate) :
    (wstep w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  unfold wstep
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

theorem foldl_getD : ∀ (gs : List Gate) (L : List Bool) (i : ℕ), i < L.length →
    (gs.foldl wstep L).getD i false = L.getD i false := by
  intro gs
  induction gs with
  | nil => intro L i _; rfl
  | cons g gs ih =>
    intro L i hi
    rw [List.foldl_cons, ih _ i (by rw [wstep_length]; omega), wstep_getD _ _ _ hi]

theorem foldl_length : ∀ (gs : List Gate) (L : List Bool), (gs.foldl wstep L).length = L.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih => intro L; rw [List.foldl_cons, ih, wstep_length, List.length_cons]; omega

theorem range_map_succ (a : ℕ → Bool) (off : ℕ) : (List.range (off + 1)).map a = (List.range off).map a ++ [a off] := by
  rw [List.range_succ, List.map_append]; rfl

theorem sat_cls (a : ℕ → Bool) : ∀ (gs : List Gate) (off : ℕ),
    SatN a (cls gs off) ↔ gs.foldl wstep ((List.range off).map a) = (List.range (off + gs.length)).map a := by
  intro gs
  induction gs with
  | nil => intro off; simp [cls, SatN]
  | cons g gs ih =>
    intro off
    rw [cls, satN_append, sat_gate, ih, List.foldl_cons, List.length_cons]
    have hlen : off + (gs.length + 1) = off + 1 + gs.length := by omega
    rw [hlen]
    constructor
    · rintro ⟨h1, h2⟩
      have : wstep ((List.range off).map a) g = (List.range (off + 1)).map a := by
        rw [range_map_succ, wstep, ← h1]
      rw [this]; exact h2
    · intro h
      have hv : a off = g.op.eval (g.inputs.map fun i => ((List.range off).map a).getD i false) := by
        have h3 : (List.foldl wstep (wstep ((List.range off).map a) g) gs).getD off false =
            ((List.range (off + 1 + gs.length)).map a).getD off false := by rw [h]
        have hl : ((List.range off).map a).length = off := by simp
        rw [foldl_getD _ _ off (by rw [wstep_length, hl]; omega)] at h3
        have h4 := wstep_last ((List.range off).map a) g
        rw [hl] at h4
        rw [h4, pre_getD, if_pos (by omega)] at h3
        exact h3.symm
      refine ⟨hv, ?_⟩
      have : wstep ((List.range off).map a) g = (List.range (off + 1)).map a := by
        rw [range_map_succ, wstep, ← hv]
      rw [← this]; exact h

/-! ### Sizes -/

theorem srcs_filter_length (off : ℕ) (g : Gate) : ((srcs off g).filterMap id).length ≤ g.inputs.length := by
  refine (List.length_filterMap_le _ _).trans ?_
  simp [srcs]

theorem srcs_mem (off : ℕ) (g : Gate) (v : ℕ) (hv : v ∈ (srcs off g).filterMap id) : v < off := by
  obtain ⟨o, ho, hov⟩ := List.mem_filterMap.mp hv
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ho
  by_cases h : i < off
  · simp [h] at hov; omega
  · simp [h] at hov

theorem gateClauses_length (off : ℕ) (g : Gate) (hg : g.inputs.length ≤ 2) : (gateClauses off g).length ≤ 4 := by
  unfold gateClauses
  rw [List.length_map, length_allL]
  have := srcs_filter_length off g
  calc 2 ^ ((srcs off g).filterMap id).length ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4 := by norm_num

theorem gateClauses_shape (off : ℕ) (g : Gate) (hg : g.inputs.length ≤ 2) :
    ∀ cl ∈ gateClauses off g, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < off + 1 := by
  intro cl hcl
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hcl
  have h1 := srcs_filter_length off g
  refine ⟨?_, ?_⟩
  · unfold forbid
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/e3ff69199c03/sp311/Tseitin.lean · wm__gh_jkivilin_3768e9af_1
    rw [List.length_zip, List.length_cons]
    omega
  · intro l hl
    have hmem : l.1 ∈ off :: (srcs off g).filterMap id := by
      unfold forbid at hl
      exact (List.of_mem_zip hl).1
    rcases List.mem_cons.mp hmem with h | h
    · omega
    · have := srcs_mem off g _ h; omega

private theorem wm__gh_jkivilin_3768e9af_1 : True := trivial

theorem cls_length : ∀ (gs : List Gate) (off : ℕ), (∀ g ∈ gs, g.inputs.length ≤ 2) →
    (cls gs off).length ≤ 4 * gs.length := by
  intro gs
  induction gs with
  | nil => intro off _; simp [cls]
  | cons g gs ih =>
    intro off h
    have h1 := gateClauses_length off g (h g (List.mem_cons_self ..))
    have h2 := ih (off + 1) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    simp only [cls, List.length_append, List.length_cons]
    omega

theorem cls_shape : ∀ (gs : List Gate) (off : ℕ), (∀ g ∈ gs, g.inputs.length ≤ 2) →
    ∀ cl ∈ cls gs off, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < off + gs.length := by
  intro gs
  induction gs with
  | nil => intro off _ cl hcl; simp [cls] at hcl
  | cons g gs ih =>
    intro off h cl hcl
    rcases List.mem_append.mp hcl with h1 | h1
    · obtain ⟨a1, a2⟩ := gateClauses_shape off g (h g (List.mem_cons_self ..)) cl h1
      exact ⟨a1, fun l hl => by have := a2 l hl; simp only [List.length_cons]; omega⟩
    · obtain ⟨a1, a2⟩ := ih (off + 1) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) cl h1
      exact ⟨a1, fun l hl => by have := a2 l hl; simp only [List.length_cons]; omega⟩

/-! ### The whole formula -/

/-- The output clause. -/
def outClause (N out : ℕ) : Clause := if out < N then [(out, true)] else []

theorem sat_out (a : ℕ → Bool) (N out : ℕ) :
    SatN a [outClause N out] ↔ ((List.range N).map a).getD out false = true := by
  unfold SatN outClause
  rw [pre_getD]
  by_cases h : out < N <;> simp [h]

/-- One tautology per variable, so that every variable occurs. -/
def tauts (N : ℕ) : List Clause := (List.range N).map fun v => [(v, true), (v, false)]

theorem sat_tauts (a : ℕ → Bool) (N : ℕ) : SatN a (tauts N) := by
  intro cl hcl
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hcl
  cases h : a v
  · exact ⟨(v, false), by simp, h⟩
  · exact ⟨(v, true), by simp, h⟩

/-- The formula of a circuit on `r` inputs. -/
def formula (C : Circuit) (r : ℕ) : List Clause :=
  (cls C.gates r ++ [outClause (r + C.size) C.output] ++ tauts (r + C.size)).dedup

/-- An assignment on `Fin N` as a function on the naturals. -/
def ext {N : ℕ} (a : Fin N → Bool) : ℕ → Bool := fun i => if h : i < N then a ⟨i, h⟩ else false

theorem ext_range {N : ℕ} (a : Fin N → Bool) : (List.range N).map (ext a) = List.ofFn a := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < N := by simpa using h1
    simp [ext, hi]

theorem ext_range_pre {r g : ℕ} (a : Fin (r + g) → Bool) :
    (List.range r).map (ext a) = List.ofFn fun i : Fin r => a (Fin.castAdd g i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < r := by simpa using h1
    have hi' : i < r + g := by omega
    simp [ext, hi']

theorem sat_formula (C : Circuit) (r : ℕ) (a : Fin (r + C.size) → Bool) :
    SatN (ext a) (formula C r) ↔
      C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = List.ofFn a ∧
      C.eval (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = true := by
  have hd : SatN (ext a) (formula C r) ↔
      SatN (ext a) (cls C.gates r ++ [outClause (r + C.size) C.output] ++ tauts (r + C.size)) := by
    unfold SatN formula
    simp only [List.mem_dedup]
  rw [hd, satN_append, satN_append, sat_cls, sat_out, ext_range_pre]
  have hsz : r + C.gates.length = r + C.size := rfl
  rw [hsz, ext_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    refine ⟨h1, ?_⟩
    unfold Circuit.eval
    rw [show C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = List.ofFn a from h1]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, sat_tauts _ _⟩
    unfold Circuit.eval at h2
    rw [h1] at h2
    exact h2

/-- **Count identity.** -/
theorem tseitin_count (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) :
    ∃ φ : List (List (ℕ × Bool)), φ.Nodup ∧ φ.length ≤ 4 * C.size + 1 + (r + C.size) ∧
      (∀ cl ∈ φ, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < r + C.size) ∧
      (∀ v < r + C.size, ∃ cl ∈ φ, ∃ l ∈ cl, l.1 = v) ∧
      Fintype.card {a : Fin (r + C.size) → Bool //
          ∀ cl ∈ φ, ∃ l ∈ cl, ∃ h : l.1 < r + C.size, a ⟨l.1, h⟩ = l.2} =
        Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} := by
  classical
  have hshape : ∀ cl ∈ formula C r, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < r + C.size := by
    intro cl hcl
    unfold formula at hcl
    rw [List.mem_dedup, List.mem_append, List.mem_append] at hcl
    rcases hcl with (h | h) | h
    · exact cls_shape C.gates r hC cl h
    · have : cl = outClause (r + C.size) C.output := by simpa using h
      rw [this]
      unfold outClause
      split_ifs with ho
      · exact ⟨by simp, fun l hl => by have : l = (C.output, true) := by simpa using hl
                                       rw [this]; exact ho⟩
      · exact ⟨by simp, fun l hl => by simp at hl⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      refine ⟨by simp, fun l hl => ?_⟩
      have hv' := List.mem_range.mp hv
      have : l = (v, true) ∨ l = (v, false) := by simpa using hl
      rcases this with rfl | rfl <;> exact hv'
  refine ⟨formula C r, List.nodup_dedup _, ?_, hshape, ?_, ?_⟩
  · unfold formula
    refine (List.dedup_sublist _).length_le.trans ?_
    have := cls_length C.gates r hC
    simp only [List.length_append, List.length_cons, List.length_nil, tauts, List.length_map,
      List.length_range]
    have hs : C.gates.length = C.size := rfl
    omega
  · intro v hv
    refine ⟨[(v, true), (v, false)], ?_, (v, true), by simp, rfl⟩
    unfold formula
    rw [List.mem_dedup]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
  · have hsat : ∀ a : Fin (r + C.size) → Bool,
        (∀ cl ∈ formula C r, ∃ l ∈ cl, ∃ h : l.1 < r + C.size, a ⟨l.1, h⟩ = l.2) ↔
          SatN (ext a) (formula C r) := by
      intro a
      unfold SatN
      refine forall₂_congr fun cl hcl => ?_
      constructor
      · rintro ⟨l, hl, h, he⟩
        exact ⟨l, hl, by simp [ext, h, he]⟩
      · rintro ⟨l, hl, he⟩
        have h := (hshape cl hcl).2 l hl
        exact ⟨l, hl, h, by simpa [ext, h] using he⟩
    refine Fintype.card_congr (Equiv.symm (Equiv.ofBijective
      (fun x : {x : Fin r → Bool // C.eval (List.ofFn x) = true} =>
        (⟨fun i => (C.wires (List.ofFn x.1)).getD i.val false, ?_⟩ :
          {a : Fin (r + C.size) → Bool //
            ∀ cl ∈ formula C r, ∃ l ∈ cl, ∃ h : l.1 < r + C.size, a ⟨l.1, h⟩ = l.2})) ⟨?_, ?_⟩))
    · -- the wire assignment satisfies the formula
      refine (hsat (fun i : Fin (r + C.size) => (C.wires (List.ofFn x.1)).getD i.val false)).mpr ?_
      rw [sat_formula]
      have hpre : (fun i : Fin r => (C.wires (List.ofFn x.1)).getD (Fin.castAdd C.size i).val false) = x.1 := by
        funext i
        show (C.gates.foldl wstep (List.ofFn x.1)).getD i.val false = x.1 i
        rw [foldl_getD _ _ _ (by simp)]
        simp [List.getD_eq_getElem?_getD]
      rw [hpre]
      refine ⟨?_, x.2⟩
      apply List.ext_getElem
      · show (C.gates.foldl wstep (List.ofFn x.1)).length = _
        rw [foldl_length]; simp; rfl
      · intro i h1 h2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    · -- injective
      intro x x' hxx
      have h := congrArg Subtype.val hxx
      apply Subtype.ext
      funext i
      have hi := congrFun h (Fin.castAdd C.size i)
      have e : ∀ y : Fin r → Bool, (C.wires (List.ofFn y)).getD (Fin.castAdd C.size i).val false = y i := by
        intro y
        show (C.gates.foldl wstep (List.ofFn y)).getD i.val false = y i
        rw [foldl_getD _ _ _ (by simp)]
        simp [List.getD_eq_getElem?_getD]
      simp only at hi
      rw [e x.1, e x'.1] at hi
      exact hi
    · -- surjective
      rintro ⟨a, ha⟩
      obtain ⟨h1, h2⟩ := (sat_formula C r a).mp ((hsat a).mp ha)
      refine ⟨⟨fun i : Fin r => a (Fin.castAdd C.size i), h2⟩, ?_⟩
      apply Subtype.ext
      funext i
      show (C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i))).getD i.val false = a i
      rw [h1]
      simp [List.getD_eq_getElem?_getD]

end SP311

#print axioms SP311.sat_cls
#print axioms SP311.tseitin_count

-- End of nexp-cards/rungs/e3ff69199c03/sp311/Tseitin.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_3768e9af
