import SP271.Pairing
import SP271.Transducer
import PEqualNP.Defs.CircuitLowerBounds

/-
  machine-kit/SP271/Within.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_35d182a9.
-/

/-!
# Per-input time: composition, parallel decisions, bridges

`CW ea eb f T` is `ComputableWithin` of `PEqualNP.Defs.CircuitLowerBounds` with arbitrary finite alphabets: one
machine that on each `a` halts with the code of `f a` within `T a` steps. Over `Bool` it is `ComputableWithin`
itself (`cw_iff`). Composition and the linear-time base machines are stated with their exact step counts, and
`cw_par` runs two deciders on the same input and combines the answers with any Boolean operation.
-/

namespace SP271

open Turing PEqualNP.Library SP271.Machines PEqualNP.CircuitLowerBounds

/-- Computed by one machine within `T a` steps on each input `a`. -/
def CW {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) (T : α → ℕ) : Prop :=
  ∃ c : TM2ComputableAux αΓ βΓ,
    ∀ a, Nonempty (TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (f a)).map c.outputAlphabet.invFun)) (T a))

theorem cw_iff {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) (T : α → ℕ) :
    CW ea eb f T ↔ ComputableWithin ea eb f T := Iff.rfl

section
variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ} {T T' T1 : α → ℕ} {T2 : β → ℕ}

theorem CW.mono (h : CW ea eb f T) (hT : ∀ a, T a ≤ T' a) : CW ea eb f T' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun a => ?_⟩
  obtain ⟨r⟩ := hc a
  exact ⟨⟨⟨r.steps, r.evals_in_steps⟩, r.steps_le_m.trans (hT a)⟩⟩

/-- From a run of a concrete machine whose alphabets are the given ones. -/
theorem CW.of_tm (tm : FinTM2) {α β : Type} (ea : α → List (tm.Γ tm.k₀))
    (eb : β → List (tm.Γ tm.k₁)) (f : α → β) (T : α → ℕ)
    (h : ∀ a, ∃ n, n ≤ T a ∧ (flip bind (TM2.step tm.m))^[n] (some (initList tm (ea a))) =
      some (haltList tm (eb (f a)))) : CW ea eb f T := by
  refine ⟨⟨tm, Equiv.refl _, Equiv.refl _⟩, fun a => ?_⟩
  obtain ⟨n, hn, hr⟩ := h a
  have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l := fun γ l => by simp
  exact ⟨⟨⟨n, (congrArg (fun l => (flip bind (TM2.step tm.m))^[n] (some (initList tm l)))
    (hm _ (ea a))).trans (hr.trans (congrArg (fun l => some (haltList tm l))
      (hm _ (eb (f a))).symm))⟩, hn⟩⟩

/-- Composition: the first machine, a transfer linear in the middle code, the second machine. -/
theorem CW.comp (h1 : CW ea eb f T1) (h2 : CW eb ec g T2) :
    CW ea ec (fun a => g (f a)) (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a)) := by
  classical
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x => c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (c2.tm.Γ c2.tm.k₀) :=
    if h : Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (c2.tm.Γ c2.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  have key : ∀ a, ∃ n, n ≤ T1 a + (2 * (eb (f a)).length + 2) + T2 (f a) ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (Machines.comp c1.tm c2.tm φ d)
            (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (Machines.comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
    intro a
    obtain ⟨r1⟩ := hc1 a
    obtain ⟨r2⟩ := hc2 (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)) := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2' : (flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
      rw [hφ]; exact r2.evals_in_steps
    obtain ⟨n, hn, -, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2'
    refine ⟨n, hn.trans ?_, hrun⟩
    have b1 := r1.steps_le_m
    have b2 := r2.steps_le_m
    simp only [List.length_map]
    omega
  exact ⟨⟨Machines.comp c1.tm c2.tm φ d, c1.inputAlphabet, c2.outputAlphabet⟩, fun a =>
    ⟨⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
      (Classical.choose_spec (key a)).1⟩⟩⟩

/-- A letter-by-letter partial map, in `2 |input| + 2` steps. -/
theorem CW.filterMap [Fintype αΓ] (φ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ) : CW ea eb f (fun a => 2 * (ea a).length + 2) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : d = none → ∀ x, φ x = none := by
    intro hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  refine CW.of_tm (fm φ d) ea eb f _ (fun a => ⟨_, ?_, by rw [h a]; exact fm_run φ d hd (ea a)⟩)
  omega

/-- Two letter-by-letter partial maps, one output after the other, in `4 |input| + 4` steps. -/
theorem CW.twoPass [Fintype αΓ] (φ₁ φ₂ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ₁ ++ (ea a).filterMap φ₂) :
    CW ea eb f (fun a => 4 * (ea a).length + 4) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ φ : αΓ → Option βΓ, d = none → ∀ x, φ x = none := by
    intro φ hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  refine CW.of_tm (tp φ₁ φ₂ d) ea eb f _
    (fun a => ⟨_, ?_, by rw [h a]; exact tp_run φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)⟩)
  omega

/-- A finite-state transducer writing up to two letters per step, in `2 |input| + 3` steps. -/
theorem CW.fst2 {Q : Type} [Fintype αΓ] [Fintype Q] (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin : Q → Option βΓ) (q₀ : Q) (h : ∀ a, eb (f a) = fstRun2 δ fin q₀ (ea a)) :
    CW ea eb f (fun a => 2 * (ea a).length + 3) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ _ : βΓ, d ≠ none := by
    intro y
    have hn : Nonempty βΓ := ⟨y⟩
    simp [d, hn]
  refine CW.of_tm (trM δ fin q₀ d) ea eb f _
    (fun a => ⟨_, ?_, by rw [h a]; exact trM_run δ fin q₀ d hd (ea a)⟩)
  omega

end

/-- Acting on the first component of a pair, the second carried along. -/
theorem CW.first {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T : α → ℕ} (ew : γ → List Bool) (h : CW ea eb f T) :
    CW (fun q : α × γ => encodePair (ea q.1, ew q.2))
      (fun r : β × γ => encodePair (eb r.1, ew r.2)) (fun q => (f q.1, q.2))
      (fun q => T q.1 + 2 * (ea q.1).length + 2 * (ew q.2).length +
        2 * (eb (f q.1)).length + 5) := by
  obtain ⟨c, hc⟩ := h
  refine CW.of_tm (firstM c.tm c.inputAlphabet.invFun c.outputAlphabet) _ _ _ _ (fun q => ?_)
  obtain ⟨r⟩ := hc q.1
  obtain ⟨n, hn, hr⟩ := first_run c.inputAlphabet.invFun c.outputAlphabet (ea q.1) (ew q.2)
    (List.map c.outputAlphabet.invFun (eb (f q.1))) r.steps r.evals_in_steps
  have hmap : (List.map c.outputAlphabet.invFun (eb (f q.1))).map c.outputAlphabet = eb (f q.1) := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (eb (f q.1))]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  rw [hmap] at hr
  refine ⟨n, ?_, hr⟩
  have := r.steps_le_m
  simp only [List.length_map] at hn
  omega

/-! ## Two deciders on one input -/

theorem fm_inl_some {A B : Type} (l : List A) :
    l.filterMap (fun b => some (Sum.inl (β := B) b)) = l.map Sum.inl := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem fm_inr_some {A B : Type} (l : List B) :
    l.filterMap (fun b => some (Sum.inr (α := A) b)) = l.map Sum.inr := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Duplicating the input. -/
theorem cw_dup {α : Type} (ea : α → List Bool) :
    CW ea (fun p : α × α => encodePair (ea p.1, ea p.2)) (fun a => (a, a))
      (fun a => 4 * (ea a).length + 4) :=
  CW.twoPass (fun b => some (Sum.inl b)) (fun b => some (Sum.inr b))
    (fun a => by simp [encodePair, fm_inl_some, fm_inr_some])

/-- Swapping the components of a pair. -/
theorem cw_swap {β γ : Type} (eb : β → List Bool) (ew : γ → List Bool) :
    CW (fun p : β × γ => encodePair (eb p.1, ew p.2))
      (fun p : γ × β => encodePair (ew p.1, eb p.2)) (fun p => (p.2, p.1))
      (fun p => 4 * ((eb p.1).length + (ew p.2).length) + 4) := by
  have h := CW.twoPass (ea := fun p : β × γ => encodePair (eb p.1, ew p.2))
    (eb := fun p : γ × β => encodePair (ew p.1, eb p.2)) (f := fun p => (p.2, p.1))
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some (Sum.inl b)) s)
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some (Sum.inr b)) (fun _ => none) s)
    (fun p => by
      simp only [encodePair, List.filterMap_append, List.filterMap_map]
      have e1 : ∀ l : List Bool, l.filterMap ((fun s : Bool ⊕ Bool =>
          Sum.elim (fun _ => none) (fun b => some (Sum.inl (β := Bool) b)) s) ∘ Sum.inl) = [] := by
        intro l; induction l <;> simp_all
      have e2 : ∀ l : List Bool, l.filterMap ((fun s : Bool ⊕ Bool =>
          Sum.elim (fun _ => none) (fun b => some (Sum.inl (β := Bool) b)) s) ∘ Sum.inr) =
          l.map Sum.inl := by
        intro l; induction l <;> simp_all
      have e3 : ∀ l : List Bool, l.filterMap ((fun s : Bool ⊕ Bool =>
          Sum.elim (fun b => some (Sum.inr (α := Bool) b)) (fun _ => none) s) ∘ Sum.inl) =
          l.map Sum.inr := by
        intro l; induction l <;> simp_all
      have e4 : ∀ l : List Bool, l.filterMap ((fun s : Bool ⊕ Bool =>
          Sum.elim (fun b => some (Sum.inr (α := Bool) b)) (fun _ => none) s) ∘ Sum.inr) = [] := by
        intro l; induction l <;> simp_all
      rw [e1, e2, e3, e4]
      simp)
  exact h.mono (fun p => by simp [encodePair])

/-- Combining two answer bits. -/
theorem cw_combine (op : Bool → Bool → Bool) :
    CW (fun p : Bool × Bool => encodePair (Computability.encodeBool p.1, Computability.encodeBool p.2))
      Computability.encodeBool (fun p => op p.2 p.1) (fun _ => 7) := by
  have h := CW.fst2 (ea := fun p : Bool × Bool =>
      encodePair (Computability.encodeBool p.1, Computability.encodeBool p.2))
    (eb := Computability.encodeBool) (f := fun p => op p.2 p.1) (Q := Option Bool)
    (fun q s => match s with
      | Sum.inl b => (some b, none, none)
      | Sum.inr b => (q, some (op b (q.getD false)), none))
    (fun _ => none) none
    (fun p => by
      obtain ⟨a, b⟩ := p
      rfl)
  exact h.mono (fun p => by simp [encodePair, Computability.encodeBool])

/-- **Two deciders on the same input, any Boolean combination of the answers.** -/
theorem cw_par {α : Type} {ea : α → List Bool} {f1 f2 : α → Bool} {T1 T2 : α → ℕ}
    (h1 : CW ea Computability.encodeBool f1 T1) (h2 : CW ea Computability.encodeBool f2 T2)
    (op : Bool → Bool → Bool) :
    CW ea Computability.encodeBool (fun a => op (f1 a) (f2 a))
      (fun a => T1 a + T2 a + 22 * (ea a).length + 51) := by
  have h := ((((cw_dup ea).comp (h1.first ea)).comp (cw_swap Computability.encodeBool ea)).comp
    (h2.first Computability.encodeBool)).comp (cw_combine op)
  refine h.mono (fun a => ?_)
  simp [encodePair, Computability.encodeBool]
  omega

/-! ## The house notions -/

theorem dec_iff {α : Type} (ea : α → List Bool) (S : Set α) (T : α → ℕ) :
    DecidableWithin ea S T ↔ ∃ fb : α → Bool, (∀ a, a ∈ S ↔ fb a = true) ∧
      CW ea Computability.encodeBool fb T := by
  constructor
  · rintro ⟨fb, c, h1, h2⟩
    exact ⟨fb, h1, c, h2⟩
  · rintro ⟨fb, h1, c, h2⟩
    exact ⟨fb, c, h1, h2⟩
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/SP271/Within.lean · wm__gh_jkivilin_35d182a9_1

/-- Composition for `ComputableWithin`. -/
theorem within_comp {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool)
    (ec : γ → List Bool) (f : α → β) (g : β → γ) (T1 : α → ℕ) (T2 : β → ℕ)
    (h1 : ComputableWithin ea eb f T1) (h2 : ComputableWithin eb ec g T2) :
    ComputableWithin ea ec (fun a => g (f a))
      (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a)) :=
  CW.comp h1 h2

/-- A computation followed by a decision. -/
theorem within_dec {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (S : Set β) (T1 : α → ℕ) (T2 : β → ℕ) (h1 : ComputableWithin ea eb f T1)
    (h2 : DecidableWithin eb S T2) :
    DecidableWithin ea {a | f a ∈ S}
      (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a)) := by
  obtain ⟨fb, hfb, hc⟩ := (dec_iff eb S T2).mp h2
  exact (dec_iff ea _ _).mpr ⟨fun a => fb (f a), fun a => hfb (f a), CW.comp h1 hc⟩

private theorem wm__gh_jkivilin_35d182a9_1 : True := trivial

theorem within_mono {α : Type} (ea : α → List Bool) (S : Set α) (T T' : α → ℕ)
    (h : DecidableWithin ea S T) (hT : ∀ a, T a ≤ T' a) : DecidableWithin ea S T' := by
  obtain ⟨fb, hfb, hc⟩ := (dec_iff ea S T).mp h
  exact (dec_iff ea S T').mpr ⟨fb, hfb, hc.mono hT⟩

/-- Intersection, with the two times added and a linear overhead. -/
theorem within_inter {α : Type} (ea : α → List Bool) (S1 S2 : Set α) (T1 T2 : α → ℕ)
    (h1 : DecidableWithin ea S1 T1) (h2 : DecidableWithin ea S2 T2) :
    DecidableWithin ea (S1 ∩ S2) (fun a => T1 a + T2 a + 22 * (ea a).length + 51) := by
  obtain ⟨f1, hf1, c1⟩ := (dec_iff ea S1 T1).mp h1
  obtain ⟨f2, hf2, c2⟩ := (dec_iff ea S2 T2).mp h2
  refine (dec_iff ea _ _).mpr ⟨fun a => f1 a && f2 a, fun a => ?_, cw_par c1 c2 (· && ·)⟩
  simp [Set.mem_inter_iff, hf1 a, hf2 a]

/-- Union. -/
theorem within_union {α : Type} (ea : α → List Bool) (S1 S2 : Set α) (T1 T2 : α → ℕ)
    (h1 : DecidableWithin ea S1 T1) (h2 : DecidableWithin ea S2 T2) :
    DecidableWithin ea (S1 ∪ S2) (fun a => T1 a + T2 a + 22 * (ea a).length + 51) := by
  obtain ⟨f1, hf1, c1⟩ := (dec_iff ea S1 T1).mp h1
  obtain ⟨f2, hf2, c2⟩ := (dec_iff ea S2 T2).mp h2
  refine (dec_iff ea _ _).mpr ⟨fun a => f1 a || f2 a, fun a => ?_, cw_par c1 c2 (· || ·)⟩
  simp [Set.mem_union, hf1 a, hf2 a]

/-- Any Boolean combination of two decided sets. -/
theorem within_bool {α : Type} (ea : α → List Bool) (S1 S2 : Set α) (T1 T2 : α → ℕ)
    (h1 : DecidableWithin ea S1 T1) (h2 : DecidableWithin ea S2 T2) (P : Prop → Prop → Prop)
    (op : Bool → Bool → Bool) (hop : ∀ a b : Bool, P (a = true) (b = true) ↔ op a b = true) :
    DecidableWithin ea {a | P (a ∈ S1) (a ∈ S2)}
      (fun a => T1 a + T2 a + 22 * (ea a).length + 51) := by
  obtain ⟨f1, hf1, c1⟩ := (dec_iff ea S1 T1).mp h1
  obtain ⟨f2, hf2, c2⟩ := (dec_iff ea S2 T2).mp h2
  refine (dec_iff ea _ _).mpr ⟨fun a => op (f1 a) (f2 a), fun a => ?_, cw_par c1 c2 op⟩
  show P (a ∈ S1) (a ∈ S2) ↔ _
  rw [← hop, propext (hf1 a), propext (hf2 a)]

/-- Complement, eight steps more. -/
theorem within_compl {α : Type} (ea : α → List Bool) (S : Set α) (T : α → ℕ)
    (h : DecidableWithin ea S T) : DecidableWithin ea Sᶜ (fun a => T a + 8) := by
  obtain ⟨f, hf, c⟩ := (dec_iff ea S T).mp h
  have hn : CW Computability.encodeBool Computability.encodeBool (fun b : Bool => !b)
      (fun b => 2 * (Computability.encodeBool b).length + 2) :=
    CW.filterMap (fun b => some (!b)) (fun b => rfl)
  refine (dec_iff ea _ _).mpr ⟨fun a => !f a, fun a => ?_, (c.comp hn).mono (fun a => ?_)⟩
  · simp [hf a]
  · simp [Computability.encodeBool]

/-! ## Bridges to the length-based notions of `Defs.Base` -/

/-- Polynomial time is a per-input bound that is a polynomial of the code length. -/
theorem cw_poly_iff {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    (∃ p : Polynomial ℕ, CW ea eb f (fun a => p.eval (ea a).length)) ↔
      ComputableInPolyTime ea eb f := by
  constructor
  · rintro ⟨p, c, hc⟩
    exact ⟨⟨c, p, fun a => Classical.choice (hc a)⟩⟩
  · rintro ⟨c⟩
    exact ⟨c.time, ⟨c.tm, c.inputAlphabet, c.outputAlphabet⟩, fun a => ⟨c.outputsFun a⟩⟩

/-- A time bound in the code length is a per-input bound. -/
theorem cw_time_iff {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β)
    (t : ℕ → ℕ) : CW ea eb f (fun a => t (ea a).length) ↔ ComputableInTime ea eb f t := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨⟨c, t, fun a => Classical.choice (hc a)⟩, fun _ => le_rfl⟩
  · rintro ⟨c, hc⟩
    exact ⟨⟨c.tm, c.inputAlphabet, c.outputAlphabet⟩, fun a =>
      ⟨⟨⟨(c.outputsFun a).steps, (c.outputsFun a).evals_in_steps⟩,
        (c.outputsFun a).steps_le_m.trans (hc _)⟩⟩⟩

/-- `DecidableWithin` with a polynomial of the code length is `DecidableInPolyTime`. -/
theorem decWithin_poly_iff {α : Type} (ea : α → List Bool) (S : Set α) :
    (∃ p : Polynomial ℕ, DecidableWithin ea S (fun a => p.eval (ea a).length)) ↔
      DecidableInPolyTime ea S := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨f, hf, c⟩ := (dec_iff ea S _).mp h
    exact ⟨f, hf, (cw_poly_iff ea _ f).mp ⟨p, c⟩⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨p, c⟩ := (cw_poly_iff ea _ f).mpr h
    exact ⟨p, (dec_iff ea S _).mpr ⟨f, hf, c⟩⟩

/-- `DecidableWithin` with a function of the code length is `DecidableInTime`. -/
theorem decWithin_time_iff {α : Type} (ea : α → List Bool) (S : Set α) (t : ℕ → ℕ) :
    DecidableWithin ea S (fun a => t (ea a).length) ↔ DecidableInTime ea S t := by
  constructor
  · intro h
    obtain ⟨f, hf, c⟩ := (dec_iff ea S _).mp h
    exact ⟨f, hf, (cw_time_iff ea _ f t).mp c⟩
  · rintro ⟨f, hf, h⟩
    exact (dec_iff ea S _).mpr ⟨f, hf, (cw_time_iff ea _ f t).mpr h⟩

end SP271

#print axioms SP271.cw_par
#print axioms SP271.within_bool
#print axioms SP271.within_compl
#print axioms SP271.decWithin_poly_iff
#print axioms SP271.decWithin_time_iff
#print axioms SP271.CW.first

-- End of machine-kit/SP271/Within.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_35d182a9
