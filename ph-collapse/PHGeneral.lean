import Mathlib
import PEqualNP.Defs.TimeAlt
import PEqualNP.Outside.L_lib_25639

/-
  ph-collapse/PHGeneral.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_97cbf3e3.
-/

/-!
# The collapse of the polynomial hierarchy, on the house machines

On the Words calculus of the merged `PEqualNP.Outside.L_lib_25639`: an arbitrary
polynomial-time relation on pairs can be fed by two computed words (`bRel`), an arbitrary
language in P by one (`bApp`), and a Boolean function computed from a pair is a
polynomial-time relation (`relOfB`). With these the three closure facts of the collapse below are
proved (`close0`, `close1`, `close2`), and so `collapse`: if P = NP then every `SigmaP k` is
contained in P.
-/

namespace SP74

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library

/-- A Boolean function computable from its input word decides a language in P. -/
theorem inP {f : Word → Bool} (h : B id f) : ({x | f x = true} : Language Bool) ∈ P := by
  obtain ⟨g, ⟨c⟩, hc⟩ := h
  have e (x : Word) : g x = [f x] := hc x
  refine ⟨f, fun _ => Iff.rfl, ⟨⟨c.toTM2ComputableAux, c.time, fun x => ?_⟩⟩⟩
  have := c.outputsFun x
  rw [e x] at this
  exact this

private noncomputable def tagD (_ : Unit) (s : Bool ⊕ Bool) : Unit × Option Bool × Option Bool :=
  ((), some s.isLeft, some (Sum.elim id id s))
private noncomputable def tag (l : List (Bool ⊕ Bool)) : Word := l.flatMap fun s => [s.isLeft, Sum.elim id id s]
private theorem tag_run (l : List (Bool ⊕ Bool)) : tag l = fstRun2 tagD (fun _ => none) () l := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [tag, fstRun2, tagD] at ih ⊢; exact ih
private theorem tagTime : ComputableInPolyTime encodePair id (fun p => tag (encodePair p)) :=
  fst2_polyTime _ _ _ tagD (fun _ => none) () fun _ => tag_run _

private noncomputable def pickD (k : Bool) (q : Option Bool) (b : Bool) : Option Bool × Option Bool :=
  match q with
  | none => (some b, none)
  | some t => (none, if t = k then some b else none)
private theorem pick_tag (k : Bool) (l : List (Bool ⊕ Bool)) : fstRun (pickD k) (fun _ => none) none (tag l) =
    l.filterMap fun s => if s.isLeft = k then some (Sum.elim id id s) else none := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have : tag (s :: l) = s.isLeft :: Sum.elim id id s :: tag l := rfl
    rw [this, List.filterMap_cons]
    by_cases h : s.isLeft = k <;> simp [fstRun, pickD, h, ih]
private noncomputable def pick (k : Bool) (w : Word) : Word := fstRun (pickD k) (fun _ => none) none w
private theorem pickTime (k : Bool) : WordTime (pick k) := fst_polyTime _ _ _ (pickD k) (fun _ => none) none fun _ => rfl
private theorem pick_pair (p : Word × Word) : pick true (tag (encodePair p)) = p.1 ∧ pick false (tag (encodePair p)) = p.2 := by
  obtain ⟨x, w⟩ := p
  simp only [pick, pick_tag, encodePair, List.filterMap_append, List.filterMap_map]
  constructor <;> simp [Function.comp_def]

/-- The pair encoding of the project's NP, as a word that the calculus reads with `pFst` and `pSnd`. -/
theorem pairTime : ComputableInPolyTime encodePair id (fun p : Word × Word => pairB p.1 p.2) := by
  have h := cpt_comp tagTime (cpt_pairB2 (pickTime true) (pickTime false))
  have e (p : Word × Word) : pairB (pick true (tag (encodePair p))) (pick false (tag (encodePair p))) = pairB p.1 p.2 := by
    rw [(pick_pair p).1, (pick_pair p).2]
  rwa [funext e] at h

/-- How a pair (input, witness) is given to the calculus. -/
noncomputable def ePair (p : Word × Word) : Word := pairB p.1 p.2
theorem pFst : W ePair Prod.fst := ⟨_, cpt_unpairB1, fun p => congrArg Prod.fst (unpairB_pairB p.1 p.2)⟩
theorem pSnd : W ePair Prod.snd := ⟨_, cpt_unpairB2, fun p => congrArg Prod.snd (unpairB_pairB p.1 p.2)⟩

/-- A verifier computable from input and witness, with witnesses of polynomial length, gives a language in NP. -/
theorem inNP {R : Word × Word → Bool} (h : B ePair R) (p : Polynomial ℕ) :
    ({x | ∃ w : Word, w.length ≤ p.eval x.length ∧ R (x, w) = true} : Language Bool) ∈ NP := by
  obtain ⟨g, hg, hc⟩ := h
  obtain ⟨c⟩ := cpt_comp pairTime hg
  refine ⟨{y | R y = true}, p, ⟨R, fun _ => Iff.rfl, ⟨⟨c.toTM2ComputableAux, c.time, fun y => ?_⟩⟩⟩, fun _ => Iff.rfl⟩
  have := c.outputsFun y
  have e : g (pairB y.1 y.2) = [R y] := hc y
  rw [e] at this
  exact this


/-! ## Feeding arbitrary machines -/

/-- A machine for a Boolean function, read as a machine for the one-letter word. -/
theorem toWord {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (h : ComputableInPolyTime ea Computability.encodeBool f) :
    ComputableInPolyTime ea (fun w : List Bool => w) (fun a => [f a]) := by
  obtain ⟨c⟩ := h
  exact ⟨⟨c.toTM2ComputableAux, c.time, fun a => c.outputsFun a⟩⟩

variable {α : Type} {e : α → Word}

/-- A polynomial-time relation on pairs, applied to two computed words. -/
theorem bRel {r : Word × Word → Bool}
    (hR : ComputableInPolyTime encodePair Computability.encodeBool r) {f g : α → Word}
    (hf : W e f) (hg : W e g) : B e (fun x => r (f x, g x)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨fun s => [r (u s, v s)], cpt_comp (cpt_pair hu hv) (toWord hR),
    fun x => by
      show [r (u (e x), v (e x))] = [r (f x, g x)]
      rw [eu, ev]⟩

/-- A polynomial-time language, applied to a computed word. -/
theorem bApp {h : Word → Bool}
    (hh : ComputableInPolyTime (fun w : List Bool => w) Computability.encodeBool h)
    {f : α → Word} (hf : W e f) : B e (fun x => h (f x)) :=
  wOne hf (toWord hh)

/-- A polynomial of the length of a computed word. -/
theorem nPoly (p : Polynomial ℕ) {f : α → Word} (hf : W e f) :
    N e (fun x => p.eval (f x).length) :=
  wOne hf (polynomialTime p)

/-- A Boolean function computed from a pair is a polynomial-time relation. -/
theorem relOfB (S : Set (Word × Word)) (χ : Word × Word → Bool) (hS : ∀ q, q ∈ S ↔ χ q = true)
    (h : B ePair χ) : DecidableInPolyTime encodePair S := by
  obtain ⟨g, hg, hc⟩ := h
  obtain ⟨c⟩ := cpt_comp pairTime hg
  refine ⟨χ, hS, ⟨⟨c.toTM2ComputableAux, c.time, fun y => ?_⟩⟩⟩
  have := c.outputsFun y
  have e : g (pairB y.1 y.2) = [χ y] := hc y
  rw [e] at this
  exact this

/-! ## The hierarchy -/

/-- The `k`-th level, in the house form. -/
def SigmaP (k : ℕ) : Set (Language Bool) :=
  {L | ∃ (R : Set (List Bool × List Bool)) (p : Polynomial ℕ), DecidableInPolyTime encodePair R ∧
    ∀ x : List Bool, x ∈ L ↔ Alt k (p.eval x.length) (fun w => (x, w) ∈ R)}

/-- Keep the first `s` bits of each of `k` blocks of length `s'`. -/
def shrink : ℕ → ℕ → ℕ → List Bool → List Bool
  | 0, _, _, _ => []
  | k + 1, s, s', w => (w.take s').take s ++ shrink k s s' (w.drop s')

theorem shrink_append (k s s' : ℕ) (y w : List Bool) (hy : y.length = s') :
    shrink (k + 1) s s' (y ++ w) = y.take s ++ shrink k s s' w := by
  simp only [shrink]
  rw [List.take_left' hy, List.drop_left' hy]

/-- Blocks may be padded: `k` blocks of length `s` against `k` blocks of length `s' ≥ s` of which
only the first `s` bits are read. -/
theorem alt_pad (s s' : ℕ) (h : s ≤ s') : ∀ (k : ℕ) (P : List Bool → Prop),
    Alt k s' (fun w => P (shrink k s s' w)) ↔ Alt k s P := by
  intro k
  induction k with
  | zero => intro P; rfl
  | succ k ih =>
    intro P
    simp only [Alt]
    constructor
    · rintro ⟨y', hy', hn⟩
      refine ⟨y'.take s, by rw [List.length_take, hy']; omega, fun ha => hn ?_⟩
      have := (ih (fun w => ¬ P (y'.take s ++ w))).mpr ha
      refine (iff_of_eq ?_).mp this
      congr 1
      funext w
      rw [shrink_append k s s' y' w hy']
    · rintro ⟨y, hy, hn⟩
      refine ⟨y ++ List.replicate (s' - s) false, by simp [hy]; omega, fun ha => hn ?_⟩
      have e : ∀ w, shrink (k + 1) s s' ((y ++ List.replicate (s' - s) false) ++ w)
          = y ++ shrink k s s' w := by
        intro w
        rw [shrink_append k s s' _ w (by simp [hy]; omega), List.take_left' hy]
      have h2 : Alt k s' (fun w => ¬ P (y ++ shrink k s s' w)) := by
        refine (iff_of_eq ?_).mp ha
        congr 1
        funext w
        rw [e w]
      exact (ih (fun w => ¬ P (y ++ w))).mp h2

theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i))


theorem wShrink (k : ℕ) : ∀ {w : α → Word} {s s' : α → ℕ}, W e w → N e s → N e s' →
    W e (fun x => shrink k (s x) (s' x) (w x)) := by
  induction k with
  | zero => intro w s s' _ _ _; exact wK []
  | succ k ih =>
    intro w s s' hw hs hs'
    exact wApp (wTake hs (wTake hs' hw)) (ih (wDrop hs' hw) hs hs')

theorem length_le_pair (x y : Word) : x.length ≤ (pairB x y).length := by
  rw [pairB_length]
  omega

/-- Closure fact 0: fixing the second component to the empty word. -/
theorem close0 (R : Set (List Bool × List Bool)) (hR : DecidableInPolyTime encodePair R) :
    ({x | (x, []) ∈ R} : Language Bool) ∈ P := by
  obtain ⟨r, hr, hc⟩ := hR
  have h := inP (f := fun x : Word => r (x, [])) (bRel hc wId (wK []))
  have e : ({x | (x, []) ∈ R} : Language Bool) = {x | r (x, []) = true} := by
    ext x
    exact hr (x, [])
  rw [e]
  exact h

/-- Closure fact 1: unpair the input, shorten the padded blocks, prepend, and complement. -/
theorem close1 (R : Set (List Bool × List Bool)) (p : Polynomial ℕ) (k : ℕ)
    (hR : DecidableInPolyTime encodePair R) :
    DecidableInPolyTime encodePair
      {q : List Bool × List Bool | ((unpairB q.1).1, (unpairB q.1).2
        ++ shrink k (p.eval (unpairB q.1).1.length) (p.eval q.1.length) q.2) ∉ R} := by
  obtain ⟨r, hr, hc⟩ := hR
  refine relOfB _ (fun q => !r ((unpairB q.1).1, (unpairB q.1).2
      ++ shrink k (p.eval (unpairB q.1).1.length) (p.eval q.1.length) q.2)) (fun q => ?_) ?_
  · show ¬ _ ∈ R ↔ _
    rw [hr]
    simp
  · exact bNot (bRel hc (wFst pFst)
      (wApp (wSnd pFst) (wShrink k pSnd (nPoly p (wFst pFst)) (nPoly p pFst))))

/-- Closure fact 2: a language in P as a verifier on pairs, with the witness length checked. -/
theorem close2 (L : Language Bool) (p : Polynomial ℕ) (hL : L ∈ P) :
    DecidableInPolyTime encodePair
      {q : List Bool × List Bool | q.2.length = p.eval q.1.length ∧ pairB q.1 q.2 ∉ L} := by
  obtain ⟨h, hh, hc⟩ := hL
  refine relOfB _ (fun q => decide (q.2.length = p.eval q.1.length) && !h (pairB q.1 q.2))
    (fun q => ?_) ?_
  · have := hh (pairB q.1 q.2)
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : h (pairB q.1 q.2) = false := by
        cases hv : h (pairB q.1 q.2) with
        | false => rfl
        | true => exact absurd (this.mpr hv) h2
      simp [h1, h3]
    · intro hχ
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hχ
      exact ⟨hχ.1, fun hm => by rw [this.mp hm] at hχ; exact absurd hχ.2 (by simp)⟩
  · exact bAnd (nEq (wLen pSnd) (nPoly p pFst)) (bNot (bApp hc (wPair pFst pSnd)))

/-- If P = NP, every level of the polynomial hierarchy is in P. -/
theorem collapse (hPNP : P = NP) :
    ∀ k, SigmaP k ⊆ P := by
  intro k
  induction k with
  | zero =>
    rintro L ⟨R, p, hR, hL⟩
    have := close0 R hR
    have e : L = {x | (x, []) ∈ R} := by
      ext x
      exact hL x
    rw [e]
    exact this
-- github.com/jkivilin/pequalnp-related-findings · ph-collapse/PHGeneral.lean · wm__gh_jkivilin_97cbf3e3_1
  | succ k ih =>
    rintro L ⟨R, p, hR, hL⟩
    set L' : Language Bool := {z | Alt k (p.eval z.length)
      (fun w => ((unpairB z).1, (unpairB z).2
        ++ shrink k (p.eval (unpairB z).1.length) (p.eval z.length) w) ∉ R)} with hL'
    have hL'P : L' ∈ P := ih ⟨_, p, close1 R p k hR, fun z => Iff.rfl⟩
    have hV := close2 L' p hL'P
    rw [hPNP]
    refine ⟨_, p, hV, fun x => ?_⟩
    rw [hL x]
    simp only [Alt]
    constructor
    · rintro ⟨y, hy, hn⟩
      refine ⟨y, by omega, hy, fun hz => hn ?_⟩
      have hz' : Alt k (p.eval (pairB x y).length)
          (fun w => (x, y ++ shrink k (p.eval x.length) (p.eval (pairB x y).length) w) ∉ R) := by
        have hz2 : Alt k (p.eval (pairB x y).length)
            (fun w => ((unpairB (pairB x y)).1, (unpairB (pairB x y)).2
              ++ shrink k (p.eval (unpairB (pairB x y)).1.length) (p.eval (pairB x y).length) w) ∉ R) := hz
        rw [unpairB_pairB] at hz2
        exact hz2
      exact (alt_pad (p.eval x.length) (p.eval (pairB x y).length)
        (eval_mono p (length_le_pair x y)) k (fun w => (x, y ++ w) ∉ R)).mp hz'
    · rintro ⟨y, _, hy, hn⟩
      refine ⟨y, hy, fun ha => hn ?_⟩
      have := (alt_pad (p.eval x.length) (p.eval (pairB x y).length)
        (eval_mono p (length_le_pair x y)) k (fun w => (x, y ++ w) ∉ R)).mpr ha
      show Alt k (p.eval (pairB x y).length)
        (fun w => ((unpairB (pairB x y)).1, (unpairB (pairB x y)).2
          ++ shrink k (p.eval (unpairB (pairB x y)).1.length) (p.eval (pairB x y).length) w) ∉ R)
      rw [unpairB_pairB]
      exact this

/-! ## The general collapse -/

/-- The complements of the `k`-th level. -/
def PiP (k : ℕ) : Set (Language Bool) := {L | Lᶜ ∈ SigmaP k}

/-- A last block that is not read changes nothing. -/
theorem alt_dummy (s : ℕ) : ∀ (k : ℕ) (P : List Bool → Prop),
    Alt (k + 1) s (fun W => P (W.take (k * s))) ↔ Alt k s P := by
  intro k
  induction k with
  | zero =>
    intro P
    simp only [Alt]
    constructor
    · rintro ⟨y, _, h⟩
      simpa using h
    · intro h
      exact ⟨List.replicate s false, by simp, by simpa using h⟩
  | succ k ih =>
    intro P
    show (∃ y : List Bool, y.length = s ∧
        ¬ Alt (k + 1) s (fun w => ¬ P ((y ++ w).take ((k + 1) * s)))) ↔
      (∃ y : List Bool, y.length = s ∧ ¬ Alt k s (fun w => ¬ P (y ++ w)))
    refine exists_congr (fun y => and_congr_right (fun hy => not_congr ?_))
    have e : (fun w : List Bool => ¬ P ((y ++ w).take ((k + 1) * s)))
        = (fun W : List Bool => (fun w => ¬ P (y ++ w)) (W.take (k * s))) := by
      funext w
      have h1 : (k + 1) * s = y.length + k * s := by rw [hy]; ring
      rw [h1, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    rw [e]
    exact ih (fun w => ¬ P (y ++ w))

/-- Each level is contained in the next. -/
theorem sigma_mono (k : ℕ) : SigmaP k ⊆ SigmaP (k + 1) := by
  rintro L ⟨R, p, hR, hL⟩
  obtain ⟨r, hr, hc⟩ := hR
  refine ⟨{q | (q.1, q.2.take (k * p.eval q.1.length)) ∈ R}, p,
    relOfB _ (fun q => r (q.1, q.2.take (k * p.eval q.1.length))) (fun q => hr _)
      (bRel hc pFst (wTake (nMul (nK k) (nPoly p pFst)) pSnd)), fun x => ?_⟩
  rw [hL x]
  exact (alt_dummy (p.eval x.length) k (fun w => (x, w) ∈ R)).symm

/-- One level down: the language of the pairs (input, first block). -/
theorem level_down (k : ℕ) (R : Set (List Bool × List Bool)) (p : Polynomial ℕ)
    (hR : DecidableInPolyTime encodePair R) (L : Language Bool)
    (hL : ∀ x : List Bool, x ∈ L ↔ Alt (k + 1) (p.eval x.length) (fun w => (x, w) ∈ R)) :
    ∃ L' : Language Bool, L' ∈ SigmaP k ∧
      ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length = p.eval x.length ∧ pairB x y ∉ L' := by
  refine ⟨{z | Alt k (p.eval z.length)
      (fun w => ((unpairB z).1, (unpairB z).2
        ++ shrink k (p.eval (unpairB z).1.length) (p.eval z.length) w) ∉ R)},
    ⟨_, p, close1 R p k hR, fun z => Iff.rfl⟩, fun x => ?_⟩
  rw [hL x]
  simp only [Alt]
  constructor
  · rintro ⟨y, hy, hn⟩
    refine ⟨y, hy, fun hz => hn ?_⟩
    have hz2 : Alt k (p.eval (pairB x y).length)
        (fun w => ((unpairB (pairB x y)).1, (unpairB (pairB x y)).2
          ++ shrink k (p.eval (unpairB (pairB x y)).1.length) (p.eval (pairB x y).length) w) ∉ R) := hz
    rw [unpairB_pairB] at hz2
    exact (alt_pad (p.eval x.length) (p.eval (pairB x y).length)
      (eval_mono p (length_le_pair x y)) k (fun w => (x, y ++ w) ∉ R)).mp hz2
  · rintro ⟨y, hy, hn⟩
    refine ⟨y, hy, fun ha => hn ?_⟩
    have := (alt_pad (p.eval x.length) (p.eval (pairB x y).length)
      (eval_mono p (length_le_pair x y)) k (fun w => (x, y ++ w) ∉ R)).mpr ha
    show Alt k (p.eval (pairB x y).length)
      (fun w => ((unpairB (pairB x y)).1, (unpairB (pairB x y)).2
        ++ shrink k (p.eval (unpairB (pairB x y)).1.length) (p.eval (pairB x y).length) w) ∉ R)
    rw [unpairB_pairB]
    exact this

/-- The block length of the merged relation. -/
noncomputable def tt (p p2 : Polynomial ℕ) (x : List Bool) : ℕ :=
  p2.eval (pairB x (List.replicate (p.eval x.length) true)).length

private theorem wm__gh_jkivilin_97cbf3e3_1 : True := trivial

theorem tt_eq (p p2 : Polynomial ℕ) (x y : List Bool) (hy : y.length = p.eval x.length) :
    p2.eval (pairB x y).length = tt p p2 x := by
  unfold tt
  rw [pairB_length, pairB_length, hy, List.length_replicate]

theorem three_parts (a t : ℕ) (y y1 w : List Bool) (hy : y.length = a) (hy1 : y1.length = t) :
    ((y ++ y1) ++ w).take a = y ∧ (((y ++ y1) ++ w).drop a).take t = y1 ∧
      ((y ++ y1) ++ w).drop (a + t) = w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_left' hy]
  · rw [List.append_assoc, List.drop_left' hy, List.take_left' hy1]
  · exact List.drop_left' (by simp [hy, hy1])

/-- If a level equals its complements, the next level is contained in it. -/
theorem sigma_step (k : ℕ) (h : SigmaP (k + 1) = PiP (k + 1)) :
    SigmaP (k + 2) ⊆ SigmaP (k + 1) := by
  rintro L ⟨R, p, hR, hL⟩
  obtain ⟨L', hL'S, hdown⟩ := level_down (k + 1) R p hR L hL
  have hc : L'ᶜ ∈ SigmaP (k + 1) := by
    rw [h]
    show L'ᶜᶜ ∈ SigmaP (k + 1)
    rw [compl_compl]
    exact hL'S
  obtain ⟨R2, p2, hR2, hL2⟩ := hc
  obtain ⟨r2, hr2, hc2⟩ := hR2
  have ha : N ePair (fun q : Word × Word => p.eval q.1.length) := nPoly p pFst
  have ht : N ePair (fun q : Word × Word => tt p p2 q.1) :=
    nPoly p2 (wPair pFst (wRepeat ha true))
  refine ⟨{q | (pairB q.1 (q.2.take (p.eval q.1.length)),
      (q.2.drop (p.eval q.1.length)).take (tt p p2 q.1)
        ++ shrink k (tt p p2 q.1) (p.eval q.1.length + tt p p2 q.1)
          (q.2.drop (p.eval q.1.length + tt p p2 q.1))) ∈ R2},
    p + p2.comp (Polynomial.C 2 * Polynomial.X + p + 1),
    relOfB _ (fun q => r2 (pairB q.1 (q.2.take (p.eval q.1.length)),
      (q.2.drop (p.eval q.1.length)).take (tt p p2 q.1)
        ++ shrink k (tt p p2 q.1) (p.eval q.1.length + tt p p2 q.1)
          (q.2.drop (p.eval q.1.length + tt p p2 q.1)))) (fun q => hr2 _)
      (bRel hc2 (wPair pFst (wTake ha pSnd))
        (wApp (wTake ht (wDrop ha pSnd))
          (wShrink k (wDrop (nAdd ha ht) pSnd) ht (nAdd ha ht)))), fun x => ?_⟩
  have hS : (p + p2.comp (Polynomial.C 2 * Polynomial.X + p + 1)).eval x.length
      = p.eval x.length + tt p p2 x := by
    unfold tt
    rw [pairB_length, List.length_replicate]
    simp [Polynomial.eval_comp]
  rw [hdown x, hS]
  generalize ha' : p.eval x.length = a
  generalize ht' : tt p p2 x = t
  have keyR : ∀ (y y1 w' : List Bool), y.length = a → y1.length = t →
      (((x, (y ++ y1) ++ w') ∈ {q : List Bool × List Bool |
        (pairB q.1 (q.2.take (p.eval q.1.length)),
          (q.2.drop (p.eval q.1.length)).take (tt p p2 q.1)
            ++ shrink k (tt p p2 q.1) (p.eval q.1.length + tt p p2 q.1)
              (q.2.drop (p.eval q.1.length + tt p p2 q.1))) ∈ R2}) ↔
        (pairB x y, y1 ++ shrink k t (a + t) w') ∈ R2) := by
    intro y y1 w' hy hy1
    obtain ⟨e1, e2, e3⟩ := three_parts a t y y1 w' hy hy1
    show (pairB x (((y ++ y1) ++ w').take (p.eval x.length)),
        ((((y ++ y1) ++ w').drop (p.eval x.length)).take (tt p p2 x))
          ++ shrink k (tt p p2 x) (p.eval x.length + tt p p2 x)
            (((y ++ y1) ++ w').drop (p.eval x.length + tt p p2 x))) ∈ R2 ↔ _
    rw [ha', ht', e1, e2, e3]
  have inner : ∀ y : List Bool, y.length = a →
      (pairB x y ∉ L' ↔ ∃ y1 : List Bool, y1.length = t ∧
        ¬ Alt k t (fun w => ¬ (pairB x y, y1 ++ w) ∈ R2)) := by
    intro y hy
    have h1 : pairB x y ∉ L' ↔ pairB x y ∈ L'ᶜ := Iff.rfl
    rw [h1, hL2 (pairB x y), tt_eq p p2 x y (by rw [hy, ha']), ht']
    simp only [Alt]
  simp only [Alt]
  constructor
  · rintro ⟨y, hy, hn⟩
    obtain ⟨y1, hy1, hn1⟩ := (inner y hy).mp hn
    refine ⟨y ++ y1, by simp [hy, hy1], fun hA => hn1 ?_⟩
    have hA' : Alt k (a + t) (fun w' => ¬ (pairB x y, y1 ++ shrink k t (a + t) w') ∈ R2) := by
      refine (iff_of_eq ?_).mp hA
      congr 1
      funext w'
      exact propext (not_congr (keyR y y1 w' hy hy1))
    exact (alt_pad t (a + t) (by omega) k (fun w => ¬ (pairB x y, y1 ++ w) ∈ R2)).mp hA'
  · rintro ⟨Y, hY, hnY⟩
    have hy : (Y.take a).length = a := by rw [List.length_take, hY]; omega
    have hy1 : (Y.drop a).length = t := by rw [List.length_drop, hY]; omega
    refine ⟨Y.take a, hy, (inner _ hy).mpr ⟨Y.drop a, hy1, fun hA => hnY ?_⟩⟩
    have hA' := (alt_pad t (a + t) (by omega) k
      (fun w => ¬ (pairB x (Y.take a), Y.drop a ++ w) ∈ R2)).mpr hA
    refine (iff_of_eq ?_).mp hA'
    congr 1
    funext w'
    have := keyR (Y.take a) (Y.drop a) w' hy hy1
    rw [List.take_append_drop] at this
    exact propext (not_congr this.symm)

theorem pi_of_sigma_eq {j k : ℕ} (h : SigmaP j = SigmaP k) : PiP j = PiP k := by
  ext L
  show Lᶜ ∈ SigmaP j ↔ Lᶜ ∈ SigmaP k
  rw [h]

/-- The collapse: if a level `k ≥ 1` equals its complements, every higher level equals it. -/
theorem collapse_general (k : ℕ) (h : SigmaP (k + 1) = PiP (k + 1)) :
    ∀ j, k + 1 ≤ j → SigmaP j = SigmaP (k + 1) := by
  have main : ∀ d, SigmaP (k + 1 + d) = SigmaP (k + 1) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have hpi : SigmaP (k + d + 1) = PiP (k + d + 1) := by
        have e : k + 1 + d = k + d + 1 := by omega
        rw [e] at ih
        rw [ih, pi_of_sigma_eq ih]
        exact h
      have h1 := sigma_step (k + d) hpi
      have h2 := sigma_mono (k + d + 1)
      have e1 : k + 1 + (d + 1) = k + d + 2 := by omega
      have e2 : k + 1 + d = k + d + 1 := by omega
      rw [e1]
      rw [e2] at ih
      rw [← ih]
      exact Set.Subset.antisymm h1 h2
  intro j hj
  obtain ⟨d, rfl⟩ : ∃ d, j = k + 1 + d := ⟨j - (k + 1), by omega⟩
  exact main d

theorem sigma_mono_le {j j' : ℕ} (h : j ≤ j') : SigmaP j ⊆ SigmaP j' := by
  induction h with
  | refl => exact Set.Subset.refl _
  | step _ ih => exact ih.trans (sigma_mono _)

/-- The polynomial hierarchy: the union of the levels. -/
def PH : Set (Language Bool) := {L | ∃ j, L ∈ SigmaP j}

/-- If a level `k ≥ 1` equals its complements, the hierarchy is that level. -/
theorem ph_collapse (k : ℕ) (h : SigmaP (k + 1) = PiP (k + 1)) : PH = SigmaP (k + 1) := by
  ext L
  constructor
  · rintro ⟨j, hj⟩
    rcases Nat.le_total j (k + 1) with hle | hle
    · exact sigma_mono_le hle hj
    · rw [← collapse_general k h j hle]
-- github.com/jkivilin/pequalnp-related-findings · ph-collapse/PHGeneral.lean · wm__gh_jkivilin_97cbf3e3_2
      exact hj
  · intro hL
    exact ⟨k + 1, hL⟩

end SP74

#print axioms SP74.collapse_general
#print axioms SP74.ph_collapse

#print axioms SP74.collapse
#print axioms SP74.ph_collapse

-- End of ph-collapse/PHGeneral.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_97cbf3e3
