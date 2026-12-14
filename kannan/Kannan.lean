import Mathlib
import PEqualNP.Defs.TimeAlt
import PEqualNP.Outside.L_lib_25639
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.MetaComplexity.Helpers.LgpB.LgpInP

/-
  kannan/Kannan.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_95e2528c.
-/

/-!
# Kannan: for every k a language in SigmaP 4 ∩ PiP 4, and one in SigmaP 2, outside SIZE(c n^k + c)

On the house classes (`SIZE`, `PPoly` of `Defs/CircuitLowerBounds`; `SigmaP`, `PiP` in the
verifier form of `Defs/TimeAlt`). The first part of the file is
../ph-collapse/KarpLipton.lean (polynomial-time relations, the collapse lemma, Karp-Lipton); the Kannan part starts at
`alt_congr`. The hard language at length `n` is the first table, in lexicographic order, that
no short circuit code computes, read at an index computed from the input.
-/

namespace SP72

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
-- github.com/jkivilin/pequalnp-related-findings · kannan/Kannan.lean · wm__gh_jkivilin_95e2528c_1
    exact this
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
-- github.com/jkivilin/pequalnp-related-findings · kannan/Kannan.lean · wm__gh_jkivilin_95e2528c_2
    · rw [← collapse_general k h j hle]
      exact hj
  · intro hL
    exact ⟨k + 1, hL⟩

/-! ## Circuits with short codes -/

open PEqualNP.CircuitLowerBounds (Circuit Gate GateOp encodeNat encodeList)
open PEqualNP.MetaComplexity (FanInTwo encodeGate encodeGateOp encodeLgp)
open PEqualNP.MetaComplexity.LgpB.LgpInP (evq evq_encode cpt_evq)

/-- Wire indices cut at `M`. -/
def clampG (M : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (fun i => min i M)⟩
def clampC (M : ℕ) (C : Circuit) : Circuit := ⟨C.gates.map (clampG M), min C.output M⟩

theorem getD_min (w : List Bool) (M i : ℕ) (h : w.length ≤ M) :
    w.getD (min i M) false = w.getD i false := by
  rcases Nat.le_total i M with hi | hi
  · rw [Nat.min_eq_left hi]
  · rw [Nat.min_eq_right hi, List.getD_eq_default _ _ h, List.getD_eq_default _ _ (h.trans hi)]

theorem fold_length (gs : List Gate) : ∀ w : List Bool,
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length
      = w.length + gs.length := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    rw [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_cons,
      List.length_nil]
    omega

theorem fold_clamp (M : ℕ) (gs : List Gate) : ∀ w : List Bool, w.length + gs.length ≤ M →
    (gs.map (clampG M)).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
      = gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hw
    rw [List.length_cons] at hw
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have e : (clampG M g).inputs.map (fun i => w.getD i false)
        = g.inputs.map (fun i => w.getD i false) := by
      show (g.inputs.map (fun i => min i M)).map (fun i => w.getD i false) = _
      rw [List.map_map]
      exact List.map_congr_left (fun i _ => getD_min w M i (by omega))
    rw [e]
    exact ih _ (by rw [List.length_append, List.length_cons, List.length_nil]; omega)

theorem clamp_eval (M : ℕ) (C : Circuit) (x : List Bool) (h : x.length + C.gates.length ≤ M) :
    (clampC M C).eval x = C.eval x := by
  show ((C.gates.map (clampG M)).foldl _ x).getD (min C.output M) false = _
  rw [fold_clamp M C.gates x h]
  exact getD_min _ M C.output (by rw [fold_length]; exact h)

theorem flat_len (l : List Bool) : (l.flatMap fun b => [true, b]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons,
      List.length_cons, List.length_nil]
    omega

theorem encNat_len (m : ℕ) : (encodeNat m).length ≤ 2 * m + 1 := by
  unfold encodeNat
  rw [List.length_append, flat_len, Nat.size_eq_bits_len, List.length_cons, List.length_nil]
  have : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

theorem encList_len {α : Type} (e : α → List Bool) (K : ℕ) (l : List α)
    (h : ∀ a ∈ l, (e a).length ≤ K) : (encodeList e l).length ≤ l.length * (K + 1) + 1 := by
  unfold encodeList
  rw [List.length_append, List.length_cons, List.length_nil]
  have : (l.flatMap fun a => true :: e a).length ≤ l.length * (K + 1) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, List.length_cons, Nat.add_mul]
      have h1 := h a List.mem_cons_self
      have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      omega
  omega

theorem encGate_len (M : ℕ) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hl : g.inputs.length ≤ 2) (hi : ∀ i ∈ g.inputs, i ≤ M) :
    (encodeGate g).length ≤ 4 * M + 7 := by
  unfold encodeGate
  rw [List.length_append]
  have h1 : (encodeGateOp g.op).length = 2 := by
    rcases hop with h | h | h <;> rw [h] <;> rfl
  have h2 := encList_len encodeNat (2 * M + 1) g.inputs (fun i hi' => by
    have := encNat_len i
    have := hi i hi'
    omega)
  have h3 : g.inputs.length * (2 * M + 1 + 1) ≤ 2 * (2 * M + 1 + 1) := Nat.mul_le_mul_right _ hl
  omega

/-- The length bound of the code of a circuit with `S` gates on `N` inputs. -/
def cb (N S : ℕ) : ℕ := S * (4 * (N + S) + 8) + 2 * (N + S) + 3

/-- A fan-in-two circuit with at most `S` gates has a code of length at most `cb N S` that the
evaluator runs correctly on inputs of length `N`. -/
theorem code_exists (C : Circuit) (hfan : FanInTwo C) (N S : ℕ) (hS : C.size ≤ S) :
    ∃ c : List Bool, c.length ≤ cb N S ∧ ∀ t : List Bool, t.length = N → evq (c, t) = C.eval t := by
  have hS' : C.gates.length ≤ S := hS
  have hfan' : FanInTwo (clampC (N + S) C) := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    refine ⟨(hfan g0 hg0).1, ?_⟩
    show (g0.inputs.map _).length ≤ 2
    rw [List.length_map]
    exact (hfan g0 hg0).2
  refine ⟨encodeLgp (0, clampC (N + S) C), ?_, fun t ht => ?_⟩
  · have hg : ∀ g ∈ (clampC (N + S) C).gates, (encodeGate g).length ≤ 4 * (N + S) + 7 := by
      intro g hg
      refine encGate_len (N + S) g (hfan' g hg).1 (hfan' g hg).2 ?_
      obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
      intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact Nat.min_le_right _ _
    have h1 := encList_len encodeGate (4 * (N + S) + 7) _ hg
    have h2 := encNat_len (clampC (N + S) C).output
    have h3 : (clampC (N + S) C).output ≤ N + S := Nat.min_le_right _ _
    have h4 : (clampC (N + S) C).gates.length = C.gates.length := List.length_map _
    have h5 : C.gates.length * (4 * (N + S) + 7 + 1) ≤ S * (4 * (N + S) + 7 + 1) :=
      Nat.mul_le_mul_right _ hS'
    rw [h4] at h1
    show (List.replicate 0 true ++ false :: (encodeList encodeGate (clampC (N + S) C).gates
      ++ encodeNat (clampC (N + S) C).output)).length ≤ cb N S
    rw [List.length_append, List.length_cons, List.length_append, List.length_replicate]
    unfold cb
    generalize (encodeList encodeGate (clampC (N + S) C).gates).length = A at h1 ⊢
    generalize (encodeNat (clampC (N + S) C).output).length = Bn at h2 ⊢
    generalize C.gates.length * (4 * (N + S) + 7 + 1) = P1 at h1 h5
    have e : S * (4 * (N + S) + 7 + 1) = S * (4 * (N + S) + 8) := rfl
    rw [e] at h5
    generalize S * (4 * (N + S) + 8) = P2 at h5 ⊢
    omega
  · rw [evq_encode 0 _ hfan' t]
    exact clamp_eval (N + S) C t (by omega)

/-! ## The search for a witness, bit by bit -/

/-- With an oracle `o` for the prefixes that extend to a witness: the first `i` bits found. -/
noncomputable def srch (o : Word → Bool) (a : Word) : ℕ → Word
  | 0 => []
  | i + 1 => srch o a i ++ [o (pairB a (srch o a i ++ [true]))]

theorem srch_length (o : Word → Bool) (a : Word) (i : ℕ) : (srch o a i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [srch, List.length_append, ih]; rfl

theorem srch_good (o : Word → Bool) (a : Word) (G : Word → Prop) (s : ℕ)
    (ho : ∀ u : Word, u.length < s → (o (pairB a (u ++ [true])) = true ↔
      ∃ z : Word, (u ++ [true]).length + z.length = s ∧ G ((u ++ [true]) ++ z)))
    (h0 : ∃ z : Word, z.length = s ∧ G z) : G (srch o a s) := by
  have key : ∀ i, i ≤ s → ∃ z : Word, i + z.length = s ∧ G (srch o a i ++ z) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨z, hz, hG⟩ := h0
      exact ⟨z, by omega, hG⟩
    | succ i ih =>
      intro hi
      obtain ⟨z, hz, hG⟩ := ih (by omega)
      have hlen := srch_length o a i
      cases z with
      | nil => simp at hz; omega
      | cons b z' =>
        rw [List.length_cons] at hz
        cases hq : o (pairB a (srch o a i ++ [true])) with
        | true =>
          obtain ⟨z2, hz2, hG2⟩ := (ho _ (by omega)).mp hq
          rw [List.length_append, List.length_cons, List.length_nil] at hz2
          refine ⟨z2, by omega, ?_⟩
          rw [srch, hq]
          exact hG2
        | false =>
          have hb : b = false := by
            cases b with
            | false => rfl
            | true =>
              have : o (pairB a (srch o a i ++ [true])) = true :=
                (ho _ (by omega)).mpr ⟨z', by
                  rw [List.length_append, List.length_cons, List.length_nil]; omega, by
                  rw [List.append_assoc]; exact hG⟩
              rw [hq] at this
              exact absurd this (by decide)
          refine ⟨z', by omega, ?_⟩
          rw [srch, hq, List.append_assoc]
          rw [hb] at hG
          exact hG
  obtain ⟨z, hz, hG⟩ := key s (Nat.le_refl s)
  have : z = [] := List.length_eq_zero_iff.mp (by omega)
  rw [this, List.append_nil] at hG
  exact hG

/-! ## The search as a polynomial-time function -/

/-- A query padded in front to length `N`. -/
noncomputable def padq (N : ℕ) (w : Word) : Word := un (N - 1 - w.length) ++ false :: w

theorem dropN_padq (N : ℕ) (w : Word) : dropN (padq N w) = w := by
  unfold dropN padq
  induction (N - 1 - w.length) with
  | zero => simp
  | succ m ih => simp [List.replicate_succ]

theorem padq_length (N : ℕ) (w : Word) (h : w.length + 1 ≤ N) : (padq N w).length = N := by
  unfold padq
  rw [List.length_append, un_length, List.length_cons]
  omega

/-- The oracle read off a circuit code. -/
noncomputable def orc (c : Word) (N : ℕ) (w : Word) : Bool := evq (c, padq N w)

/-- The state of the search: code, `N` in unary, the pair (input, first block), bits found. -/
noncomputable def mk (c nn a u : Word) : Word := pairB c (pairB nn (pairB a u))
noncomputable def pc (y : Word) : Word := (unpairB y).1
noncomputable def pn (y : Word) : Word := (unpairB (unpairB y).2).1
noncomputable def pa (y : Word) : Word := (unpairB (unpairB (unpairB y).2).2).1
noncomputable def pu (y : Word) : Word := (unpairB (unpairB (unpairB y).2).2).2

theorem pc_mk (c nn a u : Word) : pc (mk c nn a u) = c := by
  unfold pc mk; rw [unpairB_pairB]
theorem pn_mk (c nn a u : Word) : pn (mk c nn a u) = nn := by
  unfold pn mk; rw [unpairB_pairB, unpairB_pairB]
theorem pa_mk (c nn a u : Word) : pa (mk c nn a u) = a := by
  unfold pa mk; rw [unpairB_pairB, unpairB_pairB, unpairB_pairB]
theorem pu_mk (c nn a u : Word) : pu (mk c nn a u) = u := by
  unfold pu mk; rw [unpairB_pairB, unpairB_pairB, unpairB_pairB]

noncomputable def gst (y : Word) : Word :=
  mk (pc y) (pn y) (pa y)
    (pu y ++ [orc (pc y) (pn y).length (pairB (pa y) (pu y ++ [true]))])

theorem gst_mk (c nn a u : Word) :
    gst (mk c nn a u) = mk c nn a (u ++ [orc c nn.length (pairB a (u ++ [true]))]) := by
  unfold gst
  rw [pc_mk, pn_mk, pa_mk, pu_mk]

theorem gst_iter (c nn a : Word) (i : ℕ) :
    gst^[i] (mk c nn a []) = mk c nn a (srch (orc c nn.length) a i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, gst_mk]; rfl
-- github.com/jkivilin/pequalnp-related-findings · kannan/Kannan.lean · wm__gh_jkivilin_95e2528c_3

theorem gst_time : WordTime gst := by
  have hc : W (id : Word → Word) pc := wFst wId
  have hn : W (id : Word → Word) pn := wFst (wSnd wId)
  have ha : W (id : Word → Word) pa := wFst (wSnd (wSnd wId))
  have hu : W (id : Word → Word) pu := wSnd (wSnd (wSnd wId))
  have hq := wPair ha (wApp hu (wK [true]))
  have hp : W (id : Word → Word) (fun y => padq (pn y).length (pairB (pa y) (pu y ++ [true]))) :=
    wEq (wApp (nSub (nSub (wLen hn) (nK 1)) (wLen hq)) (wApp (wK [false]) hq)) (fun _ => rfl)
  have ho : B (id : Word → Word)
      (fun y => orc (pc y) (pn y).length (pairB (pa y) (pu y ++ [true]))) :=
    bRel cpt_evq hc hp
  have h : W (id : Word → Word) gst :=
    wEq (wPair hc (wPair hn (wPair ha (wApp hu ho)))) (fun _ => rfl)
  obtain ⟨g, hg, e⟩ := h
  exact cptE hg e

theorem gst_len (y : Word) : (gst y).length ≤ y.length + 4 := by
  have h1 := unpairB_length y
  have h2 := unpairB_length (unpairB y).2
  have h3 := unpairB_length (unpairB (unpairB y).2).2
  unfold gst mk
  rw [pairB_length, pairB_length, pairB_length, List.length_append, List.length_cons,
    List.length_nil]
  unfold pc pn pa pu
  omega

theorem wIter {cnt : α → ℕ} {arg : α → Word} (hc : N e cnt) (ha : W e arg) :
    W e (fun x => gst^[cnt x] (arg x)) := by
  have hi : WordTime (fun s => gst^[((unpairB s).1).length] ((unpairB s).2)) :=
    cpt_iter gst_time 4 gst_len cpt_unpairB1 cpt_unpairB2
  refine wEq (wOne (wPair hc ha) hi) (fun x => ?_)
  show gst^[((unpairB (pairB (un (cnt x)) (arg x))).1).length]
    ((unpairB (pairB (un (cnt x)) (arg x))).2) = _
  rw [unpairB_pairB]
  simp only [un_length]

/-! ## The two relations -/

theorem alt2 (s : ℕ) (P : List Bool → Prop) :
    Alt 2 s P ↔ ∃ y1 : List Bool, y1.length = s ∧ ∀ y2 : List Bool, y2.length = s → P (y1 ++ y2) := by
  simp only [Alt, List.append_nil, not_not, not_exists, not_and]

/-- The verifier of the prefix language: on a padded pair ((input, first block), prefix) and a
suffix, the prefix with the suffix is a second block that the relation rejects. -/
noncomputable def chiB (r : Word × Word → Bool) (p : Polynomial ℕ) (q : Word × Word) : Bool :=
  decide ((unpairB (dropN q.1)).2.length + q.2.length
      = p.eval (unpairB (unpairB (dropN q.1)).1).1.length) &&
    !r ((unpairB (unpairB (dropN q.1)).1).1,
      (unpairB (unpairB (dropN q.1)).1).2 ++ ((unpairB (dropN q.1)).2 ++ q.2))

theorem chiB_B {r : Word × Word → Bool}
    (hc : ComputableInPolyTime encodePair Computability.encodeBool r) (p : Polynomial ℕ) :
    B ePair (chiB r p) := by
  have hw : W ePair (fun q : Word × Word => dropN q.1) := wOne pFst cpt_dropN
  have hu := wSnd hw
  have hx := wFst (wFst hw)
  have hy := wSnd (wFst hw)
  exact bAnd (nEq (nAdd (wLen hu) (wLen pSnd)) (nPoly p hx))
    (bNot (bRel hc hx (wApp hy (wApp hu pSnd))))

theorem chiB_padq (r : Word × Word → Bool) (p : Polynomial ℕ) (N : ℕ) (x y1 u z : Word) :
    chiB r p (padq N (pairB (pairB x y1) u), z) = true ↔
      (u.length + z.length = p.eval x.length ∧ r (x, y1 ++ (u ++ z)) = false) := by
  unfold chiB
  simp only [dropN_padq, unpairB_pairB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']

/-- The verifier of the second level: the first block holds a circuit code, the second block
starts with the universal block; search with the code and check what was found. -/
noncomputable def chiK (r : Word × Word → Bool) (p p' Np : Polynomial ℕ) (q : Word × Word) : Bool :=
  !r (q.1, (q.2.drop (p'.eval q.1.length)).take (p.eval q.1.length) ++
    pu (gst^[p.eval q.1.length] (mk (unpairB (q.2.take (p'.eval q.1.length))).1
      (un (Np.eval q.1.length))
      (pairB q.1 ((q.2.drop (p'.eval q.1.length)).take (p.eval q.1.length))) [])))

theorem chiK_B {r : Word × Word → Bool}
    (hc : ComputableInPolyTime encodePair Computability.encodeBool r) (p p' Np : Polynomial ℕ) :
    B ePair (chiK r p p' Np) := by
  have hx : W ePair (fun q : Word × Word => q.1) := pFst
  have hs := nPoly p hx
  have hs' := nPoly p' hx
  have hN := nPoly Np hx
  have hcode := wFst (wTake hs' pSnd)
  have hy1 := wTake hs (wDrop hs' pSnd)
  have hst := wIter hs (wEq (wPair hcode (wPair hN (wPair (wPair hx hy1) (wK []))))
    (fun q => (rfl : _ = mk (unpairB (q.2.take (p'.eval q.1.length))).1
      (un (Np.eval q.1.length))
      (pairB q.1 ((q.2.drop (p'.eval q.1.length)).take (p.eval q.1.length))) [])))
  exact bNot (bRel hc hx (wApp hy1 (wSnd (wSnd (wSnd hst)))))

theorem chiK_blocks (r : Word × Word → Bool) (p p' Np : Polynomial ℕ) (x c y : Word)
    (hcl : c.length = p'.eval x.length) :
    chiK r p p' Np (x, c ++ y) = !r (x, y.take (p.eval x.length) ++
      srch (orc (unpairB c).1 (Np.eval x.length)) (pairB x (y.take (p.eval x.length)))
        (p.eval x.length)) := by
  unfold chiK
  simp only []
  rw [List.take_left' hcl, List.drop_left' hcl, gst_iter, pu_mk, un_length]

/-! ## The theorem -/

/-- Karp-Lipton, the main step: if NP has polynomial-size circuits, the second universal level
is inside the second existential level. -/
theorem pi2_sub_sigma2 (hNP : NP ⊆ PEqualNP.CircuitLowerBounds.PPoly) : PiP 2 ⊆ SigmaP 2 := by
  rintro L ⟨R, p, hR, hL⟩
  obtain ⟨r, hr, hc⟩ := hR
  have hBL := hNP (inNP (chiB_B hc p) Polynomial.X)
  obtain ⟨sp, hsp⟩ := hBL
  let Np : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 3 * p + Polynomial.C 4
  let sp1 : Polynomial ℕ := sp.comp Np
  let cp : Polynomial ℕ := sp1 * (Polynomial.C 4 * (Np + sp1) + Polynomial.C 8)
    + Polynomial.C 2 * (Np + sp1) + Polynomial.C 3
  let p' : Polynomial ℕ := Polynomial.C 2 * cp + Polynomial.C 1 + p
  have hNp (n : ℕ) : Np.eval n = 4 * n + 3 * p.eval n + 4 := by
    simp only [Np, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hcp (n : ℕ) : cp.eval n = cb (Np.eval n) (sp.eval (Np.eval n)) := by
    simp only [cp, sp1, cb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp]
  have hp' (n : ℕ) : p'.eval n = 2 * cp.eval n + 1 + p.eval n := by
    simp only [p', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  refine ⟨{q | chiK r p p' Np q = true}, p',
    relOfB _ (chiK r p p' Np) (fun _ => Iff.rfl) (chiK_B hc p p' Np), fun x => ?_⟩
  have hmem : x ∈ L ↔ ∀ y1 : List Bool, y1.length = p.eval x.length →
      ∃ y2 : List Bool, y2.length = p.eval x.length ∧ r (x, y1 ++ y2) = false := by
    have h := hL x
    rw [alt2] at h
    have h' : x ∈ L ↔ ¬ x ∈ Lᶜ := by
      show x ∈ L ↔ ¬ ¬ x ∈ L
      rw [not_not]
    rw [h', h]
    constructor
    · intro hn y1 h1
      by_contra hcon
      refine hn ⟨y1, h1, fun y2 h2 => ?_⟩
      by_contra hR'
      refine hcon ⟨y2, h2, ?_⟩
      cases hv : r (x, y1 ++ y2) with
      | false => rfl
      | true => exact absurd ((hr _).mpr hv) hR'
    · rintro hall ⟨y1, h1, hy⟩
      obtain ⟨y2, h2, hf⟩ := hall y1 h1
      have := (hr _).mp (hy y2 h2)
      rw [hf] at this
      exact absurd this (by decide)
  rw [alt2, hmem]
  generalize hn : x.length = n
  have hs_le : p.eval n ≤ p'.eval n := by rw [hp']; omega
  constructor
  · -- a correct circuit finds a witness for every universal block
    intro hall
    obtain ⟨C, hfan, hsize, hdec⟩ := hsp (Np.eval n)
    obtain ⟨c0, hc0, hev⟩ := code_exists C hfan (Np.eval n) (sp.eval (Np.eval n)) hsize
    have hc0' : 2 * c0.length + 1 ≤ p'.eval n := by rw [hp', hcp]; omega
    refine ⟨pairB c0 (List.replicate (p'.eval n - (2 * c0.length + 1)) false), ?_, fun y hy => ?_⟩
    · rw [pairB_length, List.length_replicate]
      omega
    show chiK r p p' Np (x, _ ++ y) = true
    rw [chiK_blocks r p p' Np x _ y (by rw [pairB_length, List.length_replicate, hn]; omega),
      unpairB_pairB, hn]
    have hy1 : (y.take (p.eval n)).length = p.eval n := by
      rw [List.length_take, hy]
      exact Nat.min_eq_left hs_le
    generalize y.take (p.eval n) = y1 at hy1 ⊢
    have hgood := srch_good (orc c0 (Np.eval n)) (pairB x y1)
      (fun z => r (x, y1 ++ z) = false) (p.eval n) ?_ (hall y1 hy1)
    · show (!r (x, y1 ++ srch (orc c0 (Np.eval n)) (pairB x y1) (p.eval n))) = true
      rw [hgood]
      rfl
    intro u hu
    have hlen : (padq (Np.eval n) (pairB (pairB x y1) (u ++ [true]))).length = Np.eval n := by
      apply padq_length
      rw [pairB_length, pairB_length, List.length_append, List.length_cons, List.length_nil,
        hy1, hn, hNp]
      omega
    show evq (c0, padq (Np.eval n) (pairB (pairB x y1) (u ++ [true]))) = true ↔ _
    rw [hev _ hlen, hdec _ hlen]
    constructor
    · rintro ⟨z, _, hz⟩
      obtain ⟨h1, h2⟩ := (chiB_padq r p _ x y1 (u ++ [true]) z).mp hz
      rw [hn] at h1
      exact ⟨z, h1, by rw [List.append_assoc] at h2 ⊢; exact h2⟩
    · rintro ⟨z, h1, h2⟩
      refine ⟨z, ?_, (chiB_padq r p _ x y1 (u ++ [true]) z).mpr ⟨by rw [hn]; exact h1, h2⟩⟩
      rw [Polynomial.eval_X, hlen, hNp]
      rw [List.length_append, List.length_cons, List.length_nil] at h1
      omega
  · -- whatever the first block is, a passed check exhibits a witness
    rintro ⟨c, hcl, hall⟩ y1 h1
    have hy : (y1 ++ List.replicate (p'.eval n - p.eval n) false).length = p'.eval n := by
      rw [List.length_append, List.length_replicate, h1]
      omega
    have h := hall _ hy
    have h' : chiK r p p' Np (x, c ++ (y1 ++ List.replicate (p'.eval n - p.eval n) false)) = true := h
    rw [chiK_blocks r p p' Np x c _ (by rw [hn]; exact hcl), hn, List.take_left' h1] at h'
    refine ⟨srch (orc (unpairB c).1 (Np.eval n)) (pairB x y1) (p.eval n), srch_length _ _ _, ?_⟩
    cases hv : r (x, y1 ++ srch (orc (unpairB c).1 (Np.eval n)) (pairB x y1) (p.eval n)) with
    | false => rfl
    | true => rw [hv] at h'; exact absurd h' (by decide)

/-- Karp-Lipton: if NP has polynomial-size circuits, the second level equals its complements. -/
theorem sigma2_eq_pi2 (hNP : NP ⊆ PEqualNP.CircuitLowerBounds.PPoly) : SigmaP 2 = PiP 2 := by
  have h := pi2_sub_sigma2 hNP
  apply Set.Subset.antisymm
  · intro L hL
    have h1 : Lᶜ ∈ PiP 2 := by
      show Lᶜᶜ ∈ SigmaP 2
      rw [compl_compl]
      exact hL
    exact h h1
  · exact h

/-- Karp-Lipton: if NP has polynomial-size circuits, the polynomial hierarchy is its second
level. -/
theorem karp_lipton (hNP : NP ⊆ PEqualNP.CircuitLowerBounds.PPoly) : PH = SigmaP 2 :=
  ph_collapse 1 (sigma2_eq_pi2 hNP)

/-! ## Kannan: alternations -/

theorem alt_congr (s : ℕ) : ∀ (k : ℕ) (P Q : List Bool → Prop), (∀ w, P w ↔ Q w) →
    (Alt k s P ↔ Alt k s Q) := by
  intro k
  induction k with
  | zero => intro P Q h; exact h []
  | succ k ih =>
    intro P Q h
    have hc : ∀ y : List Bool, Alt k s (fun w => ¬ P (y ++ w)) ↔ Alt k s (fun w => ¬ Q (y ++ w)) :=
      fun y => ih _ _ (fun w => not_congr (h _))
    constructor
    · rintro ⟨y, hy, hn⟩
      exact ⟨y, hy, fun ha => hn ((hc y).mpr ha)⟩
    · rintro ⟨y, hy, hn⟩
      exact ⟨y, hy, fun ha => hn ((hc y).mp ha)⟩

theorem alt_two (s k : ℕ) (P : List Bool → Prop) :
    Alt (k + 2) s P ↔ ∃ y1 : List Bool, y1.length = s ∧
      ∀ y2 : List Bool, y2.length = s → Alt k s (fun w => P (y1 ++ (y2 ++ w))) := by
  have hc : ∀ y1 y2 : List Bool, Alt k s (fun w => ¬ ¬ P (y1 ++ (y2 ++ w)))
      ↔ Alt k s (fun w => P (y1 ++ (y2 ++ w))) :=
    fun y1 y2 => alt_congr s k _ _ (fun w => not_not)
  show (∃ y1 : List Bool, y1.length = s ∧ ¬ ∃ y2 : List Bool, y2.length = s ∧
    ¬ Alt k s (fun w => ¬ ¬ P (y1 ++ (y2 ++ w)))) ↔ _
  constructor
  · rintro ⟨y1, h1, hn⟩
    refine ⟨y1, h1, fun y2 h2 => ?_⟩
    by_contra hcon
    exact hn ⟨y2, h2, fun ha => hcon ((hc y1 y2).mp ha)⟩
  · rintro ⟨y1, h1, hall⟩
    refine ⟨y1, h1, ?_⟩
    rintro ⟨y2, h2, hn⟩
    exact hn ((hc y1 y2).mpr (hall y2 h2))
-- github.com/jkivilin/pequalnp-related-findings · kannan/Kannan.lean · wm__gh_jkivilin_95e2528c_4

theorem alt4 (s : ℕ) (P : List Bool → Prop) :
    Alt 4 s P ↔ ∃ y1 : List Bool, y1.length = s ∧ ∀ y2 : List Bool, y2.length = s →
      ∃ y3 : List Bool, y3.length = s ∧ ∀ y4 : List Bool, y4.length = s →
        P (y1 ++ (y2 ++ (y3 ++ (y4 ++ [])))) := by
  constructor
  · intro h
    obtain ⟨y1, h1, h⟩ := (alt_two s 2 P).mp h
    refine ⟨y1, h1, fun y2 h2 => ?_⟩
    obtain ⟨y3, h3, h'⟩ := (alt_two s 0 _).mp (h y2 h2)
    exact ⟨y3, h3, fun y4 h4 => h' y4 h4⟩
  · rintro ⟨y1, h1, h⟩
    refine (alt_two s 2 P).mpr ⟨y1, h1, fun y2 h2 => (alt_two s 0 _).mpr ?_⟩
    obtain ⟨y3, h3, h'⟩ := h y2 h2
    exact ⟨y3, h3, fun y4 h4 => h' y4 h4⟩

/-! ## Kannan: the index of an input and tables -/

/-- A number below `(b+1)^j` from the first `j` blocks of `b` bits: the digits are the numbers
of leading ones of the blocks. -/
noncomputable def idxF : ℕ → ℕ → Word → ℕ
  | 0, _, _ => 0
  | j + 1, b, x => (hd (x.take b)).length + (b + 1) * idxF j b (x.drop b)

theorem hd_len_le (w : Word) : (hd w).length ≤ w.length := by
  unfold hd
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.takeWhile_cons]
    split
    · rw [List.length_cons, List.length_cons]; omega
    · simp

theorem idxF_lt (b : ℕ) : ∀ (j : ℕ) (x : Word), idxF j b x < (b + 1) ^ j := by
  intro j
  induction j with
  | zero => intro x; simp [idxF]
  | succ j ih =>
    intro x
    have ha : (hd (x.take b)).length ≤ b := (hd_len_le _).trans (List.length_take_le _ _)
    have hm := ih (x.drop b)
    rw [idxF, pow_succ]
    calc (hd (x.take b)).length + (b + 1) * idxF j b (x.drop b)
        < (b + 1) * (idxF j b (x.drop b) + 1) := by rw [Nat.mul_add]; omega
      _ ≤ (b + 1) * (b + 1) ^ j := Nat.mul_le_mul_left _ hm
      _ = (b + 1) ^ j * (b + 1) := Nat.mul_comm _ _

theorem hd_un_false (a m : ℕ) : hd (un a ++ List.replicate m false) = un a := by
  unfold hd
  induction a with
  | zero => cases m <;> simp [List.replicate_succ]
  | succ a ih =>
    show List.takeWhile id (List.replicate (a + 1) true ++ List.replicate m false) = _
    rw [List.replicate_succ, List.cons_append, List.takeWhile_cons]
    simp only [id, ite_true]
    rw [ih]
    rfl

theorem idxF_surj (b : ℕ) : ∀ (j v n : ℕ), v < (b + 1) ^ j → j * b ≤ n →
    ∃ x : Word, x.length = n ∧ idxF j b x = v := by
  intro j
  induction j with
  | zero =>
    intro v n hv _
    refine ⟨List.replicate n false, List.length_replicate, ?_⟩
    rw [pow_zero] at hv
    show 0 = v
    omega
  | succ j ih =>
    intro v n hv hn
    have ha : v % (b + 1) ≤ b := by have := Nat.mod_lt v (by omega : 0 < b + 1); omega
    have hv' : v / (b + 1) < (b + 1) ^ j := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos b)]
      rw [pow_succ] at hv
      exact hv
    rw [Nat.succ_mul] at hn
    obtain ⟨x', hl, hx'⟩ := ih (v / (b + 1)) (n - b) hv' (by omega)
    have hlen : (un (v % (b + 1)) ++ List.replicate (b - v % (b + 1)) false).length = b := by
      rw [List.length_append, un_length, List.length_replicate]; omega
    refine ⟨(un (v % (b + 1)) ++ List.replicate (b - v % (b + 1)) false) ++ x', ?_, ?_⟩
    · rw [List.length_append, hlen, hl]; omega
    · rw [idxF, List.take_left' hlen, List.drop_left' hlen, hd_un_false, un_length, hx']
      exact Nat.mod_add_div v (b + 1)

theorem nIdx (j : ℕ) : ∀ {b : α → ℕ} {x : α → Word}, N e b → W e x →
    N e (fun y => idxF j (b y) (x y)) := by
  induction j with
  | zero => intro b x _ _; exact nK 0
  | succ j ih =>
    intro b x hb hx
    exact nAdd (wLen (wOne (wTake hb hx) cpt_hd)) (nMul (nAdd hb (nK 1)) (ih hb (wDrop hb hx)))

/-- The block size, the table length and the length of a code block, at input length `n`. -/
def bq (k n : ℕ) : ℕ := n / (2 * k + 5)
def Nn (k n : ℕ) : ℕ := (bq k n + 1) ^ (2 * k + 5)
def Lb (k n : ℕ) : ℕ := min (2 * n ^ (2 * k + 3) + 1) (Nn k n - 1)

/-- The value of the table `T` at the index of `z`. -/
noncomputable def valT (k n : ℕ) (T z : Word) : Bool :=
  T.getD (idxF (2 * k + 5) (bq k n) z) false

/-- The code inside a block. -/
noncomputable def cd (y : Word) : Word := (unpairB y).1

/-- No code block computes the table. -/
def HardT (k n : ℕ) (T : Word) : Prop :=
  ∀ yc : Word, yc.length = Lb k n → ∃ z : Word, z.length = n ∧ evq (cd yc, z) ≠ valT k n T z

/-- Lexicographic order on words of one length. -/
def ltW (T' T : Word) : Prop :=
  ∃ i, i < T.length ∧ T'.take i = T.take i ∧ T'.getD i false = false ∧ T.getD i false = true

/-- The first hard table. -/
def FirstT (k n : ℕ) (T : Word) : Prop :=
  T.length = Nn k n ∧ HardT k n T ∧ ∀ T' : Word, T'.length = Nn k n → ltW T' T → ¬ HardT k n T'

theorem not_hard (k n : ℕ) (T : Word) : ¬ HardT k n T ↔
    ∃ yc : Word, yc.length = Lb k n ∧ ∀ z : Word, z.length = n → evq (cd yc, z) = valT k n T z := by
  constructor
  · intro h
    by_contra hc
    apply h
    intro yc hy
    by_contra hz
    exact hc ⟨yc, hy, fun z hzl => by
      by_contra hne
      exact hz ⟨z, hzl, hne⟩⟩
  · rintro ⟨yc, hy, hall⟩ hH
    obtain ⟨z, hz, hne⟩ := hH yc hy
    exact hne (hall z hz)

theorem tables_eq (k n : ℕ) (T T2 : Word) (h1 : T.length = Nn k n) (h2 : T2.length = Nn k n)
    (h : ∀ z : Word, z.length = n → valT k n T z = valT k n T2 z) : T = T2 := by
  apply List.ext_getElem (h1.trans h2.symm)
  intro i hi hi2
  obtain ⟨z, hz, hzi⟩ := idxF_surj (bq k n) (2 * k + 5) i n (by rw [h1] at hi; exact hi)
    (Nat.mul_div_le n (2 * k + 5))
  have := h z hz
  unfold valT at this
  rw [hzi, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi2] at this
  exact this

theorem Nn_pos (k n : ℕ) : 1 ≤ Nn k n := Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem hard_exists (k n : ℕ) : ∃ T : Word, T.length = Nn k n ∧ HardT k n T := by
  by_contra hno
  have h : ∀ T : List.Vector Bool (Nn k n), ∃ y : List.Vector Bool (Lb k n),
      ∀ z : Word, z.length = n → evq (cd y.1, z) = valT k n T.1 z := by
    intro T
    have hT : ¬ HardT k n T.1 := fun hH => hno ⟨T.1, T.2, hH⟩
    obtain ⟨yc, hy, hall⟩ := (not_hard k n T.1).mp hT
    exact ⟨⟨yc, hy⟩, hall⟩
  choose f hf using h
  have hcard : Fintype.card (List.Vector Bool (Lb k n)) < Fintype.card (List.Vector Bool (Nn k n)) := by
    rw [card_vector, card_vector, Fintype.card_bool]
    refine Nat.pow_lt_pow_right (by norm_num) ?_
    have := Nn_pos k n
    unfold Lb
    omega
  obtain ⟨T, T2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  apply hne
  apply Subtype.ext
  exact tables_eq k n T.1 T2.1 T.2 T2.2 (fun z hz => by rw [← hf T z hz, ← hf T2 z hz, heq])

theorem ltW_tri (T T2 : Word) (hlen : T.length = T2.length) (hne : T ≠ T2) :
    ltW T T2 ∨ ltW T2 T := by
  have hex : ∃ i, i < T.length ∧ T.getD i false ≠ T2.getD i false := by
    by_contra hc
    apply hne
    apply List.ext_getElem hlen
    intro i h1 h2
    by_contra hd'
    apply hc
    refine ⟨i, h1, ?_⟩
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
    exact hd'
  classical
  obtain ⟨i, hi, hmin⟩ : ∃ i, (i < T.length ∧ T.getD i false ≠ T2.getD i false) ∧
      ∀ j, j < i → T.getD j false = T2.getD j false := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
    by_contra hd'
    exact Nat.find_min hex hj ⟨by have := (Nat.find_spec hex).1; omega, hd'⟩
  have htake : T.take i = T2.take i := by
    apply List.ext_getElem (by rw [List.length_take, List.length_take, hlen])
    intro j h1 h2
    rw [List.length_take] at h1 h2
    rw [List.getElem_take, List.getElem_take]
    have := hmin j (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    exact this
  cases hT : T.getD i false with
  | false =>
    left
    refine ⟨i, by rw [← hlen]; exact hi.1, htake, hT, ?_⟩
    cases h2 : T2.getD i false with
    | true => rfl
    | false => exact absurd (hT.trans h2.symm) hi.2
  | true =>
    right
    refine ⟨i, hi.1, htake.symm, ?_, hT⟩
    cases h2 : T2.getD i false with
    | false => rfl
    | true => exact absurd (hT.trans h2.symm) hi.2

theorem first_unique (k n : ℕ) (T T2 : Word) (h1 : FirstT k n T) (h2 : FirstT k n T2) : T = T2 := by
  by_contra hne
  rcases ltW_tri T T2 (h1.1.trans h2.1.symm) hne with h | h
  · exact h2.2.2 T h1.1 h h1.2.1
  · exact h1.2.2 T2 h2.1 h h2.2.1

theorem first_exists (k n : ℕ) : ∃ T : Word, FirstT k n T := by
  have key : ∀ i, i ≤ Nn k n → ∃ P : Word, P.length = i ∧
      (∃ T : Word, T.length = Nn k n ∧ HardT k n T ∧ T.take i = P) ∧
      ∀ T' : Word, T'.length = Nn k n →
        (∃ i', i' < i ∧ T'.take i' = P.take i' ∧ T'.getD i' false = false ∧ P.getD i' false = true)
          → ¬ HardT k n T' := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨T, hT, hH⟩ := hard_exists k n
      exact ⟨[], rfl, ⟨T, hT, hH, rfl⟩, fun T' _ ⟨i', hi', _⟩ => absurd hi' (Nat.not_lt_zero _)⟩
    | succ i ih =>
      intro hi
      obtain ⟨P, hP, ⟨T, hT, hH, hTP⟩, hbelow⟩ := ih (by omega)
      have old : ∀ (b : Bool) (T' : Word), T'.length = Nn k n → ∀ i', i' < i →
          T'.take i' = (P ++ [b]).take i' → T'.getD i' false = false →
          (P ++ [b]).getD i' false = true → ¬ HardT k n T' := by
        intro b T' hT' i' hi' h1 h2 h3
        refine hbelow T' hT' ⟨i', hi', ?_, h2, ?_⟩
        · rw [h1, List.take_append_of_le_length (by omega)]
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hP]; omega),
            List.getElem_append_left (by omega)] at h3
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact h3
      have last : (P ++ [true]).getD i false = true ∧ (P ++ [false]).getD i false = false := by
        constructor <;>
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hP]; simp),
            List.getElem_append_right (by omega)] <;> simp [hP]
      by_cases h0 : ∃ T0 : Word, T0.length = Nn k n ∧ HardT k n T0 ∧ T0.take (i + 1) = P ++ [false]
      · refine ⟨P ++ [false], by rw [List.length_append, hP]; rfl, h0, ?_⟩
        rintro T' hT' ⟨i', hi', h1, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
        · exact old false T' hT' i' hlt h1 h2 h3
        · rw [heq, last.2] at h3
          exact absurd h3 (by decide)
      · have hTi : T.take (i + 1) = P ++ [T[i]'(by omega)] := by
          rw [List.take_succ_eq_append_getElem (by omega), hTP]
        have hbit : T[i]'(by omega) = true := by
-- github.com/jkivilin/pequalnp-related-findings · kannan/Kannan.lean · wm__gh_jkivilin_95e2528c_5
          cases hb : T[i]'(by omega) with
          | true => rfl
          | false => rw [hb] at hTi; exact absurd ⟨T, hT, hH, hTi⟩ h0
        rw [hbit] at hTi
        refine ⟨P ++ [true], by rw [List.length_append, hP]; rfl, ⟨T, hT, hH, hTi⟩, ?_⟩
        rintro T' hT' ⟨i', hi', h1, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
        · exact old true T' hT' i' hlt h1 h2 h3
        · subst heq
          intro hH'
          apply h0
          refine ⟨T', hT', hH', ?_⟩
          rw [List.take_succ_eq_append_getElem (by omega), h1,
            List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          rw [List.getD_eq_getElem _ _ (by omega)] at h2
          rw [h2]
  obtain ⟨P, hP, ⟨T, hT, hH, hTP⟩, hbelow⟩ := key (Nn k n) (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at hTP
  subst hTP
  exact ⟨T, hT, hH, fun T' hT' ⟨i', hi', h1, h2, h3⟩ => hbelow T' hT' ⟨i', by omega, h1, h2, h3⟩⟩

/-- Kannan's language: the first hard table of the input's length, at the input's index. -/
def KL (k : ℕ) : Language Bool :=
  {x | ∃ T : Word, FirstT k x.length T ∧ valT k x.length T x = true}

theorem KL_mem (k : ℕ) (x T : Word) (hT : FirstT k x.length T) :
    x ∈ KL k ↔ valT k x.length T x = true := by
  constructor
  · rintro ⟨T2, hT2, hv⟩
    rw [first_unique k _ T T2 hT hT2]
    exact hv
  · intro hv
    exact ⟨T, hT, hv⟩

/-! ## Kannan: the lower bound -/

theorem cb_mono {n1 n2 s1 s2 : ℕ} (hn : n1 ≤ n2) (hs : s1 ≤ s2) : cb n1 s1 ≤ cb n2 s2 := by
  unfold cb
  gcongr

/-- A length at which a circuit of `c n^k + c` gates has a code shorter than a code block. -/
theorem big_n (k c : ℕ) : ∃ n : ℕ,
    cb n (c * n ^ k + c) ≤ n ^ (2 * k + 3) ∧ 2 * n ^ (2 * k + 3) + 2 ≤ Nn k n := by
  have hJ : 1 ≤ (2 * k + 5) ^ (2 * k + 5) := Nat.one_le_pow _ _ (by omega)
  generalize hJd : (2 * k + 5) ^ (2 * k + 5) = J at hJ
  refine ⟨16 * c ^ 2 + 28 * c + 5 + 2 * J + 1, ?_, ?_⟩
  · generalize hn : 16 * c ^ 2 + 28 * c + 5 + 2 * J + 1 = n
    have hn1 : 1 ≤ n := by omega
    have hK : 16 * c ^ 2 + 28 * c + 5 ≤ n := by omega
    have hnq : n ≤ n ^ (k + 1) := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (k + 1) := Nat.pow_le_pow_right hn1 (by omega)
    have hkq : n ^ k ≤ n ^ (k + 1) := Nat.pow_le_pow_right hn1 (by omega)
    have hqq : n ^ (k + 1) * n ^ (k + 1) = n ^ (2 * k + 2) := by
      rw [← pow_add]; congr 1; omega
    generalize n ^ (k + 1) = q at hnq hkq hqq
    have hq1 : 1 ≤ q := hn1.trans hnq
    have hS : c * n ^ k + c ≤ 2 * c * q := by
      have a := Nat.mul_le_mul_left c hkq
      have b := Nat.le_mul_of_pos_right c hq1
      have e : 2 * c * q = c * q + c * q := by ring
      omega
    have h1 := cb_mono hnq hS
    have hq2 : q ≤ q * q := Nat.le_mul_of_pos_right q hq1
    have f1 : 20 * c * q ≤ 20 * c * (q * q) := Nat.mul_le_mul_left _ hq2
    have h2 : cb q (2 * c * q) ≤ (16 * c ^ 2 + 28 * c + 5) * (q * q) := by
      unfold cb
      nlinarith [f1, hq2, hq1]
    have h4 : (16 * c ^ 2 + 28 * c + 5) * (q * q) ≤ n ^ (2 * k + 3) := by
      rw [hqq, pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hK
    exact h1.trans (h2.trans h4)
  · generalize hn : 16 * c ^ 2 + 28 * c + 5 + 2 * J + 1 = n
    have hn1 : 1 ≤ n := by omega
    have hnJ : 2 * J ≤ n := by omega
    have hb : n < (2 * k + 5) * (n / (2 * k + 5) + 1) := Nat.lt_mul_div_succ n (by omega)
    have hpow : n ^ (2 * k + 5) ≤ ((2 * k + 5) * (n / (2 * k + 5) + 1)) ^ (2 * k + 5) :=
      Nat.pow_le_pow_left hb.le _
    rw [mul_pow, hJd] at hpow
    have hsplit : n ^ (2 * k + 5) = n * n * n ^ (2 * k + 3) := by
      rw [← pow_two, ← pow_add]; congr 1; omega
    have hP : 1 ≤ n ^ (2 * k + 3) := Nat.one_le_pow _ _ hn1
    show 2 * n ^ (2 * k + 3) + 2 ≤ (n / (2 * k + 5) + 1) ^ (2 * k + 5)
    generalize (n / (2 * k + 5) + 1) ^ (2 * k + 5) = Nv at hpow ⊢
    rw [hsplit] at hpow
    generalize n ^ (2 * k + 3) = P at hpow hP ⊢
    have h4 : 4 * J ≤ n * n := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < J)
    calc J * (2 * P + 2) ≤ J * (4 * P) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * J * P := by ring
      _ ≤ n * n * P := Nat.mul_le_mul_right _ h4
      _ ≤ J * Nv := hpow

theorem KL_hard (k c : ℕ) :
    KL k ∉ PEqualNP.CircuitLowerBounds.SIZE (fun n => c * n ^ k + c) := by
  intro hS
  obtain ⟨n, hcb, hN⟩ := big_n k c
  obtain ⟨C, hfan, hsize, hdec⟩ := hS n
  obtain ⟨c0, hc0, hev⟩ := code_exists C hfan n (c * n ^ k + c) hsize
  obtain ⟨T, hT⟩ := first_exists k n
  have hL : 2 * c0.length + 1 ≤ Lb k n := by
    have := hc0.trans hcb
    unfold Lb
    omega
  obtain ⟨z, hz, hne⟩ := hT.2.1
    (pairB c0 (List.replicate (Lb k n - (2 * c0.length + 1)) false))
    (by rw [pairB_length, List.length_replicate]; omega)
  apply hne
  unfold cd
  rw [unpairB_pairB]
  show evq (c0, z) = valT k n T z
  rw [hev z hz]
  have h1 := hdec z hz
  have h2 := KL_mem k z T (by rw [hz]; exact hT)
  rw [hz] at h2
  exact Bool.eq_iff_iff.mpr (h1.trans h2)

/-! ## Kannan: the verifier -/

/-- The lexicographic order as a Boolean. -/
def ltB (T' T : Word) : Bool :=
  (List.range T.length).any
    (fun i => decide (T'.take i = T.take i) && !T'.getD i false && T.getD i false)

theorem ltB_iff (T' T : Word) : ltB T' T = true ↔ ltW T' T := by
  unfold ltB ltW
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    exact ⟨i, List.mem_range.mp hi, h.1.1, h.1.2, h.2⟩
  · rintro ⟨i, hi, h1, h2, h3⟩
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact ⟨⟨h1, h2⟩, h3⟩

/-- The matrix: the table has the wanted bit at the input, the code block is wrong at `z`, and
if `T'` is below `T` then the second code block is right on `T'` at `z'`. -/
noncomputable def Mk (k n : ℕ) (bit : Bool) (x T T' yc z yc' z' : Word) : Bool :=
  decide (valT k n T x = bit) && !decide (evq (cd yc, z) = valT k n T z) &&
    (!ltB T' T || decide (evq (cd yc', z') = valT k n T' z'))

theorem Mk_iff (k n : ℕ) (bit : Bool) (x T T' yc z yc' z' : Word) :
    Mk k n bit x T T' yc z yc' z' = true ↔
      valT k n T x = bit ∧ evq (cd yc, z) ≠ valT k n T z ∧
        (ltW T' T → evq (cd yc', z') = valT k n T' z') := by
  unfold Mk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_false_iff_not, ← ltB_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun hlt => ?_⟩
    rcases h3 with h3 | h3
    · rw [hlt] at h3; exact absurd h3 (by decide)
    · exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    cases hlt : ltB T' T with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h3 hlt)

theorem wVal (k : ℕ) {n : α → ℕ} {T z : α → Word} (hn : N e n) (hT : W e T) (hz : W e z) :
    B e (fun y => valT k (n y) (T y) (z y)) :=
  bGet hT (nIdx (2 * k + 5) (nDiv hn (nK (2 * k + 5))) hz)

theorem wLt {T' T : α → Word} (hT' : W e T') (hT : W e T) : B e (fun y => ltB (T' y) (T y)) :=
  wExists (n := fun y => (T y).length)
    (f := fun i y => decide ((T' y).take i = (T y).take i) && !(T' y).getD i false
      && (T y).getD i false) (wLen hT)
    (bAnd (bAnd (wSame (wTake wIndex (wLift hT')) (wTake wIndex (wLift hT)))
      (bNot (bGet (wLift hT') wIndex))) (bGet (wLift hT) wIndex))

theorem wMk (k : ℕ) (bit : Bool) {n : α → ℕ} {x T T' yc z yc' z' : α → Word} (hn : N e n)
    (hx : W e x) (hT : W e T) (hT' : W e T') (hyc : W e yc) (hz : W e z) (hyc' : W e yc')
    (hz' : W e z') :
    B e (fun y => Mk k (n y) bit (x y) (T y) (T' y) (yc y) (z y) (yc' y) (z' y)) :=
  bAnd (bAnd (bSame (wVal k hn hT hx) (bK bit))
      (bNot (bSame (bRel cpt_evq (wFst hyc) hz) (wVal k hn hT hz))))
    (bOr (bNot (wLt hT' hT)) (bSame (bRel cpt_evq (wFst hyc') hz') (wVal k hn hT' hz')))

/-- The block length. -/
noncomputable def pK (k : ℕ) : Polynomial ℕ :=
  (Polynomial.X + Polynomial.C 1) ^ (2 * k + 5)
    + (Polynomial.C 2 * Polynomial.X ^ (2 * k + 3) + Polynomial.C 1) + Polynomial.X

theorem pK_eval (k n : ℕ) :
    (pK k).eval n = (n + 1) ^ (2 * k + 5) + (2 * n ^ (2 * k + 3) + 1) + n := by
  simp only [pK, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]

theorem pK_fits (k n : ℕ) : Nn k n + Lb k n + n ≤ (pK k).eval n := by
  rw [pK_eval]
  have h1 : Nn k n ≤ (n + 1) ^ (2 * k + 5) :=
    Nat.pow_le_pow_left (by unfold bq; have := Nat.div_le_self n (2 * k + 5); omega) _
  have h2 : Lb k n ≤ 2 * n ^ (2 * k + 3) + 1 := Nat.min_le_left _ _
  omega

/-- The verifier on (input, four blocks). -/
noncomputable def chiKan (k : ℕ) (bit : Bool) (q : Word × Word) : Bool :=
  Mk k q.1.length bit q.1
    ((q.2.take ((pK k).eval q.1.length)).take (Nn k q.1.length))
    ((((q.2.drop ((pK k).eval q.1.length)).take ((pK k).eval q.1.length))).take (Nn k q.1.length))
    (((((q.2.drop ((pK k).eval q.1.length)).take ((pK k).eval q.1.length))).drop
      (Nn k q.1.length)).take (Lb k q.1.length))
    (((((q.2.drop ((pK k).eval q.1.length)).drop ((pK k).eval q.1.length)).take
      ((pK k).eval q.1.length))).take q.1.length)
    ((((((q.2.drop ((pK k).eval q.1.length)).drop ((pK k).eval q.1.length)).take
      ((pK k).eval q.1.length))).drop q.1.length).take (Lb k q.1.length))
    ((((((q.2.drop ((pK k).eval q.1.length)).drop ((pK k).eval q.1.length)).drop
      ((pK k).eval q.1.length)).take ((pK k).eval q.1.length))).take q.1.length)

theorem chiKan_B (k : ℕ) (bit : Bool) : B ePair (chiKan k bit) := by
  have hx : W ePair (fun q : Word × Word => q.1) := pFst
  have hn : N ePair (fun q : Word × Word => q.1.length) := wLen hx
  have hs : N ePair (fun q : Word × Word => (pK k).eval q.1.length) := nPoly (pK k) hx
  have hN : N ePair (fun q : Word × Word => Nn k q.1.length) :=
    nPow (nAdd (nDiv hn (nK (2 * k + 5))) (nK 1)) (2 * k + 5)
  have hLb : N ePair (fun q : Word × Word => Lb k q.1.length) :=
    nMin (nAdd (nMul (nK 2) (nPow hn (2 * k + 3))) (nK 1)) (nSub hN (nK 1))
  have y1 := wTake hs pSnd
  have r1 := wDrop hs pSnd
  have y2 := wTake hs r1
  have r2 := wDrop hs r1
  have y3 := wTake hs r2
  have r3 := wDrop hs r2
  have y4 := wTake hs r3
  exact wMk k bit hn hx (wTake hN y1) (wTake hN y2) (wTake hLb (wDrop hN y2)) (wTake hn y3)
    (wTake hLb (wDrop hn y3)) (wTake hn y4)

theorem chiKan_blocks (k : ℕ) (bit : Bool) (x y1 y2 y3 y4 : Word)
    (h1 : y1.length = (pK k).eval x.length) (h2 : y2.length = (pK k).eval x.length)
    (h3 : y3.length = (pK k).eval x.length) (h4 : y4.length = (pK k).eval x.length) :
    chiKan k bit (x, y1 ++ (y2 ++ (y3 ++ (y4 ++ [])))) =
      Mk k x.length bit x (y1.take (Nn k x.length)) (y2.take (Nn k x.length))
        ((y2.drop (Nn k x.length)).take (Lb k x.length)) (y3.take x.length)
        ((y3.drop x.length).take (Lb k x.length)) (y4.take x.length) := by
  unfold chiKan
  simp only []
  rw [List.take_left' h1, List.drop_left' h1, List.take_left' h2, List.drop_left' h2,
    List.take_left' h3, List.drop_left' h3, List.append_nil, List.take_of_length_le h4.le]

/-- The four-block statement says: the first hard table has the wanted bit at the input. -/
theorem blocks_iff (k : ℕ) (bit : Bool) (x : Word) (s : ℕ)
    (hs : Nn k x.length + Lb k x.length + x.length ≤ s) :
    (∃ y1 : Word, y1.length = s ∧ ∀ y2 : Word, y2.length = s →
      ∃ y3 : Word, y3.length = s ∧ ∀ y4 : Word, y4.length = s →
        Mk k x.length bit x (y1.take (Nn k x.length)) (y2.take (Nn k x.length))
          ((y2.drop (Nn k x.length)).take (Lb k x.length)) (y3.take x.length)
          ((y3.drop x.length).take (Lb k x.length)) (y4.take x.length) = true)
      ↔ ∃ T : Word, FirstT k x.length T ∧ valT k x.length T x = bit := by
-- github.com/jkivilin/pequalnp-related-findings · kannan/Kannan.lean · wm__gh_jkivilin_95e2528c_6
  generalize hn : x.length = n at hs ⊢
  generalize hNv : Nn k n = Nv at hs ⊢
  generalize hLv : Lb k n = Lv at hs ⊢
  constructor
  · rintro ⟨y1, h1, hall⟩
    have hT : (y1.take Nv).length = Nv := by rw [List.length_take, h1]; omega
    refine ⟨y1.take Nv, ⟨by rw [hNv]; exact hT, ?_, ?_⟩, ?_⟩
    · intro yc hyc
      rw [hLv] at hyc
      have h2 : (List.replicate Nv false ++ (yc ++ List.replicate (s - Nv - Lv) false)).length
          = s := by
        rw [List.length_append, List.length_append, List.length_replicate,
          List.length_replicate, hyc]; omega
      obtain ⟨y3, h3, hall4⟩ := hall _ h2
      have hm := (Mk_iff ..).mp (hall4 (List.replicate s false) List.length_replicate)
      rw [List.drop_left' (List.length_replicate (n := Nv) (a := false)),
        List.take_left' hyc] at hm
      exact ⟨y3.take n, by rw [List.length_take, h3]; omega, hm.2.1⟩
    · intro T' hT' hlt
      rw [hNv] at hT'
      have h2 : (T' ++ List.replicate (s - Nv) false).length = s := by
        rw [List.length_append, List.length_replicate, hT']; omega
      obtain ⟨y3, h3, hall4⟩ := hall _ h2
      refine (not_hard k n T').mpr ⟨(y3.drop n).take Lv, ?_, fun z' hz' => ?_⟩
      · rw [hLv, List.length_take, List.length_drop, h3]; omega
      · have h4 : (z' ++ List.replicate (s - n) false).length = s := by
          rw [List.length_append, List.length_replicate, hz']; omega
        have hm := (Mk_iff ..).mp (hall4 _ h4)
        rw [List.take_left' hT', List.take_left' hz'] at hm
        exact hm.2.2 hlt
    · obtain ⟨y3, h3, hall4⟩ := hall (List.replicate s false) List.length_replicate
      exact ((Mk_iff ..).mp (hall4 (List.replicate s false) List.length_replicate)).1
  · rintro ⟨T, ⟨hTl, hH, hmin⟩, hbit⟩
    rw [hNv] at hTl
    refine ⟨T ++ List.replicate (s - Nv) false, by
      rw [List.length_append, List.length_replicate, hTl]; omega, fun y2 h2 => ?_⟩
    rw [List.take_left' hTl]
    have hT' : (y2.take Nv).length = Nv := by rw [List.length_take, h2]; omega
    have hyc : ((y2.drop Nv).take Lv).length = Lv := by
      rw [List.length_take, List.length_drop, h2]; omega
    obtain ⟨z, hz, hne⟩ := hH ((y2.drop Nv).take Lv) (by rw [hLv]; exact hyc)
    have hyc' : ∃ yc' : Word, yc'.length = Lv ∧
        (ltW (y2.take Nv) T → ∀ z' : Word, z'.length = n →
          evq (cd yc', z') = valT k n (y2.take Nv) z') := by
      by_cases hlt : ltW (y2.take Nv) T
      · obtain ⟨yc', h1, h2'⟩ := (not_hard k n _).mp (hmin _ (by rw [hNv]; exact hT') hlt)
        exact ⟨yc', by rw [← hLv]; exact h1, fun _ => h2'⟩
      · exact ⟨List.replicate Lv false, List.length_replicate, fun h => absurd h hlt⟩
    obtain ⟨yc', hl', hgood⟩ := hyc'
    refine ⟨z ++ (yc' ++ List.replicate (s - n - Lv) false), by
      rw [List.length_append, List.length_append, List.length_replicate, hz, hl']; omega,
      fun y4 h4 => ?_⟩
    rw [List.take_left' hz, List.drop_left' hz, List.take_left' hl']
    exact (Mk_iff ..).mpr ⟨hbit, hne, fun hlt =>
      hgood hlt _ (by rw [List.length_take, h4]; omega)⟩

theorem sigma4_bit (k : ℕ) (bit : Bool) :
    ({x | ∃ T : Word, FirstT k x.length T ∧ valT k x.length T x = bit} : Language Bool)
      ∈ SigmaP 4 := by
  refine ⟨{q | chiKan k bit q = true}, pK k,
    relOfB _ (chiKan k bit) (fun _ => Iff.rfl) (chiKan_B k bit), fun x => ?_⟩
  rw [alt4]
  refine (blocks_iff k bit x ((pK k).eval x.length) (pK_fits k x.length)).symm.trans ?_
  constructor
  · rintro ⟨y1, h1, hall⟩
    refine ⟨y1, h1, fun y2 h2 => ?_⟩
    obtain ⟨y3, h3, hall4⟩ := hall y2 h2
    refine ⟨y3, h3, fun y4 h4 => ?_⟩
    show chiKan k bit (x, _) = true
    rw [chiKan_blocks k bit x y1 y2 y3 y4 h1 h2 h3 h4]
    exact hall4 y4 h4
  · rintro ⟨y1, h1, hall⟩
    refine ⟨y1, h1, fun y2 h2 => ?_⟩
    obtain ⟨y3, h3, hall4⟩ := hall y2 h2
    refine ⟨y3, h3, fun y4 h4 => ?_⟩
    have h := hall4 y4 h4
    have h' : chiKan k bit (x, y1 ++ (y2 ++ (y3 ++ (y4 ++ [])))) = true := h
    rw [chiKan_blocks k bit x y1 y2 y3 y4 h1 h2 h3 h4] at h'
    exact h'

/-! ## Kannan: the theorems -/

/-- Kannan, fourth level: for every `k` a language in `SigmaP 4 ∩ PiP 4` has no circuits of
size `c n^k + c`, for any `c`. -/
theorem kannan4 (k : ℕ) : ∃ L : Language Bool, L ∈ SigmaP 4 ∧ L ∈ PiP 4 ∧
    ∀ c : ℕ, L ∉ PEqualNP.CircuitLowerBounds.SIZE (fun n => c * n ^ k + c) := by
  refine ⟨KL k, sigma4_bit k true, ?_, KL_hard k⟩
  have e : (KL k)ᶜ
      = ({x | ∃ T : Word, FirstT k x.length T ∧ valT k x.length T x = false} : Language Bool) := by
    ext x
    show ¬ x ∈ KL k ↔ _
    constructor
    · intro hx
      obtain ⟨T, hT⟩ := first_exists k x.length
      refine ⟨T, hT, ?_⟩
      cases hv : valT k x.length T x with
      | false => rfl
      | true => exact absurd ((KL_mem k x T hT).mpr hv) hx
    · rintro ⟨T, hT, hv⟩ hx
      have := (KL_mem k x T hT).mp hx
      rw [hv] at this
      exact absurd this (by decide)
  show (KL k)ᶜ ∈ SigmaP 4
  rw [e]
  exact sigma4_bit k false

theorem alt1 (s : ℕ) (P : List Bool → Prop) :
    Alt 1 s P ↔ ∃ y : List Bool, y.length = s ∧ P (y ++ []) := by
  show (∃ y : List Bool, y.length = s ∧ ¬ ¬ P (y ++ [])) ↔ _
  simp only [not_not]

theorem np_sub_sigma1 : NP ⊆ SigmaP 1 := by
  rintro L ⟨R, p, ⟨r, hr, hc⟩, hL⟩
  have hB : B ePair (fun q : Word × Word =>
      r (q.1, cd q.2) && decide ((cd q.2).length ≤ p.eval q.1.length)) :=
    bAnd (bRel hc pFst (wFst pSnd)) (nLe (wLen (wFst pSnd)) (nPoly p pFst))
  refine ⟨{q | (r (q.1, cd q.2) && decide ((cd q.2).length ≤ p.eval q.1.length)) = true},
    Polynomial.C 2 * p + Polynomial.C 1, relOfB _ _ (fun _ => Iff.rfl) hB, fun x => ?_⟩
  rw [alt1, hL x]
  have hev : (Polynomial.C 2 * p + Polynomial.C 1).eval x.length = 2 * p.eval x.length + 1 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hev]
  constructor
  · rintro ⟨w, hw, hR⟩
    refine ⟨pairB w (List.replicate (2 * (p.eval x.length - w.length)) false), ?_, ?_⟩
    · rw [pairB_length, List.length_replicate]; omega
    · show (r (x, cd (pairB w _ ++ [])) && decide ((cd (pairB w _ ++ [])).length ≤ _)) = true
      rw [List.append_nil]
      unfold cd
      rw [unpairB_pairB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(hr _).mp hR, hw⟩
  · rintro ⟨y, _, hy⟩
    have hy' : (r (x, cd (y ++ [])) && decide ((cd (y ++ [])).length ≤ p.eval x.length)) = true := hy
    rw [Bool.and_eq_true, decide_eq_true_eq] at hy'
    exact ⟨cd (y ++ []), hy'.2, (hr _).mpr hy'.1⟩

/-- Kannan: for every `k` a language in `SigmaP 2` has no circuits of size `c n^k + c`, for
any `c`. -/
theorem kannan2 (k : ℕ) : ∃ L : Language Bool, L ∈ SigmaP 2 ∧
    ∀ c : ℕ, L ∉ PEqualNP.CircuitLowerBounds.SIZE (fun n => c * n ^ k + c) := by
  by_cases h : NP ⊆ PEqualNP.CircuitLowerBounds.PPoly
  · obtain ⟨L, h4, _, hard⟩ := kannan4 k
    refine ⟨L, ?_, hard⟩
    rw [← karp_lipton h]
    exact ⟨4, h4⟩
  · obtain ⟨L, hL, hn⟩ := Set.not_subset.mp h
    refine ⟨L, sigma_mono 1 (np_sub_sigma1 hL), fun c hS => hn
      ⟨Polynomial.C c * Polynomial.X ^ k + Polynomial.C c, ?_⟩⟩
    have e : (fun n => (Polynomial.C c * Polynomial.X ^ k + Polynomial.C c).eval n)
        = fun n => c * n ^ k + c := by
      funext n
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [e]
    exact hS

end SP72

#print axioms SP72.kannan4
#print axioms SP72.kannan2

#print axioms SP72.kannan2
#print axioms SP72.kannan4

-- End of kannan/Kannan.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_95e2528c
