import Mathlib
import PEqualNP.Defs.TimeAlt
import PEqualNP.Outside.L_lib_25639
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.MetaComplexity.Helpers.LgpB.LgpInP
import PEqualNP.Defs.Classes
import PEqualNP.Library.Universal.CompileBool
import PEqualNP.Library.Universal.VerifyCPT
import PEqualNP.Library.Universal.SStepCPT
import PEqualNP.Library.Machines.ExpPad
import PEqualNP.Library.Machines.ComposeTime
import PEqualNP.Library.Universal.ExpHierarchy

/-
  exp-in-ma/CUT.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_699c34d3.
-/

/-!
# EXP ⊆ MA when NEXP ⊆ P/poly (hub 19f700f5b349)

One file, complete: `exp_sub_nexp` (cut 1), `meyer` (cut 2: with circuits, EXP is in the
second level), the arithmetization of the machine checks and the sum-check proof system with
an honest prover in EXP (cut 3), the Merlin guess (cut 4), and `target`, the hub's statement,
from the four.
-/

namespace SP83

section cut1

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal

theorem final_bound (M d : ℕ) : ∃ K, ∀ n, 2 ^ (M * (n + 1) ^ d) ≤ 2 ^ (n ^ K) + K := by
  refine ⟨(M + 2 * d) + 2 ^ (M * 2 ^ d), fun n => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 : (n + 1) ^ d ≤ 2 ^ d := Nat.pow_le_pow_left (by omega) d
    have h2 : 2 ^ (M * (n + 1) ^ d) ≤ 2 ^ (M * 2 ^ d) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left M h1)
    exact h2.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  · have h1 : M ≤ n ^ M :=
      le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hn M)
    have h2 : (n + 1) ^ d ≤ n ^ (2 * d) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by nlinarith) d
    have h3 : M * (n + 1) ^ d ≤ n ^ (M + 2 * d) := by
      rw [pow_add]
      exact Nat.mul_le_mul h1 h2
    have h4 : n ^ (M + 2 * d) ≤ n ^ ((M + 2 * d) + 2 ^ (M * 2 ^ d)) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have h5 : 2 ^ (M * (n + 1) ^ d) ≤ 2 ^ (n ^ ((M + 2 * d) + 2 ^ (M * 2 ^ d))) :=
      Nat.pow_le_pow_right (by norm_num) (h3.trans h4)
    exact h5.trans (Nat.le_add_right _ _)

/-- The clock for a decider with time `2^(n^k) + k` and slowdown `d` is again of that form. -/
theorem clock_bound (d k : ℕ) : ∃ K, ∀ n, d * (2 ^ (n ^ k) + k) + d ≤ 2 ^ (n ^ K) + K := by
  obtain ⟨K, hK⟩ := final_bound (d * k + 2 * d + 1) k
  refine ⟨K, fun n => le_trans ?_ (hK n)⟩
  have h1 : d * k + 2 * d ≤ 2 ^ (d * k + 2 * d) := (Nat.lt_two_pow_self).le
  have h2 : 1 ≤ 2 ^ (n ^ k) := Nat.one_le_two_pow
  have h3 : d * (2 ^ (n ^ k) + k) + d ≤ (d * k + 2 * d) * 2 ^ (n ^ k) := by
    have e1 : d * (2 ^ (n ^ k) + k) + d = d * 2 ^ (n ^ k) + (d * k + d) := by ring
    have e2 : (d * k + 2 * d) * 2 ^ (n ^ k) = d * 2 ^ (n ^ k) + (d * k + d) * 2 ^ (n ^ k) := by ring
    have e3 : d * k + d ≤ (d * k + d) * 2 ^ (n ^ k) := Nat.le_mul_of_pos_right _ h2
    rw [e1, e2]
    omega
  have h4 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have h5 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  calc d * (2 ^ (n ^ k) + k) + d ≤ (d * k + 2 * d) * 2 ^ (n ^ k) := h3
    _ ≤ 2 ^ (d * k + 2 * d) * 2 ^ (n ^ k) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (d * k + 2 * d + n ^ k) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((d * k + 2 * d + 1) * (n + 1) ^ k) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have e : (d * k + 2 * d + 1) * (n + 1) ^ k
            = (d * k + 2 * d) * (n + 1) ^ k + (n + 1) ^ k := by ring
        have : d * k + 2 * d ≤ (d * k + 2 * d) * (n + 1) ^ k := Nat.le_mul_of_pos_right _ h5
        rw [e]
        omega

/-- The verifier: the interpreter on the decider's code, with the witness length as budget. -/
noncomputable def chiC (code : List Bool) (p : List Bool × List Bool) : Bool :=
  V (pairB code (pairB p.1 (mulU p.2 [true])), [])

theorem chiC_poly (code : List Bool) :
    ComputableInPolyTime encodePair Computability.encodeBool (chiC code) := by
  have hG : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => pairB code (pairB (unpairB s).1 (mulU (unpairB s).2 [true]))) :=
    cpt_pairB2 (cpt_const code) (cpt_pairB2 cpt_unpairB1 (cpt_mulU2 cpt_unpairB2 (cpt_const [true])))
  have h := cpt_comp cpt_pairB (cpt_comp (cpt_pair hG (cpt_const [])) (cpt_V cpt_sstep))
  have e : (fun p : List Bool × List Bool =>
      V (pairB code (pairB (unpairB (pairB p.1 p.2)).1 (mulU (unpairB (pairB p.1 p.2)).2 [true])),
        [])) = chiC code := by
    funext p
    simp only [unpairB_pairB, chiC]
  rw [← e]
  exact h

/-- Cut 1: deterministic exponential time is inside nondeterministic exponential time. -/
theorem exp_sub_nexp : EXP ⊆ NEXP := by
  rintro L ⟨k, f, hf, cM, htime⟩
  obtain ⟨c, d, hc⟩ := compileBool cM.tm cM.inputAlphabet cM.outputAlphabet
  have hrun : ∀ z : List Bool, ∃ n, n ≤ cM.time z.length ∧
      c.outputsWithin (z.map (fun b => cond b 1 0)) (d * n + d) [bitCode (f z)] := by
    intro z
    obtain ⟨n, hn, hev⟩ : ∃ n, n ≤ cM.time z.length ∧
        (flip bind (Turing.TM2.step cM.tm.m))^[n]
          (some (Turing.initList cM.tm (z.map cM.inputAlphabet.invFun))) =
        some (Turing.haltList cM.tm [cM.outputAlphabet.invFun (f z)]) :=
      ⟨(cM.outputsFun z).steps, (cM.outputsFun z).steps_le_m, (cM.outputsFun z).evals_in_steps⟩
    exact ⟨n, hn, hc z (f z) n hev⟩
  have hV : ∀ (x w : List Bool), chiC (encCode c) (x, w) = true ↔
      c.outputsWithin (x.map (fun b => cond b 1 0)) w.length [1] := by
    intro x w
    have e : mulU w [true] = un w.length := by simp [mulU]
    unfold chiC
    rw [e, V_spec]
    simp only [List.map_nil, List.append_nil, List.length_nil, Nat.zero_le, true_and]
  obtain ⟨K, hK⟩ := clock_bound d k
  refine ⟨{p | chiC (encCode c) p = true}, K,
    ⟨chiC (encCode c), fun _ => Iff.rfl, chiC_poly _⟩, fun x => ?_⟩
  obtain ⟨n, hn, ho⟩ := hrun x
  constructor
  · intro hx
    have hfx : f x = true := (hf x).mp hx
    refine ⟨un (d * n + d), ?_, ?_⟩
    · have h1 : n ≤ 2 ^ (x.length ^ k) + k := hn.trans (htime x.length)
      have h2 : d * n ≤ d * (2 ^ (x.length ^ k) + k) := Nat.mul_le_mul_left d h1
      have h3 := hK x.length
      simp only [un, List.length_replicate]
      omega
    · show chiC (encCode c) (x, un (d * n + d)) = true
      rw [hV]
      rw [hfx] at ho
      simpa [un, bitCode] using ho
  · rintro ⟨w, _, hw⟩
    have hw' : chiC (encCode c) (x, w) = true := hw
    rw [hV] at hw'
    have h1 := Code.outputsWithin_mono c _ (le_max_left w.length (d * n + d)) _ hw'
    have h2 := Code.outputsWithin_mono c _ (le_max_right w.length (d * n + d)) _ ho
    have heq : [1] = [bitCode (f x)] := h1.2.symm.trans h2.2
    apply (hf x).mpr
    cases hb : f x with
    | true => rfl
    | false => rw [hb] at heq; simp [bitCode] at heq

end cut1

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
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_1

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
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_2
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
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_3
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
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_4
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

/-! # The oracle-level theorem -/

open PEqualNP.Library.Universal (Instr Cfg Code step exec topIndex)

theorem ifp {c : Prop} [Decidable c] {β : Sort _} (a b : β) (h : c) : (if c then a else b) = a := by
  simp [h]
theorem ifn {c : Prop} [Decidable c] {β : Sort _} (a b : β) (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-- What an instruction does, read from the state and the top indices of the stacks: the next
program counter, the next state, and the stack action (`some (k, some s)`: push `s` on `k`;
`some (k, none)`: pop `k`). -/
def aex : Instr → ℕ → (ℕ → ℕ) → Option ℕ × ℕ × Option (ℕ × Option ℕ)
  | .push k tbl next, v, _ => (some next, v, some (k, some (tbl.getD v 0)))
  | .pop k tbl w next, v, ti => (some next, tbl.getD (v * w + ti k) 0, some (k, none))
  | .peek k tbl w next, v, ti => (some next, tbl.getD (v * w + ti k) 0, none)
  | .load tbl next, v, _ => (some next, tbl.getD v 0, none)
  | .branch tbl n1 n2, v, _ => (some (if tbl.getD v 0 ≠ 0 then n1 else n2), v, none)
  | .goto tbl, v, _ => (some (tbl.getD v 0), v, none)
  | .halt, v, _ => (none, v, none)

def astep (P : List Instr) (pc : Option ℕ) (v : ℕ) (ti : ℕ → ℕ) :
    Option ℕ × ℕ × Option (ℕ × Option ℕ) :=
  match pc with
  | none => (none, v, none)
  | some n =>
    match P[n]? with
    | none => (none, v, none)
    | some i => aex i v ti

def applyAct (act : Option (ℕ × Option ℕ)) (S : List (List ℕ)) : List (List ℕ) :=
  match act with
  | none => S
  | some (k, some s) => S.set k (s :: S.getD k [])
  | some (k, none) => S.set k (S.getD k []).tail

theorem exec_eq (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    exec i v S = ⟨(aex i v (fun k => topIndex (S.getD k []))).1,
      (aex i v (fun k => topIndex (S.getD k []))).2.1,
      applyAct (aex i v (fun k => topIndex (S.getD k []))).2.2 S⟩ := by
  cases i <;> rfl

theorem step_eq (P : List Instr) (c : Cfg) :
    step P c = ⟨(astep P c.pc c.state (fun k => topIndex (c.stk.getD k []))).1,
      (astep P c.pc c.state (fun k => topIndex (c.stk.getD k []))).2.1,
      applyAct (astep P c.pc c.state (fun k => topIndex (c.stk.getD k []))).2.2 c.stk⟩ := by
  obtain ⟨pc, v, S⟩ := c
  cases pc with
  | none => rfl
  | some n =>
    unfold step astep
    dsimp only
    cases P[n]? with
    | none => rfl
    | some i => exact exec_eq i v S

theorem getD_set (l : List (List ℕ)) (a : List ℕ) : ∀ (i j : ℕ),
    (l.set i a).getD j [] = if i = j ∧ i < l.length then a else l.getD j [] := by
  induction l with
  | nil => intro i j; simp
  | cons b l ih =>
    intro i j
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j => simp
    | succ i =>
      cases j with
      | zero => simp
      | succ j =>
        have := ih i j
        simp only [List.set_cons_succ, List.getD_cons_succ, List.length_cons,
          Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
        exact this

theorem act_len (act : Option (ℕ × Option ℕ)) (S : List (List ℕ)) :
    (applyAct act S).length = S.length := by
  unfold applyAct
  split <;> simp

/-- The real run. -/
def R (c : Code) (input : List ℕ) (t : ℕ) : Cfg := c.run input t
def stk (c : Code) (input : List ℕ) (k t : ℕ) : List ℕ := (R c input t).stk.getD k []
def actR (c : Code) (input : List ℕ) (t : ℕ) : Option ℕ × ℕ × Option (ℕ × Option ℕ) :=
  astep c.prog (R c input t).pc (R c input t).state (fun k => topIndex (stk c input k t))

theorem R_succ (c : Code) (input : List ℕ) (t : ℕ) :
    R c input (t + 1) = ⟨(actR c input t).1, (actR c input t).2.1,
      applyAct (actR c input t).2.2 (R c input t).stk⟩ := by
  unfold R Code.run
  rw [Function.iterate_succ_apply']
  exact step_eq _ _

theorem R_len (c : Code) (input : List ℕ) (t : ℕ) : (R c input t).stk.length = c.nstk := by
  induction t with
  | zero => simp [R, Code.run, Code.init]
  | succ t ih => rw [R_succ]; simp only [act_len]; exact ih

/-- The stack `k` after one step, by the action. -/
theorem stk_succ (c : Code) (input : List ℕ) (k t : ℕ) :
    stk c input k (t + 1) =
      match (actR c input t).2.2 with
      | none => stk c input k t
      | some (k0, some s) => if k0 = k ∧ k0 < c.nstk then s :: stk c input k t else stk c input k t
      | some (k0, none) =>
        if k0 = k ∧ k0 < c.nstk then (stk c input k t).tail else stk c input k t := by
  unfold stk
  rw [R_succ]
  simp only []
  unfold applyAct
  have hl := R_len c input t
  split
  · rfl
  · rename_i k0 s _
    rw [getD_set, hl]
    by_cases h : k0 = k ∧ k0 < c.nstk
    · obtain ⟨rfl, h2⟩ := h
      simp [h2]
    · simp [h]
  · rename_i k0 _
    rw [getD_set, hl]
    by_cases h : k0 = k ∧ k0 < c.nstk
    · obtain ⟨rfl, h2⟩ := h
      simp [h2]
    · simp [h]

theorem one_step (c : Code) (input : List ℕ) (k t : ℕ) :
    stk c input k (t + 1) = stk c input k t ∨
      stk c input k (t + 1) = (stk c input k t).tail ∨
      ∃ x, stk c input k (t + 1) = x :: stk c input k t := by
  rw [stk_succ]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

/-- The lowest `H` entries of a stack. -/
def bot (H : ℕ) (l : List ℕ) : List ℕ := l.drop (l.length - H)

theorem bot_full (l : List ℕ) : bot l.length l = l := by simp [bot]

theorem bot_step (H : ℕ) (S S' : List ℕ)
    (h : S' = S ∨ S' = S.tail ∨ ∃ x, S' = x :: S) (h1 : H ≤ S.length) (h2 : H ≤ S'.length) :
    bot H S' = bot H S := by
  rcases h with rfl | rfl | ⟨x, rfl⟩
  · rfl
  · cases S with
    | nil => rfl
    | cons y S =>
      unfold bot
      simp only [List.tail_cons, List.length_cons] at h2 ⊢
      rw [show S.length + 1 - H = (S.length - H) + 1 by omega, List.drop_succ_cons]
  · unfold bot
    rw [List.length_cons, show S.length + 1 - H = (S.length - H) + 1 by omega,
      List.drop_succ_cons]
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_5

theorem persist (c : Code) (input : List ℕ) (k H a : ℕ) : ∀ b, a ≤ b →
    (∀ u, a ≤ u → u ≤ b → H ≤ (stk c input k u).length) →
    bot H (stk c input k b) = bot H (stk c input k a) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; rfl
  | succ b hab ih =>
    intro h
    rw [bot_step H _ _ (one_step c input k b) (h b hab (Nat.le_succ b))
      (h (b + 1) (by omega) (Nat.le_refl _))]
    exact ih (fun u h1 h2 => h u h1 (by omega))

theorem height_succ_le (c : Code) (input : List ℕ) (k t : ℕ) :
    (stk c input k (t + 1)).length ≤ (stk c input k t).length + 1 := by
  rcases one_step c input k t with h | h | ⟨x, h⟩
  · rw [h]; omega
  · rw [h, List.length_tail]; omega
  · rw [h, List.length_cons]

/-- Where the top of a stack after a pop comes from: an earlier time with the same stack,
or the initial contents. -/
theorem origin (c : Code) (input : List ℕ) (k t : ℕ)
    (hpop : (stk c input k (t + 1)).length + 1 = (stk c input k t).length) :
    (∃ q, q ≤ t ∧ (stk c input k q).length = (stk c input k (t + 1)).length ∧
        stk c input k (t + 1) = stk c input k q ∧
        ∀ u, q ≤ u → u ≤ t → (stk c input k (t + 1)).length ≤ (stk c input k u).length) ∨
      ((∀ u, u ≤ t → (stk c input k (t + 1)).length ≤ (stk c input k u).length) ∧
        stk c input k (t + 1) = bot (stk c input k (t + 1)).length (stk c input k 0)) := by
  classical
  generalize hH : (stk c input k (t + 1)).length = H at hpop ⊢
  by_cases hex : ∃ u, u ≤ t ∧ (stk c input k u).length < H
  · left
    obtain ⟨u0, hu0, hlt0⟩ := hex
    have hP := Nat.findGreatest_spec (P := fun u => (stk c input k u).length < H) hu0 hlt0
    have hle := Nat.findGreatest_le (P := fun u => (stk c input k u).length < H) t
    have hgr : ∀ u, Nat.findGreatest (fun u => (stk c input k u).length < H) t < u → u ≤ t →
        ¬ (stk c input k u).length < H := fun u h1 h2 =>
      Nat.findGreatest_is_greatest (P := fun u => (stk c input k u).length < H) h1 h2
    generalize Nat.findGreatest (fun u => (stk c input k u).length < H) t = m at hP hle hgr
    have hmt : m < t := by
      rcases Nat.lt_or_ge m t with h | h
      · exact h
      · have : m = t := by omega
        rw [this] at hP
        omega
    have hq1 := hgr (m + 1) (by omega) (by omega)
    have hq2 := height_succ_le c input k m
    have hall : ∀ u, m + 1 ≤ u → u ≤ t + 1 → H ≤ (stk c input k u).length := by
      intro u h1 h2
      rcases Nat.lt_or_ge t u with h | h
      · have : u = t + 1 := by omega
        rw [this, hH]
      · have := hgr u (by omega) h
        omega
    have hp := persist c input k H (m + 1) (t + 1) (by omega) hall
    refine ⟨m + 1, by omega, by omega, ?_, fun u h1 h2 => hall u h1 (by omega)⟩
    have e1 : bot H (stk c input k (t + 1)) = stk c input k (t + 1) := by
      rw [← hH]; exact bot_full _
    have e2 : bot H (stk c input k (m + 1)) = stk c input k (m + 1) := by
      have : (stk c input k (m + 1)).length = H := by omega
      rw [← this]; exact bot_full _
    rw [e1, e2] at hp
    exact hp
  · right
    have hall : ∀ u, u ≤ t + 1 → H ≤ (stk c input k u).length := by
      intro u h2
      rcases Nat.lt_or_ge t u with h | h
      · have : u = t + 1 := by omega
        rw [this, hH]
      · by_contra hc
        exact hex ⟨u, h, by omega⟩
    refine ⟨fun u h => hall u (by omega), ?_⟩
    have hp := persist c input k H 0 (t + 1) (Nat.zero_le _) (fun u _ h2 => hall u h2)
    have e1 : bot H (stk c input k (t + 1)) = stk c input k (t + 1) := by
      rw [← hH]; exact bot_full _
    rw [e1] at hp
    exact hp

/-! ## Certificates -/

/-- A table over time: program counter, state, stack heights, top indices, and the pointer that
justifies the top after a pop (`none`: the initial contents). -/
structure Cert where
  pcF : ℕ → Option ℕ
  stF : ℕ → ℕ
  hF : ℕ → ℕ → ℕ
  tiF : ℕ → ℕ → ℕ
  qF : ℕ → Option ℕ

/-- The stack `k` of the initial configuration. -/
def stk0 (c : Code) (input : List ℕ) (k : ℕ) : List ℕ := (c.init input).stk.getD k []

/-- The top after the pop at time `t` on stack `k`. -/
def PopOK (c : Code) (input : List ℕ) (C : Cert) (t k : ℕ) : Prop :=
  (C.hF (t + 1) k = 0 ∧ C.tiF (t + 1) k = 0) ∨
    (0 < C.hF (t + 1) k ∧
      match C.qF t with
      | some q => q ≤ t ∧ C.hF q k = C.hF (t + 1) k ∧ C.tiF (t + 1) k = C.tiF q k ∧
          ∀ u, q ≤ u → u ≤ t → C.hF (t + 1) k ≤ C.hF u k
      | none => (∀ u, u ≤ t → C.hF (t + 1) k ≤ C.hF u k) ∧
          C.tiF (t + 1) k = topIndex (bot (C.hF (t + 1) k) (stk0 c input k)))

def Same (C : Cert) (t k : ℕ) : Prop :=
  C.hF (t + 1) k = C.hF t k ∧ C.tiF (t + 1) k = C.tiF t k

/-- Stack `k` at time `t + 1`, given the action of step `t`. -/
def StackOK (c : Code) (input : List ℕ) (C : Cert) (t k : ℕ) (act : Option (ℕ × Option ℕ)) :
    Prop :=
  match act with
  | none => Same C t k
  | some (k0, some s) =>
    if k0 = k ∧ k0 < c.nstk then C.hF (t + 1) k = C.hF t k + 1 ∧ C.tiF (t + 1) k = s + 1
    else Same C t k
  | some (k0, none) =>
    if k0 = k ∧ k0 < c.nstk then C.hF (t + 1) k = C.hF t k - 1 ∧ PopOK c input C t k
    else Same C t k

/-- The certificate describes an accepting run of `T` steps. -/
def Valid (c : Code) (input : List ℕ) (T : ℕ) (C : Cert) : Prop :=
  C.pcF 0 = some c.pc₀ ∧ C.stF 0 = c.state₀ ∧
  (∀ k, C.hF 0 k = (stk0 c input k).length ∧ C.tiF 0 k = topIndex (stk0 c input k)) ∧
  (∀ t, t < T →
    C.pcF (t + 1) = (astep c.prog (C.pcF t) (C.stF t) (C.tiF t)).1 ∧
    C.stF (t + 1) = (astep c.prog (C.pcF t) (C.stF t) (C.tiF t)).2.1 ∧
    ∀ k, StackOK c input C t k (astep c.prog (C.pcF t) (C.stF t) (C.tiF t)).2.2) ∧
  C.pcF T = none ∧ C.hF T c.kout = 1 ∧ C.tiF T c.kout = 2

/-- The certificate agrees with the real run at time `t`. -/
def Inv (c : Code) (input : List ℕ) (C : Cert) (t : ℕ) : Prop :=
  C.pcF t = (R c input t).pc ∧ C.stF t = (R c input t).state ∧
    ∀ k, C.hF t k = (stk c input k t).length ∧ C.tiF t k = topIndex (stk c input k t)

theorem stk_zero (c : Code) (input : List ℕ) (k : ℕ) : stk c input k 0 = stk0 c input k := rfl

theorem topIndex_eq_two (l : List ℕ) (h1 : l.length = 1) (h2 : topIndex l = 2) : l = [1] := by
  match l, h1 with
  | [a], _ =>
    have : a + 1 = 2 := h2
    have : a = 1 := by omega
    rw [this]

theorem valid_inv (c : Code) (input : List ℕ) (T : ℕ) (C : Cert) (hV : Valid c input T C) :
    ∀ t, t ≤ T → ∀ u, u ≤ t → Inv c input C u := by
  obtain ⟨h0pc, h0st, h0k, hstep, _⟩ := hV
  intro t
  induction t with
  | zero =>
    intro _ u hu
    have : u = 0 := by omega
    rw [this]
    exact ⟨h0pc, h0st, fun k => h0k k⟩
  | succ t ih =>
    intro ht u hu
    have ihh := ih (by omega)
    rcases Nat.lt_or_ge u (t + 1) with hlt | hge
    · exact ihh u (by omega)
    have hu' : u = t + 1 := by omega
    rw [hu']
    obtain ⟨ipc, ist, ik⟩ := ihh t (Nat.le_refl t)
    obtain ⟨s1, s2, s3⟩ := hstep t (by omega)
    have hti : C.tiF t = fun k => topIndex (stk c input k t) := funext (fun k => (ik k).2)
    have hact : astep c.prog (C.pcF t) (C.stF t) (C.tiF t) = actR c input t := by
      unfold actR
      rw [ipc, ist, hti]
    rw [hact] at s1 s2 s3
    have hR := R_succ c input t
    refine ⟨by rw [s1, hR], by rw [s2, hR], fun k => ?_⟩
    have hs := stk_succ c input k t
    have hk := s3 k
    unfold StackOK at hk
    generalize (actR c input t).2.2 = act at hs hk
    match act, hs, hk with
    | none, hs, hk =>
      simp only [] at hs
      rw [hs, hk.1, hk.2]
      exact ik k
    | some (k0, some s), hs, hk =>
      simp only [] at hs hk
      by_cases hc : k0 = k ∧ k0 < c.nstk
      · rw [ifp _ _ hc] at hs hk
        rw [hs, hk.1, hk.2, (ik k).1]
        exact ⟨rfl, rfl⟩
      · rw [ifn _ _ hc] at hs hk
        rw [hs, hk.1, hk.2]
        exact ik k
    | some (k0, none), hs, hk =>
      simp only [] at hs hk
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs hk
        rw [hs, hk.1, hk.2]
        exact ik k
      rw [ifp _ _ hc] at hs hk
      obtain ⟨hh, hpop⟩ := hk
      have hlen : C.hF (t + 1) k = (stk c input k (t + 1)).length := by
        rw [hh, hs, List.length_tail, (ik k).1]
      refine ⟨hlen, ?_⟩
      rcases hpop with ⟨hz, htz⟩ | ⟨hpos, hq⟩
      · rw [htz]
        have : stk c input k (t + 1) = [] := List.length_eq_zero_iff.mp (by omega)
        rw [this]
        rfl
      · have hreal : ∀ u, u ≤ t → C.hF u k = (stk c input k u).length :=
          fun u hu => ((ihh u hu).2.2 k).1
        have e1 : bot (C.hF (t + 1) k) (stk c input k (t + 1)) = stk c input k (t + 1) := by
          rw [hlen]; exact bot_full _
        cases hqv : C.qF t with
        | some q =>
          rw [hqv] at hq
          obtain ⟨hqt, hqh, hqti, hqall⟩ := hq
          have hp := persist c input k (C.hF (t + 1) k) q (t + 1) (by omega) (fun u h1 h2 => by
            rcases Nat.lt_or_ge t u with h | h
            · have : u = t + 1 := by omega
              rw [this, hlen]
            · rw [← hreal u h]
              exact hqall u h1 h)
          have e2 : bot (C.hF (t + 1) k) (stk c input k q) = stk c input k q := by
            rw [← hqh, hreal q hqt]; exact bot_full _
          rw [e1, e2] at hp
          rw [hqti, hp]
          exact ((ihh q hqt).2.2 k).2
        | none =>
          rw [hqv] at hq
          obtain ⟨hqall, hqti⟩ := hq
          have hp := persist c input k (C.hF (t + 1) k) 0 (t + 1) (Nat.zero_le _)
            (fun u _ h2 => by
              rcases Nat.lt_or_ge t u with h | h
              · have : u = t + 1 := by omega
                rw [this, hlen]
              · rw [← hreal u h]
                exact hqall u h)
          rw [e1, stk_zero] at hp
          rw [hqti, hp]

/-- `q` is a pointer for the pop at time `t`. -/
def PQ (c : Code) (input : List ℕ) (t q : ℕ) : Prop :=
  ∃ k, (actR c input t).2.2 = some (k, none) ∧ q ≤ t ∧
    (stk c input k q).length = (stk c input k (t + 1)).length ∧
    stk c input k (t + 1) = stk c input k q ∧
    ∀ u, q ≤ u → u ≤ t → (stk c input k (t + 1)).length ≤ (stk c input k u).length

open Classical in
/-- The pointer of the real run at a pop. -/
noncomputable def realQ (c : Code) (input : List ℕ) (t : ℕ) : Option ℕ :=
  if h : ∃ q, PQ c input t q then some (Classical.choose h) else none

/-- The certificate of the real run. -/
noncomputable def realC (c : Code) (input : List ℕ) : Cert where
  pcF t := (R c input t).pc
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_6
  stF t := (R c input t).state
  hF t k := (stk c input k t).length
  tiF t k := topIndex (stk c input k t)
  qF t := realQ c input t

theorem real_valid (c : Code) (input : List ℕ) (T : ℕ) (h : c.outputsWithin input T [1]) :
    Valid c input T (realC c input) := by
  refine ⟨rfl, rfl, fun k => ⟨rfl, rfl⟩, fun t _ => ?_, h.1, ?_, ?_⟩
  · have hR := R_succ c input t
    refine ⟨by show (R c input (t + 1)).pc = _; rw [hR]; rfl,
      by show (R c input (t + 1)).state = _; rw [hR]; rfl, fun k => ?_⟩
    show StackOK c input (realC c input) t k (actR c input t).2.2
    have hs := stk_succ c input k t
    unfold StackOK
    generalize hact : (actR c input t).2.2 = act at hs
    match act, hs, hact with
    | none, hs, _ =>
      simp only [] at hs
      exact ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl,
        by show topIndex (stk c input k (t + 1)) = _; rw [hs]; rfl⟩
    | some (k0, some s), hs, _ =>
      simp only [] at hs ⊢
      by_cases hc : k0 = k ∧ k0 < c.nstk
      · rw [ifp _ _ hc] at hs ⊢
        exact ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl,
          by show topIndex (stk c input k (t + 1)) = _; rw [hs]; rfl⟩
      · rw [ifn _ _ hc] at hs ⊢
        exact ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl,
          by show topIndex (stk c input k (t + 1)) = _; rw [hs]; rfl⟩
    | some (k0, none), hs, hact =>
      simp only [] at hs ⊢
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs ⊢
        exact ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl,
          by show topIndex (stk c input k (t + 1)) = _; rw [hs]; rfl⟩
      rw [ifp _ _ hc] at hs ⊢
      obtain ⟨rfl, _⟩ := hc
      refine ⟨by show (stk c input k0 (t + 1)).length = _; rw [hs, List.length_tail]; rfl, ?_⟩
      show (_ ∧ _) ∨ (0 < (stk c input k0 (t + 1)).length ∧ _)
      rcases Nat.eq_zero_or_pos (stk c input k0 (t + 1)).length with hz | hpos
      · left
        refine ⟨hz, ?_⟩
        show topIndex (stk c input k0 (t + 1)) = 0
        rw [List.length_eq_zero_iff.mp hz]
        rfl
      · right
        refine ⟨hpos, ?_⟩
        have hpl : (stk c input k0 (t + 1)).length + 1 = (stk c input k0 t).length := by
          rw [hs, List.length_tail] at hpos ⊢
          omega
        show match realQ c input t with
          | some q => q ≤ t ∧ (stk c input k0 q).length = (stk c input k0 (t + 1)).length ∧
              topIndex (stk c input k0 (t + 1)) = topIndex (stk c input k0 q) ∧
              ∀ u, q ≤ u → u ≤ t → (stk c input k0 (t + 1)).length ≤ (stk c input k0 u).length
          | none => (∀ u, u ≤ t → (stk c input k0 (t + 1)).length ≤ (stk c input k0 u).length) ∧
              topIndex (stk c input k0 (t + 1))
                = topIndex (bot (stk c input k0 (t + 1)).length (stk0 c input k0))
        by_cases hex : ∃ q, PQ c input t q
        · have hq : realQ c input t = some (Classical.choose hex) := by
            simp [realQ, hex]
          rw [hq]
          obtain ⟨k', hk', h1, h2, h3, h4⟩ := Classical.choose_spec hex
          have hkk : k' = k0 := by
            rw [hact] at hk'
            injection hk' with hk'
            injection hk' with hk'
            exact hk'.symm
          subst hkk
          exact ⟨h1, h2, by rw [h3], h4⟩
        · have hq : realQ c input t = none := by
            simp [realQ, hex]
          rw [hq]
          rcases origin c input k0 t hpl with ⟨q, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
          · exact absurd ⟨q, k0, hact, h1, h2, h3, h4⟩ hex
          · exact ⟨h1, by rw [← stk_zero, ← h2]⟩
  · show (stk c input c.kout T).length = 1
    have : stk c input c.kout T = [1] := h.2
    rw [this]; rfl
  · show topIndex (stk c input c.kout T) = 2
    have : stk c input c.kout T = [1] := h.2
    rw [this]; rfl

/-- The core of Meyer's collapse on the micro-instruction machine: an accepting run of `T`
steps exists exactly when a valid certificate does. -/
theorem meyer_core (c : Code) (input : List ℕ) (T : ℕ) :
    (∃ C : Cert, Valid c input T C) ↔ c.outputsWithin input T [1] := by
  constructor
  · rintro ⟨C, hV⟩
    obtain ⟨ipc, _, ik⟩ := valid_inv c input T C hV T (Nat.le_refl T) T (Nat.le_refl T)
    obtain ⟨_, _, _, _, f1, f2, f3⟩ := hV
    refine ⟨by show (R c input T).pc = none; rw [← ipc]; exact f1, ?_⟩
    show stk c input c.kout T = [1]
    exact topIndex_eq_two _ (by rw [← (ik c.kout).1]; exact f2) (by rw [← (ik c.kout).2]; exact f3)
  · intro h
    exact ⟨realC c input, real_valid c input T h⟩

/-! ## A certificate without pointers: the whole stack contents

The second form gives every entry of every stack at every time. All conditions are then
between times `t` and `t + 1` at one position, under a universal quantifier over the position.
This is the form meant for the second-level verifier: the certificate functions are read
directly off the configuration at time `t`. -/

/-- Entry `j` of a stack, counted from the bottom. -/
def el (S : List ℕ) (j : ℕ) : ℕ := S.reverse.getD j 0

theorem el_cons_lt (x : ℕ) (S : List ℕ) (j : ℕ) (h : j < S.length) : el (x :: S) j = el S j := by
  unfold el
  rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_reverse]; exact h)]

theorem el_cons_top (x : ℕ) (S : List ℕ) : el (x :: S) S.length = x := by
  unfold el
  rw [List.reverse_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_reverse]), List.length_reverse, Nat.sub_self]
  rfl

theorem el_tail (S : List ℕ) (j : ℕ) (h : j < S.length - 1) : el S.tail j = el S j := by
  cases S with
  | nil => rfl
  | cons y S =>
    rw [List.tail_cons]
    exact (el_cons_lt y S j (by simpa using h)).symm

theorem topIndex_el (S : List ℕ) :
    topIndex S = if S.length = 0 then 0 else el S (S.length - 1) + 1 := by
  cases S with
  | nil => rfl
  | cons a S =>
    rw [ifn _ _ (by simp)]
    show a + 1 = el (a :: S) (S.length + 1 - 1) + 1
    rw [Nat.add_sub_cancel, el_cons_top]

structure Cert2 where
  pcF : ℕ → Option ℕ
  stF : ℕ → ℕ
  hF : ℕ → ℕ → ℕ
  symF : ℕ → ℕ → ℕ → ℕ

/-- The top index of stack `k` at time `t`, read off the certificate. -/
def tiOf (C : Cert2) (t k : ℕ) : ℕ :=
  if C.hF t k = 0 then 0 else C.symF t k (C.hF t k - 1) + 1

/-- The entries below `m` of stack `k` do not change from `t` to `t + 1`. -/
def Keep (C : Cert2) (t k m : ℕ) : Prop := ∀ j, j < m → C.symF (t + 1) k j = C.symF t k j

def StackOK2 (c : Code) (C : Cert2) (t k : ℕ) (act : Option (ℕ × Option ℕ)) : Prop :=
  match act with
  | none => C.hF (t + 1) k = C.hF t k ∧ Keep C t k (C.hF t k)
  | some (k0, some s) =>
    if k0 = k ∧ k0 < c.nstk then
      C.hF (t + 1) k = C.hF t k + 1 ∧ C.symF (t + 1) k (C.hF t k) = s ∧ Keep C t k (C.hF t k)
    else C.hF (t + 1) k = C.hF t k ∧ Keep C t k (C.hF t k)
  | some (k0, none) =>
    if k0 = k ∧ k0 < c.nstk then C.hF (t + 1) k = C.hF t k - 1 ∧ Keep C t k (C.hF t k - 1)
    else C.hF (t + 1) k = C.hF t k ∧ Keep C t k (C.hF t k)

def Valid2 (c : Code) (input : List ℕ) (T : ℕ) (C : Cert2) : Prop :=
  C.pcF 0 = some c.pc₀ ∧ C.stF 0 = c.state₀ ∧
  (∀ k, C.hF 0 k = (stk0 c input k).length ∧
    ∀ j, j < (stk0 c input k).length → C.symF 0 k j = el (stk0 c input k) j) ∧
  (∀ t, t < T →
    C.pcF (t + 1) = (astep c.prog (C.pcF t) (C.stF t) (tiOf C t)).1 ∧
    C.stF (t + 1) = (astep c.prog (C.pcF t) (C.stF t) (tiOf C t)).2.1 ∧
    ∀ k, StackOK2 c C t k (astep c.prog (C.pcF t) (C.stF t) (tiOf C t)).2.2) ∧
  C.pcF T = none ∧ C.hF T c.kout = 1 ∧ C.symF T c.kout 0 = 1

def Inv2 (c : Code) (input : List ℕ) (C : Cert2) (t : ℕ) : Prop :=
  C.pcF t = (R c input t).pc ∧ C.stF t = (R c input t).state ∧
    ∀ k, C.hF t k = (stk c input k t).length ∧
      ∀ j, j < (stk c input k t).length → C.symF t k j = el (stk c input k t) j

theorem inv2_ti (c : Code) (input : List ℕ) (C : Cert2) (t : ℕ) (h : Inv2 c input C t) :
    tiOf C t = fun k => topIndex (stk c input k t) := by
  funext k
  obtain ⟨_, _, hk⟩ := h
  unfold tiOf
  rw [topIndex_el, (hk k).1]
  by_cases hz : (stk c input k t).length = 0
  · rw [ifp _ _ hz, ifp _ _ hz]
  · rw [ifn _ _ hz, ifn _ _ hz, (hk k).2 _ (by omega)]

theorem valid2_inv (c : Code) (input : List ℕ) (T : ℕ) (C : Cert2) (hV : Valid2 c input T C) :
    ∀ t, t ≤ T → Inv2 c input C t := by
  obtain ⟨h0pc, h0st, h0k, hstep, _⟩ := hV
  intro t
  induction t with
  | zero => intro _; exact ⟨h0pc, h0st, fun k => h0k k⟩
  | succ t ih =>
    intro ht
    have hI := ih (by omega)
    obtain ⟨ipc, ist, ik⟩ := hI
    obtain ⟨s1, s2, s3⟩ := hstep t (by omega)
    have hact : astep c.prog (C.pcF t) (C.stF t) (tiOf C t) = actR c input t := by
      unfold actR
      rw [ipc, ist, inv2_ti c input C t ⟨ipc, ist, ik⟩]
    rw [hact] at s1 s2 s3
    have hR := R_succ c input t
    refine ⟨by rw [s1, hR], by rw [s2, hR], fun k => ?_⟩
    have hs := stk_succ c input k t
    have hk := s3 k
    unfold StackOK2 at hk
    generalize (actR c input t).2.2 = act at hs hk
    have same : stk c input k (t + 1) = stk c input k t →
        C.hF (t + 1) k = C.hF t k ∧ Keep C t k (C.hF t k) →
        C.hF (t + 1) k = (stk c input k (t + 1)).length ∧
          ∀ j, j < (stk c input k (t + 1)).length →
            C.symF (t + 1) k j = el (stk c input k (t + 1)) j := by
      intro hs hk
      rw [hs, hk.1]
      refine ⟨(ik k).1, fun j hj => ?_⟩
      rw [hk.2 j (by rw [(ik k).1]; exact hj)]
      exact (ik k).2 j hj
    match act, hs, hk with
    | none, hs, hk => exact same hs hk
    | some (k0, some s), hs, hk =>
      simp only [] at hs hk
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs hk
        exact same hs hk
      rw [ifp _ _ hc] at hs hk
      obtain ⟨hh, hsym, hkeep⟩ := hk
      rw [hs, hh, (ik k).1]
      refine ⟨rfl, fun j hj => ?_⟩
      rw [List.length_cons] at hj
      rcases Nat.lt_or_ge j (stk c input k t).length with hlt | hge
      · rw [el_cons_lt s _ j hlt, hkeep j (by rw [(ik k).1]; exact hlt)]
        exact (ik k).2 j hlt
      · have : j = (stk c input k t).length := by omega
        rw [this, el_cons_top, ← (ik k).1]
        exact hsym
    | some (k0, none), hs, hk =>
      simp only [] at hs hk
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs hk
        exact same hs hk
      rw [ifp _ _ hc] at hs hk
      obtain ⟨hh, hkeep⟩ := hk
      rw [hs, hh, (ik k).1, List.length_tail]
      refine ⟨rfl, fun j hj => ?_⟩
      rw [el_tail _ j hj, hkeep j (by rw [(ik k).1]; exact hj)]
      exact (ik k).2 j (by omega)

/-- The certificate of the real run. -/
def realC2 (c : Code) (input : List ℕ) : Cert2 where
  pcF t := (R c input t).pc
  stF t := (R c input t).state
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_7
  hF t k := (stk c input k t).length
  symF t k j := el (stk c input k t) j

theorem real_inv2 (c : Code) (input : List ℕ) (t : ℕ) : Inv2 c input (realC2 c input) t :=
  ⟨rfl, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

theorem real_valid2 (c : Code) (input : List ℕ) (T : ℕ) (h : c.outputsWithin input T [1]) :
    Valid2 c input T (realC2 c input) := by
  have hout : stk c input c.kout T = [1] := h.2
  refine ⟨rfl, rfl, fun k => ⟨rfl, fun _ _ => rfl⟩, fun t _ => ?_, h.1, ?_, ?_⟩
  · have hact : astep c.prog ((realC2 c input).pcF t) ((realC2 c input).stF t)
        (tiOf (realC2 c input) t) = actR c input t := by
      unfold actR
      rw [inv2_ti c input _ t (real_inv2 c input t)]
      rfl
    rw [hact]
    have hR := R_succ c input t
    refine ⟨by show (R c input (t + 1)).pc = _; rw [hR],
      by show (R c input (t + 1)).state = _; rw [hR], fun k => ?_⟩
    have hs := stk_succ c input k t
    unfold StackOK2
    generalize (actR c input t).2.2 = act at hs
    have same : stk c input k (t + 1) = stk c input k t →
        (realC2 c input).hF (t + 1) k = (realC2 c input).hF t k ∧
          Keep (realC2 c input) t k ((realC2 c input).hF t k) := by
      intro hs
      refine ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl, fun j _ => ?_⟩
      show el (stk c input k (t + 1)) j = _
      rw [hs]; rfl
    match act, hs with
    | none, hs => exact same hs
    | some (k0, some s), hs =>
      simp only [] at hs ⊢
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs ⊢
        exact same hs
      rw [ifp _ _ hc] at hs ⊢
      refine ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl, ?_, fun j hj => ?_⟩
      · show el (stk c input k (t + 1)) (stk c input k t).length = s
        rw [hs, el_cons_top]
      · show el (stk c input k (t + 1)) j = el (stk c input k t) j
        rw [hs, el_cons_lt s _ j hj]
    | some (k0, none), hs =>
      simp only [] at hs ⊢
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs ⊢
        exact same hs
      rw [ifp _ _ hc] at hs ⊢
      refine ⟨by show (stk c input k (t + 1)).length = _; rw [hs, List.length_tail]; rfl,
        fun j hj => ?_⟩
      show el (stk c input k (t + 1)) j = el (stk c input k t) j
      rw [hs, el_tail _ j hj]
  · show (stk c input c.kout T).length = 1
    rw [hout]; rfl
  · show el (stk c input c.kout T) 0 = 1
    rw [hout]; rfl

/-- The pointer-free core: an accepting run of `T` steps exists exactly when a valid
certificate of the second form does. -/
theorem meyer_core2 (c : Code) (input : List ℕ) (T : ℕ) :
    (∃ C : Cert2, Valid2 c input T C) ↔ c.outputsWithin input T [1] := by
  constructor
  · rintro ⟨C, hV⟩
    obtain ⟨ipc, _, ik⟩ := valid2_inv c input T C hV T (Nat.le_refl T)
    obtain ⟨_, _, _, _, f1, f2, f3⟩ := hV
    refine ⟨by show (R c input T).pc = none; rw [← ipc]; exact f1, ?_⟩
    show stk c input c.kout T = [1]
    have hl : (stk c input c.kout T).length = 1 := by rw [← (ik c.kout).1]; exact f2
    have he := (ik c.kout).2 0 (by omega)
    rw [f3] at he
    match hS : stk c input c.kout T, hl with
    | [a], _ =>
      rw [hS] at he
      have : a = 1 := he.symm
      rw [this]
  · intro h
    exact ⟨realC2 c input, real_valid2 c input T h⟩

/-! ## Binary words -/

/-- The number of a word, least significant bit first. -/
def num : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * num w

/-- The `W` low bits of a number. -/
def binW : ℕ → ℕ → List Bool
  | 0, _ => []
  | W + 1, n => decide (n % 2 = 1) :: binW W (n / 2)

theorem binW_length : ∀ (W n : ℕ), (binW W n).length = W
  | 0, _ => rfl
  | W + 1, n => by rw [binW, List.length_cons, binW_length W]

theorem num_lt : ∀ w : List Bool, num w < 2 ^ w.length
  | [] => by simp [num]
  | b :: w => by
    have := num_lt w
    rw [num, List.length_cons, pow_succ]
    split <;> omega

theorem num_binW : ∀ (W n : ℕ), n < 2 ^ W → num (binW W n) = n
  | 0, n, h => by
    rw [pow_zero] at h
    show 0 = n
    omega
  | W + 1, n, h => by
    rw [pow_succ] at h
    rw [binW, num, num_binW W (n / 2) (by omega)]
    by_cases hp : n % 2 = 1
    · simp only [hp, decide_true, ite_true]; omega
    · simp only [hp, decide_false]; simp; omega

theorem binW_num : ∀ w : List Bool, binW w.length (num w) = w
  | [] => rfl
  | b :: w => by
    rw [List.length_cons, binW, num]
    cases b
    · have h1 : (0 + 2 * num w) % 2 = 0 := by omega
      have h2 : (0 + 2 * num w) / 2 = num w := by omega
      simp only [Bool.false_eq_true, ite_false, h1, h2, binW_num w]
      simp
    · have h1 : (1 + 2 * num w) % 2 = 1 := by omega
      have h2 : (1 + 2 * num w) / 2 = num w := by omega
      simp only [ite_true, h1, h2, binW_num w]
      simp

theorem num_inj (a b : List Bool) (hl : a.length = b.length) (h : num a = num b) : a = b := by
  rw [← binW_num a, ← binW_num b, hl, h]

def succW : List Bool → List Bool
  | [] => []
  | false :: w => true :: w
  | true :: w => false :: succW w

def predW : List Bool → List Bool
  | [] => []
  | true :: w => false :: w
  | false :: w => true :: predW w

theorem succW_length : ∀ w : List Bool, (succW w).length = w.length
  | [] => rfl
  | false :: w => rfl
  | true :: w => by rw [succW, List.length_cons, List.length_cons, succW_length w]

theorem predW_length : ∀ w : List Bool, (predW w).length = w.length
  | [] => rfl
  | true :: w => rfl
  | false :: w => by rw [predW, List.length_cons, List.length_cons, predW_length w]

theorem num_succW : ∀ w : List Bool, num (succW w) ≠ 0 → num (succW w) = num w + 1
  | [], h => absurd rfl h
  | false :: w, _ => by simp [succW, num]; omega
  | true :: w, h => by
    have h' : num (succW w) ≠ 0 := by
      intro h0
      apply h
      simp [succW, num, h0]
    have := num_succW w h'
    simp only [succW, num, Bool.false_eq_true, ite_false, ite_true, this]
    omega

theorem num_predW : ∀ w : List Bool, num w ≠ 0 → num (predW w) + 1 = num w
  | [], h => absurd rfl h
  | true :: w, _ => by simp [predW, num]; omega
  | false :: w, h => by
    have h' : num w ≠ 0 := by
      intro h0
      apply h
      simp [num, h0]
    have := num_predW w h'
    simp only [predW, num, Bool.false_eq_true, ite_false, ite_true]
    omega

/-- The predecessor, zero staying zero. -/
def pred0 (w : List Bool) : List Bool := if num w = 0 then w else predW w

theorem pred0_length (w : List Bool) : (pred0 w).length = w.length := by
  unfold pred0
  split
  · rfl
  · exact predW_length w

theorem num_pred0 (w : List Bool) : num (pred0 w) = num w - 1 := by
  unfold pred0
  split
  · rename_i h; rw [h]
  · rename_i h
    have := num_predW w h
    omega

/-! ## A certificate read off a bit oracle

`β f t k j i` is bit `i` of field `f` at the time word `t`, stack `k`, position word `j`.
Fields: 0 the program counter plus one (0 for halted), 1 the state, 2 the height of the stack
(a word of `W2` bits), 3 the stack entry. Fields 0, 1, 3 are small: their value is the number
of true bits among the first `Bc`. -/

def sv (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Bc f : ℕ) (t : List Bool) (k : ℕ)
    (j : List Bool) : ℕ :=
  ((List.range Bc).filter (fun i => β f t k j i)).length

def wv (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 f : ℕ) (t : List Bool) (k : ℕ) :
    List Bool :=
  (List.range W2).map (fun i => β f t k [] i)

def decPc : ℕ → Option ℕ
  | 0 => none
  | m + 1 => some m

def encPc : Option ℕ → ℕ
  | none => 0
  | some m => m + 1

theorem decPc_encPc (p : Option ℕ) : decPc (encPc p) = p := by cases p <;> rfl

/-- The certificate the oracle stands for. -/
def certOf (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W W2 Bc nstk : ℕ) : Cert2 where
  pcF t := decPc (sv β Bc 0 (binW W t) 0 [])
  stF t := sv β Bc 1 (binW W t) 0 []
  hF t k := if k < nstk then num (wv β W2 2 (binW W t) k) else 0
  symF t k j := if k < nstk then sv β Bc 3 (binW W t) k (binW W2 j) else 0

/-- The top index of stack `k` at the time word `t`, read off the oracle. -/
def tiW (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc nstk : ℕ) (t : List Bool)
    (k : ℕ) : ℕ :=
  if k < nstk then
    (if num (wv β W2 2 t k) = 0 then 0 else sv β Bc 3 t k (pred0 (wv β W2 2 t k)) + 1)
  else 0

/-- The check at time zero, with one position `u` of the input stack. -/
def ChkInit (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (W W2 Bc : ℕ) (u : ℕ) : Prop :=
  sv β Bc 0 (binW W 0) 0 [] = c.pc₀ + 1 ∧ sv β Bc 1 (binW W 0) 0 [] = c.state₀ ∧
    ∀ k, k < c.nstk →
      if k = c.kin then wv β W2 2 (binW W 0) k = binW W2 input.length ∧
        (u < input.length → sv β Bc 3 (binW W 0) k (binW W2 u) = el input u)
      else wv β W2 2 (binW W 0) k = binW W2 0

/-- The check of the step from the time word `t`, at one position word `j`. -/
def ChkStep (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool) : Prop :=
  num (succW t) ≠ 0 →
    sv β Bc 0 (succW t) 0 [] = encPc (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
      (tiW β W2 Bc c.nstk t)).1 ∧
    sv β Bc 1 (succW t) 0 [] = (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
      (tiW β W2 Bc c.nstk t)).2.1 ∧
    ∀ k, k < c.nstk →
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_8
      match (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
        (tiW β W2 Bc c.nstk t)).2.2 with
      | none => wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j
      | some (k0, some s) =>
        if k0 = k then
          wv β W2 2 (succW t) k = succW (wv β W2 2 t k) ∧ num (wv β W2 2 (succW t) k) ≠ 0 ∧
            (j = wv β W2 2 t k → sv β Bc 3 (succW t) k j = s) ∧
            (j ≠ wv β W2 2 t k → sv β Bc 3 (succW t) k j = sv β Bc 3 t k j)
        else wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j
      | some (k0, none) =>
        if k0 = k then
          wv β W2 2 (succW t) k = pred0 (wv β W2 2 t k) ∧
            (j ≠ pred0 (wv β W2 2 t k) → sv β Bc 3 (succW t) k j = sv β Bc 3 t k j)
        else wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j

/-- The check at the last time. -/
def ChkFinal (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W W2 Bc : ℕ) : Prop :=
  sv β Bc 0 (binW W (2 ^ W - 1)) 0 [] = 0 ∧ c.kout < c.nstk ∧
    wv β W2 2 (binW W (2 ^ W - 1)) c.kout = binW W2 1 ∧
    sv β Bc 3 (binW W (2 ^ W - 1)) c.kout (binW W2 0) = 1

theorem wv_length (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 f : ℕ) (t : List Bool)
    (k : ℕ) : (wv β W2 f t k).length = W2 := by
  unfold wv; rw [List.length_map, List.length_range]

theorem stk0_eq (c : Code) (input : List ℕ) (k : ℕ) :
    stk0 c input k = if c.kin = k ∧ c.kin < c.nstk then input else [] := by
  unfold stk0 Code.init
  simp only []
  rw [getD_set, List.length_replicate]
  split
  · rfl
  · rw [List.getD_eq_getElem?_getD]
    by_cases h : k < c.nstk
    · simp [h]
    · simp [h]

/-- Soundness of the check: if all checks pass, the oracle's certificate is valid. -/
theorem chk_sound (c : Code) (input : List ℕ)
    (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W W2 Bc : ℕ) (hW2 : 1 ≤ W2)
    (hin : input.length < 2 ^ W2)
    (hall : ∀ (t j : List Bool) (u : ℕ), t.length = W → j.length = W2 →
      ChkInit c input β W W2 Bc u ∧ ChkStep c β W2 Bc t j ∧ ChkFinal c β W W2 Bc) :
    Valid2 c input (2 ^ W - 1) (certOf β W W2 Bc c.nstk) := by
  have hI : ∀ u, ChkInit c input β W W2 Bc u := fun u =>
    (hall (binW W 0) (binW W2 0) u (binW_length _ _) (binW_length _ _)).1
  have hF : ChkFinal c β W W2 Bc :=
    (hall (binW W 0) (binW W2 0) 0 (binW_length _ _) (binW_length _ _)).2.2
  have hpos : 0 < 2 ^ W := Nat.pow_pos (by norm_num)
  have h2pos : 1 < 2 ^ W2 := Nat.one_lt_two_pow (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show decPc (sv β Bc 0 (binW W 0) 0 []) = _
    rw [(hI 0).1]; rfl
  · exact (hI 0).2.1
  · intro k
    rw [stk0_eq]
    show (if k < c.nstk then num (wv β W2 2 (binW W 0) k) else 0) = _ ∧ ∀ j, _ →
      (if k < c.nstk then sv β Bc 3 (binW W 0) k (binW W2 j) else 0) = _
    by_cases hk : k < c.nstk
    · rw [ifp _ _ hk]
      have h3 := (hI 0).2.2 k hk
      by_cases hkin : k = c.kin
      · rw [ifp _ _ hkin] at h3
        rw [ifp _ _ (show c.kin = k ∧ c.kin < c.nstk from ⟨hkin.symm, hkin ▸ hk⟩), h3.1,
          num_binW _ _ hin]
        refine ⟨rfl, fun j hj => ?_⟩
        rw [ifp _ _ hk]
        have h4 := (hI j).2.2 k hk
        rw [ifp _ _ hkin] at h4
        exact h4.2 hj
      · rw [ifn _ _ hkin] at h3
        rw [ifn _ _ (show ¬ (c.kin = k ∧ c.kin < c.nstk) from fun h => hkin h.1.symm), h3,
          num_binW _ _ (by omega)]
        exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · rw [ifn _ _ hk, ifn _ _ (show ¬ (c.kin = k ∧ c.kin < c.nstk) from fun h => hk (h.1 ▸ h.2))]
      exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · intro t ht
    have hnt : num (binW W t) = t := num_binW W t (by omega)
    have hsn : num (succW (binW W t)) ≠ 0 := by
      intro h0
      have e : succW (binW W t) = binW W 0 :=
        num_inj _ _ (by rw [succW_length, binW_length, binW_length])
          (by rw [h0, num_binW W 0 hpos])
      -- the successor of a word that is not all ones is not zero
      have key : ∀ w : List Bool, num (succW w) = 0 → num w + 1 = 2 ^ w.length := by
        intro w
        induction w with
        | nil => intro _; rfl
        | cons b w ih =>
          cases b
          · intro h; simp [succW, num] at h
          · intro h
            have h' : num (succW w) = 0 := by
              simp only [succW, num, Bool.false_eq_true, ite_false] at h; omega
            have := ih h'
            simp only [num, ite_true, List.length_cons, pow_succ]
            omega
      have := key (binW W t) h0
      rw [hnt, binW_length] at this
      omega
    have hst : succW (binW W t) = binW W (t + 1) := by
      have h1 := num_succW _ hsn
      rw [hnt] at h1
      have h2 := binW_num (succW (binW W t))
      rw [succW_length, binW_length, h1] at h2
      exact h2.symm
    have hti : tiOf (certOf β W W2 Bc c.nstk) t = tiW β W2 Bc c.nstk (binW W t) := by
      funext k
      unfold tiOf tiW
      show (if (if k < c.nstk then num (wv β W2 2 (binW W t) k) else 0) = 0 then 0
        else (if k < c.nstk then sv β Bc 3 (binW W t) k
          (binW W2 ((if k < c.nstk then num (wv β W2 2 (binW W t) k) else 0) - 1)) else 0) + 1) = _
      by_cases hk : k < c.nstk
      · rw [ifp _ _ hk, ifp _ _ hk, ifp _ _ hk]
        have e : binW W2 (num (wv β W2 2 (binW W t) k) - 1) = pred0 (wv β W2 2 (binW W t) k) := by
          have h2 := binW_num (pred0 (wv β W2 2 (binW W t) k))
          rw [pred0_length, wv_length, num_pred0] at h2
          exact h2
        rw [e]
      · simp [hk]
    have hstep : ∀ j : List Bool, j.length = W2 → ChkStep c β W2 Bc (binW W t) j := fun j hj =>
      (hall (binW W t) j 0 (binW_length _ _) hj).2.1
    have h0 := hstep (binW W2 0) (binW_length _ _) hsn
    rw [hst] at h0
    refine ⟨?_, ?_, fun k => ?_⟩
    · show decPc (sv β Bc 0 (binW W (t + 1)) 0 []) = _
      rw [h0.1, decPc_encPc, hti]
      rfl
    · show sv β Bc 1 (binW W (t + 1)) 0 [] = _
      rw [h0.2.1, hti]
      rfl
    · rw [hti]
      show StackOK2 c (certOf β W W2 Bc c.nstk) t k
        (astep c.prog (decPc (sv β Bc 0 (binW W t) 0 [])) (sv β Bc 1 (binW W t) 0 [])
          (tiW β W2 Bc c.nstk (binW W t))).2.2
      have hk3 : ∀ j : List Bool, j.length = W2 → k < c.nstk → _ := fun j hj hk => by
        have := (hstep j hj hsn).2.2 k hk
        rw [hst] at this
        exact this
      generalize (astep c.prog (decPc (sv β Bc 0 (binW W t) 0 [])) (sv β Bc 1 (binW W t) 0 [])
        (tiW β W2 Bc c.nstk (binW W t))).2.2 = act at hk3
      unfold StackOK2
      by_cases hk : k < c.nstk
      swap
      · have hh : ∀ t', (certOf β W W2 Bc c.nstk).hF t' k = 0 := fun t' => by
          show (if k < c.nstk then _ else 0) = 0
          rw [ifn _ _ hk]
        have hs' : ∀ t' j, (certOf β W W2 Bc c.nstk).symF t' k j = 0 := fun t' j => by
          show (if k < c.nstk then _ else 0) = 0
          rw [ifn _ _ hk]
        have same : (certOf β W W2 Bc c.nstk).hF (t + 1) k = (certOf β W W2 Bc c.nstk).hF t k ∧
            Keep (certOf β W W2 Bc c.nstk) t k ((certOf β W W2 Bc c.nstk).hF t k) :=
          ⟨by rw [hh, hh], fun j _ => by rw [hs', hs']⟩
        match act with
        | none => exact same
        | some (k0, some s) =>
          simp only []
          rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hk (h.1 ▸ h.2))]
          exact same
        | some (k0, none) =>
          simp only []
          rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hk (h.1 ▸ h.2))]
          exact same
      have eh : ∀ t', (certOf β W W2 Bc c.nstk).hF t' k = num (wv β W2 2 (binW W t') k) :=
        fun t' => by
          show (if k < c.nstk then _ else 0) = _
          rw [ifp _ _ hk]
      have es : ∀ t' j, (certOf β W W2 Bc c.nstk).symF t' k j
          = sv β Bc 3 (binW W t') k (binW W2 j) := fun t' j => by
        show (if k < c.nstk then _ else 0) = _
        rw [ifp _ _ hk]
      have hlt : num (wv β W2 2 (binW W t) k) < 2 ^ W2 := by
        have := num_lt (wv β W2 2 (binW W t) k)
        rw [wv_length] at this
        exact this
      have same : (∀ j : List Bool, j.length = W2 →
          wv β W2 2 (binW W (t + 1)) k = wv β W2 2 (binW W t) k ∧
            sv β Bc 3 (binW W (t + 1)) k j = sv β Bc 3 (binW W t) k j) →
          (certOf β W W2 Bc c.nstk).hF (t + 1) k = (certOf β W W2 Bc c.nstk).hF t k ∧
            Keep (certOf β W W2 Bc c.nstk) t k ((certOf β W W2 Bc c.nstk).hF t k) := by
        intro h
        refine ⟨by rw [eh, eh, (h (binW W2 0) (binW_length _ _)).1], fun j _ => ?_⟩
        rw [es, es]
        exact (h _ (binW_length _ _)).2
      match act, hk3 with
      | none, hk3 => exact same (fun j hj => hk3 j hj hk)
      | some (k0, some s), hk3 =>
        simp only [] at hk3 ⊢
        by_cases hkk : k0 = k
        swap
        · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)]
          exact same (fun j hj => by
            have := hk3 j hj hk
            rw [ifn _ _ hkk] at this
            exact this)
        rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)]
        have hc : ∀ j : List Bool, j.length = W2 → _ := fun j hj => by
          have := hk3 j hj hk
          rw [ifp _ _ hkk] at this
          exact this
        have h1 := hc (binW W2 0) (binW_length _ _)
        have hnum : num (wv β W2 2 (binW W (t + 1)) k) = num (wv β W2 2 (binW W t) k) + 1 := by
          have := num_succW (wv β W2 2 (binW W t) k) (by rw [← h1.1]; exact h1.2.1)
          rw [h1.1]
          exact this
        refine ⟨by rw [eh, eh, hnum], ?_, fun j hj => ?_⟩
        · rw [es, eh]
          have hw := binW_num (wv β W2 2 (binW W t) k)
          rw [wv_length] at hw
          rw [hw]
          exact (hc _ (wv_length _ _ _ _ _)).2.2.1 rfl
        · rw [es, es]
          rw [eh] at hj
          refine (hc _ (binW_length _ _)).2.2.2 (fun he => ?_)
          have := congrArg num he
          rw [num_binW _ _ (by omega)] at this
          omega
      | some (k0, none), hk3 =>
        simp only [] at hk3 ⊢
        by_cases hkk : k0 = k
        swap
        · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)]
          exact same (fun j hj => by
            have := hk3 j hj hk
            rw [ifn _ _ hkk] at this
            exact this)
        rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)]
        have hc : ∀ j : List Bool, j.length = W2 → _ := fun j hj => by
          have := hk3 j hj hk
          rw [ifp _ _ hkk] at this
          exact this
        have h1 := hc (binW W2 0) (binW_length _ _)
        refine ⟨by rw [eh, eh, h1.1, num_pred0], fun j hj => ?_⟩
        rw [es, es]
        rw [eh] at hj
        refine (hc _ (binW_length _ _)).2 (fun he => ?_)
        have := congrArg num he
        rw [num_binW _ _ (by omega), num_pred0] at this
        omega
  · show decPc (sv β Bc 0 (binW W (2 ^ W - 1)) 0 []) = none
    rw [hF.1]; rfl
  · show (if c.kout < c.nstk then num (wv β W2 2 (binW W (2 ^ W - 1)) c.kout) else 0) = 1
    rw [ifp _ _ hF.2.1, hF.2.2.1, num_binW _ _ h2pos]
  · show (if c.kout < c.nstk then sv β Bc 3 (binW W (2 ^ W - 1)) c.kout (binW W2 0) else 0) = 1
    rw [ifp _ _ hF.2.1]
    exact hF.2.2.2

-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_9
/-! ## Completeness of the check: the oracle of the real run -/

/-- The oracle of a certificate. -/
def βof (C : Cert2) (W2 : ℕ) : ℕ → List Bool → ℕ → List Bool → ℕ → Bool
  | 0, t, _, _, i => decide (i < encPc (C.pcF (num t)))
  | 1, t, _, _, i => decide (i < C.stF (num t))
  | 2, t, k, _, i => (binW W2 (C.hF (num t) k)).getD i false
  | _ + 3, t, k, j, i => decide (i < C.symF (num t) k (num j))

theorem count_lt (v : ℕ) : ∀ B : ℕ,
    ((List.range B).filter (fun i => decide (i < v))).length = min v B := by
  intro B
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : B < v
    · simp [h]; omega
    · simp [h]; omega

theorem map_getD_range (w : List Bool) :
    (List.range w.length).map (fun i => w.getD i false) = w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2

theorem sv_pc (C : Cert2) (W2 Bc : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) :
    sv (βof C W2) Bc 0 t k j = min (encPc (C.pcF (num t))) Bc := count_lt _ _
theorem sv_st (C : Cert2) (W2 Bc : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) :
    sv (βof C W2) Bc 1 t k j = min (C.stF (num t)) Bc := count_lt _ _
theorem sv_sym (C : Cert2) (W2 Bc : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) :
    sv (βof C W2) Bc 3 t k j = min (C.symF (num t) k (num j)) Bc := count_lt _ _
theorem wv_h (C : Cert2) (W2 : ℕ) (t : List Bool) (k : ℕ) :
    wv (βof C W2) W2 2 t k = binW W2 (C.hF (num t) k) := by
  have := map_getD_range (binW W2 (C.hF (num t) k))
  rw [binW_length] at this
  exact this

theorem num_succW' : ∀ w : List Bool, num w + 1 < 2 ^ w.length → num (succW w) = num w + 1
  | [], h => by simp [num] at h
  | false :: w, _ => by simp [succW, num]; omega
  | true :: w, h => by
    have h' : num w + 1 < 2 ^ w.length := by
      simp only [num, ite_true, List.length_cons, pow_succ] at h
      omega
    have := num_succW' w h'
    simp only [succW, num, Bool.false_eq_true, ite_false, ite_true, this]
    omega

theorem succW_binW (W2 h : ℕ) (hh : h + 1 < 2 ^ W2) : succW (binW W2 h) = binW W2 (h + 1) := by
  apply num_inj
  · rw [succW_length, binW_length, binW_length]
  · have h1 : num (binW W2 h) = h := num_binW _ _ (by omega)
    rw [num_succW' _ (by rw [h1, binW_length]; exact hh), h1, num_binW _ _ hh]

theorem pred0_binW (W2 h : ℕ) (hh : h < 2 ^ W2) : pred0 (binW W2 h) = binW W2 (h - 1) := by
  apply num_inj
  · rw [pred0_length, binW_length, binW_length]
  · rw [num_pred0, num_binW _ _ hh, num_binW _ _ (by omega)]

theorem el_ge (S : List ℕ) (j : ℕ) (h : S.length ≤ j) : el S j = 0 := by
  unfold el
  exact List.getD_eq_default _ _ (by rw [List.length_reverse]; exact h)

theorem stk_out (c : Code) (input : List ℕ) (k t : ℕ) (hk : ¬ k < c.nstk) : stk c input k t = [] := by
  unfold stk
  exact List.getD_eq_default _ _ (by rw [R_len]; omega)

/-- Completeness of the check: the oracle of the real run passes every check, when the small
values are at most `Bc` and the heights fit `W2` bits. -/
theorem chk_complete (c : Code) (input : List ℕ) (W W2 Bc : ℕ)
    (hpc : ∀ t, encPc (R c input t).pc ≤ Bc) (hst : ∀ t, (R c input t).state ≤ Bc)
    (hsy : ∀ t k j, el (stk c input k t) j ≤ Bc)
    (hh : ∀ t k, t < 2 ^ W → (stk c input k t).length + 1 < 2 ^ W2)
    (hout : c.outputsWithin input (2 ^ W - 1) [1])
    (t j : List Bool) (u : ℕ) (ht : t.length = W) (hj : j.length = W2) :
    ChkInit c input (βof (realC2 c input) W2) W W2 Bc u ∧
      ChkStep c (βof (realC2 c input) W2) W2 Bc t j ∧
      ChkFinal c (βof (realC2 c input) W2) W W2 Bc := by
  have hpos : 0 < 2 ^ W := Nat.pow_pos (by norm_num)
  have e0 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool),
      sv (βof (realC2 c input) W2) Bc 0 t' k' j' = encPc (R c input (num t')).pc := fun t' k' j' => by
    rw [sv_pc]; exact Nat.min_eq_left (hpc _)
  have e1 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool),
      sv (βof (realC2 c input) W2) Bc 1 t' k' j' = (R c input (num t')).state := fun t' k' j' => by
    rw [sv_st]; exact Nat.min_eq_left (hst _)
  have e3 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool),
      sv (βof (realC2 c input) W2) Bc 3 t' k' j' = el (stk c input k' (num t')) (num j') :=
    fun t' k' j' => by
      rw [sv_sym]; exact Nat.min_eq_left (hsy _ _ _)
  have e2 : ∀ (t' : List Bool) (k' : ℕ),
      wv (βof (realC2 c input) W2) W2 2 t' k' = binW W2 (stk c input k' (num t')).length :=
    fun t' k' => wv_h _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · -- the initial row
    have hz : num (binW W 0) = 0 := num_binW W 0 hpos
    refine ⟨by rw [e0, hz]; rfl, by rw [e1, hz]; rfl, fun k hk => ?_⟩
    have hs0 : stk c input k (num (binW W 0)) = stk0 c input k := by rw [hz]; rfl
    by_cases hkin : k = c.kin
    · rw [ifp _ _ hkin]
      have hst0 : stk0 c input k = input := by
        rw [stk0_eq, ifp _ _ (show c.kin = k ∧ c.kin < c.nstk from ⟨hkin.symm, hkin ▸ hk⟩)]
      have hinl : input.length + 1 < 2 ^ W2 := by
        have := hh 0 k hpos
        rw [stk_zero, hst0] at this
        exact this
      refine ⟨by rw [e2, hs0, hst0], fun hu => ?_⟩
      rw [e3, hs0, hst0, num_binW _ _ (by omega)]
    · rw [ifn _ _ hkin]
      have hst0 : stk0 c input k = [] := by
        rw [stk0_eq, ifn _ _ (show ¬ (c.kin = k ∧ c.kin < c.nstk) from fun h => hkin h.1.symm)]
      rw [e2, hs0, hst0]
      rfl
  · -- one step
    intro hsn
    have hτ : num (succW t) = num t + 1 := num_succW t hsn
    have hτlt : num t < 2 ^ W := by have := num_lt t; rw [ht] at this; exact this
    have hti : tiW (βof (realC2 c input) W2) W2 Bc c.nstk t
        = fun k => topIndex (stk c input k (num t)) := by
      funext k
      unfold tiW
      by_cases hk : k < c.nstk
      · rw [ifp _ _ hk, e2, e3, topIndex_el]
        have hl := hh (num t) k hτlt
        rw [num_binW _ _ (by omega), pred0_binW _ _ (by omega), num_binW _ _ (by omega)]
      · rw [ifn _ _ hk, stk_out c input k _ hk]
        rfl
    have hact : astep c.prog (decPc (sv (βof (realC2 c input) W2) Bc 0 t 0 []))
        (sv (βof (realC2 c input) W2) Bc 1 t 0 []) (tiW (βof (realC2 c input) W2) W2 Bc c.nstk t)
        = actR c input (num t) := by
      unfold actR
      rw [e0, e1, decPc_encPc, hti]
    rw [hact]
    have hR := R_succ c input (num t)
    refine ⟨by rw [e0, hτ, hR], by rw [e1, hτ, hR], fun k hk => ?_⟩
    have hs := stk_succ c input k (num t)
    have hl := hh (num t) k hτlt
    have hjl : num j < 2 ^ W2 := by have := num_lt j; rw [hj] at this; exact this
    simp only [e2, e3, hτ]
    generalize (actR c input (num t)).2.2 = act at hs
    match act, hs with
    | none, hs =>
      simp only [] at hs ⊢
      rw [hs]
      exact ⟨rfl, rfl⟩
    | some (k0, some s), hs =>
      simp only [] at hs ⊢
      by_cases hkk : k0 = k
      swap
      · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)] at hs
        rw [ifn _ _ hkk, hs]
        exact ⟨rfl, rfl⟩
      rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)] at hs
      rw [ifp _ _ hkk, hs, List.length_cons]
      refine ⟨(succW_binW _ _ hl).symm, by rw [num_binW _ _ hl]; omega, fun he => ?_, fun hne => ?_⟩
      · have : num j = (stk c input k (num t)).length := by
          rw [he, num_binW _ _ (by omega)]
        rw [this, el_cons_top]
      · have hnj : num j ≠ (stk c input k (num t)).length := by
          intro he
          apply hne
          apply num_inj _ _ (by rw [hj, binW_length])
          rw [he, num_binW _ _ (by omega)]
        rcases Nat.lt_or_ge (num j) (stk c input k (num t)).length with h | h
        · exact el_cons_lt s _ _ h
        · rw [el_ge _ _ (by rw [List.length_cons]; omega), el_ge _ _ h]
    | some (k0, none), hs =>
      simp only [] at hs ⊢
      by_cases hkk : k0 = k
      swap
      · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)] at hs
        rw [ifn _ _ hkk, hs]
        exact ⟨rfl, rfl⟩
      rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)] at hs
      rw [ifp _ _ hkk, hs, List.length_tail]
      refine ⟨(pred0_binW _ _ (by omega)).symm, fun hne => ?_⟩
      have hnj : num j ≠ (stk c input k (num t)).length - 1 := by
        intro he
        apply hne
        apply num_inj _ _ (by rw [hj, pred0_length, binW_length])
        rw [he, pred0_binW _ _ (by omega), num_binW _ _ (by omega)]
      rcases Nat.lt_or_ge (num j) ((stk c input k (num t)).length - 1) with h | h
      · exact el_tail _ _ h
      · rw [el_ge _ _ (by rw [List.length_tail]; exact h), el_ge _ _ (by omega)]
  · -- the last row
    have hT : num (binW W (2 ^ W - 1)) = 2 ^ W - 1 := num_binW _ _ (by omega)
    have hpcT : (R c input (2 ^ W - 1)).pc = none := hout.1
    have hstk : stk c input c.kout (2 ^ W - 1) = [1] := hout.2
    have hk : c.kout < c.nstk := by
      by_contra hk
      rw [stk_out c input _ _ hk] at hstk
      exact absurd hstk (by simp)
    refine ⟨by rw [e0, hT, hpcT]; rfl, hk, by rw [e2, hT, hstk]; rfl, ?_⟩
    rw [e3, hT, hstk]
    have h0 : num (binW W2 0) = 0 := num_binW _ _ (Nat.pow_pos (by norm_num))
    rw [h0]
    rfl

/-! ## Bounds on the real run -/

/-- The numbers an instruction can produce. -/
def nums : Instr → List ℕ
  | .push _ tbl next => next :: tbl
  | .pop _ tbl _ next => next :: tbl
  | .peek _ tbl _ next => next :: tbl
  | .load tbl next => next :: tbl
  | .branch tbl n1 n2 => n1 :: n2 :: tbl
  | .goto tbl => tbl
  | .halt => []

/-- A bound on every program counter, state and pushed symbol of a code. -/
def bnd (c : Code) : ℕ := (c.pc₀ :: c.state₀ :: c.prog.flatMap nums).foldr max 1

theorem le_foldr_max (b : ℕ) : ∀ (l : List ℕ), b ≤ l.foldr max b ∧ ∀ a ∈ l, a ≤ l.foldr max b
  | [] => ⟨Nat.le_refl _, fun a ha => absurd ha List.not_mem_nil⟩
  | x :: l => by
    obtain ⟨h1, h2⟩ := le_foldr_max b l
    refine ⟨h1.trans (Nat.le_max_right _ _), fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.le_max_left _ _
    · exact (h2 a h).trans (Nat.le_max_right _ _)

theorem getD_le (tbl : List ℕ) (B : ℕ) (h : ∀ a ∈ tbl, a ≤ B) (i : ℕ) : tbl.getD i 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : tbl[i]? with
  | none => exact Nat.zero_le _
  | some a => exact h a (List.mem_of_getElem? hi)

theorem aex_bound (i : Instr) (B v : ℕ) (ti : ℕ → ℕ) (hN : ∀ a ∈ nums i, a ≤ B) (hv : v ≤ B) :
    (∀ m, (aex i v ti).1 = some m → m ≤ B) ∧ (aex i v ti).2.1 ≤ B ∧
      ∀ k s, (aex i v ti).2.2 = some (k, some s) → s ≤ B := by
  cases i with
  | push k tbl next =>
    refine ⟨fun m hm => ?_, hv, fun k' s hs => ?_⟩
    · injection hm with hm; rw [← hm]; exact hN _ (by simp [nums])
    · injection hs with hs; injection hs with _ hs; injection hs with hs
      rw [← hs]; exact getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _
  | pop k tbl w next =>
    refine ⟨fun m hm => ?_, getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _,
      fun k' s hs => ?_⟩
    · injection hm with hm; rw [← hm]; exact hN _ (by simp [nums])
    · injection hs with hs; injection hs with _ hs; exact absurd hs (by simp)
  | peek k tbl w next =>
    refine ⟨fun m hm => ?_, getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _,
      fun k' s hs => absurd hs (by simp [aex])⟩
    injection hm with hm; rw [← hm]; exact hN _ (by simp [nums])
  | load tbl next =>
    refine ⟨fun m hm => ?_, getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _,
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_10
      fun k' s hs => absurd hs (by simp [aex])⟩
    injection hm with hm; rw [← hm]; exact hN _ (by simp [nums])
  | branch tbl n1 n2 =>
    refine ⟨fun m hm => ?_, hv, fun k' s hs => absurd hs (by simp [aex])⟩
    injection hm with hm
    rw [← hm]
    split
    · exact hN _ (by simp [nums])
    · exact hN _ (by simp [nums])
  | goto tbl =>
    refine ⟨fun m hm => ?_, hv, fun k' s hs => absurd hs (by simp [aex])⟩
    injection hm with hm; rw [← hm]
    exact getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _
  | halt =>
    exact ⟨fun m hm => absurd hm (by simp [aex]), hv, fun k' s hs => absurd hs (by simp [aex])⟩

theorem astep_bound (c : Code) (pc : Option ℕ) (v : ℕ) (ti : ℕ → ℕ) (hv : v ≤ bnd c) :
    (∀ m, (astep c.prog pc v ti).1 = some m → m ≤ bnd c) ∧ (astep c.prog pc v ti).2.1 ≤ bnd c ∧
      ∀ k s, (astep c.prog pc v ti).2.2 = some (k, some s) → s ≤ bnd c := by
  unfold astep
  cases pc with
  | none => exact ⟨fun m hm => absurd hm (by simp), hv, fun k s hs => absurd hs (by simp)⟩
  | some n =>
    dsimp only
    cases hi : c.prog[n]? with
    | none => exact ⟨fun m hm => absurd hm (by simp), hv, fun k s hs => absurd hs (by simp)⟩
    | some i =>
      refine aex_bound i _ v ti (fun a ha => ?_) hv
      refine (le_foldr_max 1 _).2 a ?_
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨i, List.mem_of_getElem? hi, ha⟩))

theorem run_bound (c : Code) (input : List ℕ) (hin : ∀ a ∈ input, a ≤ 1) : ∀ t,
    (∀ m, (R c input t).pc = some m → m ≤ bnd c) ∧ (R c input t).state ≤ bnd c ∧
      ∀ k, ∀ a ∈ stk c input k t, a ≤ bnd c := by
  have hb := le_foldr_max 1 (c.pc₀ :: c.state₀ :: c.prog.flatMap nums)
  intro t
  induction t with
  | zero =>
    refine ⟨fun m hm => ?_, (by show c.state₀ ≤ _; exact hb.2 _ (by simp)), fun k a ha => ?_⟩
    · have : some c.pc₀ = some m := hm
      injection this with this
      rw [← this]; exact hb.2 _ (by simp)
    · rw [stk_zero, stk0_eq] at ha
      split at ha
      · exact (hin a ha).trans hb.1
      · exact absurd ha List.not_mem_nil
  | succ t ih =>
    obtain ⟨_, i2, i3⟩ := ih
    have hA := astep_bound c (R c input t).pc (R c input t).state
      (fun k => topIndex (stk c input k t)) i2
    have hR := R_succ c input t
    refine ⟨fun m hm => hA.1 m (by rw [hR] at hm; exact hm), by rw [hR]; exact hA.2.1,
      fun k a ha => ?_⟩
    have hs := stk_succ c input k t
    have hA3 := hA.2.2
    change ∀ k s, (actR c input t).2.2 = some (k, some s) → s ≤ bnd c at hA3
    generalize (actR c input t).2.2 = act at hs hA3
    match act, hs, hA3 with
    | none, hs, _ => rw [hs] at ha; exact i3 k a ha
    | some (k0, some s), hs, hA3 =>
      simp only [] at hs
      split at hs
      · rw [hs] at ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact hA3 k0 a rfl
        · exact i3 k a h
      · rw [hs] at ha; exact i3 k a ha
    | some (k0, none), hs, _ =>
      simp only [] at hs
      split at hs
      · rw [hs] at ha; exact i3 k a (List.mem_of_mem_tail ha)
      · rw [hs] at ha; exact i3 k a ha

theorem el_le (S : List ℕ) (B j : ℕ) (h : ∀ a ∈ S, a ≤ B) : el S j ≤ B := by
  unfold el
  exact getD_le _ _ (fun a ha => h a (List.mem_reverse.mp ha)) _

theorem height_bound (c : Code) (input : List ℕ) (k : ℕ) : ∀ t,
    (stk c input k t).length ≤ input.length + t := by
  intro t
  induction t with
  | zero =>
    rw [stk_zero, stk0_eq]
    split <;> simp
  | succ t ih =>
    have := height_succ_le c input k t
    omega

/-- Meyer's collapse at the level of bit oracles: the code accepts within `2^W - 1` steps
exactly when some oracle passes every check. -/
theorem meyer_oracle (c : Code) (input : List ℕ) (hin : ∀ a ∈ input, a ≤ 1) (W : ℕ) :
    c.outputsWithin input (2 ^ W - 1) [1] ↔
      ∃ β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool, ∀ (t j : List Bool) (u : ℕ),
        t.length = W → j.length = W + input.length + 2 →
          ChkInit c input β W (W + input.length + 2) (bnd c + 1) u ∧
          ChkStep c β (W + input.length + 2) (bnd c + 1) t j ∧
          ChkFinal c β W (W + input.length + 2) (bnd c + 1) := by
  have hbig : ∀ m, m ≤ input.length + 2 ^ W → m + 1 < 2 ^ (W + input.length + 2) := by
    intro m hm
    have h1 : input.length + 1 ≤ 2 ^ input.length := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    have e : 2 ^ (W + input.length + 2) = 2 ^ W * 2 ^ input.length * 4 := by
      rw [pow_add, pow_add]; norm_num
    have h3 : 2 ^ input.length ≤ 2 ^ W * 2 ^ input.length := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : 2 ^ W ≤ 2 ^ W * 2 ^ input.length := Nat.le_mul_of_pos_right _ (by omega)
    rw [e]
    omega
  constructor
  · intro hout
    have hrb := run_bound c input hin
    refine ⟨βof (realC2 c input) (W + input.length + 2), fun t j u ht hj =>
      chk_complete c input W _ _ (fun t' => ?_) (fun t' => ((hrb t').2.1).trans (Nat.le_succ _))
        (fun t' k j' => (el_le _ _ _ ((hrb t').2.2 k)).trans (Nat.le_succ _))
        (fun t' k ht' => hbig _ ((height_bound c input k t').trans (Nat.add_le_add_left ht'.le _))) hout t j u ht hj⟩
    cases hp : (R c input t').pc with
    | none => exact Nat.zero_le _
    | some m => exact Nat.succ_le_succ ((hrb t').1 m hp)
  · rintro ⟨β, hall⟩
    have hV := chk_sound c input β W (W + input.length + 2) (bnd c + 1) (by omega)
      (by have := hbig input.length (Nat.le_add_right _ _); omega) hall
    exact (meyer_core2 c input (2 ^ W - 1)).mp ⟨_, hV⟩

/-! # M1: the checks as Boolean functions -/

def actKind : Option (ℕ × Option ℕ) → ℕ
  | none => 0
  | some (_, some _) => 1
  | some (_, none) => 2

def actK : Option (ℕ × Option ℕ) → ℕ
  | none => 0
  | some (k, _) => k

def actS : Option (ℕ × Option ℕ) → ℕ
  | some (_, some s) => s
  | _ => 0

def sameB (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool) (k : ℕ)
    (j : List Bool) : Bool :=
  decide (wv β W2 2 t' k = wv β W2 2 t k) && decide (sv β Bc 3 t' k j = sv β Bc 3 t k j)

def pushB (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool) (k : ℕ)
    (j : List Bool) (s : ℕ) : Bool :=
  decide (wv β W2 2 t' k = succW (wv β W2 2 t k)) && !decide (num (wv β W2 2 t' k) = 0) &&
    decide (j = wv β W2 2 t k → sv β Bc 3 t' k j = s) &&
    decide (j ≠ wv β W2 2 t k → sv β Bc 3 t' k j = sv β Bc 3 t k j)

def popB (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool) (k : ℕ)
    (j : List Bool) : Bool :=
  decide (wv β W2 2 t' k = pred0 (wv β W2 2 t k)) &&
    decide (j ≠ pred0 (wv β W2 2 t k) → sv β Bc 3 t' k j = sv β Bc 3 t k j)

def stackB (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool)
    (j : List Bool) (kind ak as k : ℕ) : Bool :=
  if kind = 0 then sameB β W2 Bc t t' k j
  else if kind = 1 then (if ak = k then pushB β W2 Bc t t' k j as else sameB β W2 Bc t t' k j)
  else (if ak = k then popB β W2 Bc t t' k j else sameB β W2 Bc t t' k j)

def chkStepB (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool) : Bool :=
  decide (num (succW t) = 0) ||
    (decide (sv β Bc 0 (succW t) 0 [] = encPc (astep c.prog (decPc (sv β Bc 0 t 0 []))
        (sv β Bc 1 t 0 []) (tiW β W2 Bc c.nstk t)).1) &&
      decide (sv β Bc 1 (succW t) 0 [] = (astep c.prog (decPc (sv β Bc 0 t 0 []))
        (sv β Bc 1 t 0 []) (tiW β W2 Bc c.nstk t)).2.1) &&
      (List.range c.nstk).all (fun k => stackB β W2 Bc t (succW t) j
        (actKind (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
          (tiW β W2 Bc c.nstk t)).2.2)
        (actK (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
          (tiW β W2 Bc c.nstk t)).2.2)
        (actS (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
          (tiW β W2 Bc c.nstk t)).2.2) k))

theorem sameB_iff (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool)
    (k : ℕ) (j : List Bool) : sameB β W2 Bc t t' k j = true ↔
      (wv β W2 2 t' k = wv β W2 2 t k ∧ sv β Bc 3 t' k j = sv β Bc 3 t k j) := by
  unfold sameB
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

theorem pushB_iff (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool)
    (k : ℕ) (j : List Bool) (s : ℕ) : pushB β W2 Bc t t' k j s = true ↔
      (wv β W2 2 t' k = succW (wv β W2 2 t k) ∧ num (wv β W2 2 t' k) ≠ 0 ∧
        (j = wv β W2 2 t k → sv β Bc 3 t' k j = s) ∧
        (j ≠ wv β W2 2 t k → sv β Bc 3 t' k j = sv β Bc 3 t k j)) := by
  unfold pushB
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc, and_assoc]

theorem popB_iff (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool)
    (k : ℕ) (j : List Bool) : popB β W2 Bc t t' k j = true ↔
      (wv β W2 2 t' k = pred0 (wv β W2 2 t k) ∧
        (j ≠ pred0 (wv β W2 2 t k) → sv β Bc 3 t' k j = sv β Bc 3 t k j)) := by
  unfold popB
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

theorem stackB_none (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t t' j : List Bool) (ak as k : ℕ) :
    stackB β W2 Bc t t' j 0 ak as k = sameB β W2 Bc t t' k j := by
  unfold stackB; rw [ifp _ _ rfl]

theorem stackB_push (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t t' j : List Bool) (ak as k : ℕ) :
    stackB β W2 Bc t t' j 1 ak as k
      = if ak = k then pushB β W2 Bc t t' k j as else sameB β W2 Bc t t' k j := by
  unfold stackB; rw [ifn _ _ (by decide), ifp _ _ rfl]

theorem stackB_pop (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t t' j : List Bool) (ak as k : ℕ) :
    stackB β W2 Bc t t' j 2 ak as k
      = if ak = k then popB β W2 Bc t t' k j else sameB β W2 Bc t t' k j := by
  unfold stackB; rw [ifn _ _ (by decide), ifn _ _ (by decide)]

theorem chkStepB_iff (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool) : chkStepB c β W2 Bc t j = true ↔ ChkStep c β W2 Bc t j := by
  unfold chkStepB ChkStep
  generalize astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
    (tiW β W2 Bc c.nstk t) = a
  obtain ⟨a1, a2, act⟩ := a
  rw [Bool.or_eq_true, decide_eq_true_eq, or_iff_not_imp_left]
  apply imp_congr_right
  intro _
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, and_assoc,
    List.all_eq_true]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have key : ∀ k, stackB β W2 Bc t (succW t) j (actKind act) (actK act) (actS act) k = true ↔
      (match act with
      | none => wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j
      | some (k0, some s) =>
        if k0 = k then
          wv β W2 2 (succW t) k = succW (wv β W2 2 t k) ∧ num (wv β W2 2 (succW t) k) ≠ 0 ∧
            (j = wv β W2 2 t k → sv β Bc 3 (succW t) k j = s) ∧
            (j ≠ wv β W2 2 t k → sv β Bc 3 (succW t) k j = sv β Bc 3 t k j)
        else wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j
      | some (k0, none) =>
        if k0 = k then
          wv β W2 2 (succW t) k = pred0 (wv β W2 2 t k) ∧
            (j ≠ pred0 (wv β W2 2 t k) → sv β Bc 3 (succW t) k j = sv β Bc 3 t k j)
        else wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j) := by
    intro k
    rcases act with _ | ⟨k0, _ | s⟩
    · show stackB β W2 Bc t (succW t) j 0 0 0 k = true ↔ _
      rw [stackB_none, sameB_iff]
    · show stackB β W2 Bc t (succW t) j 2 k0 0 k = true ↔ _
      rw [stackB_pop]
      by_cases hkk : k0 = k
      · simp only []
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_11
        rw [ifp _ _ hkk, ifp _ _ hkk, popB_iff]
      · simp only []
        rw [ifn _ _ hkk, ifn _ _ hkk, sameB_iff]
    · show stackB β W2 Bc t (succW t) j 1 k0 s k = true ↔ _
      rw [stackB_push]
      by_cases hkk : k0 = k
      · simp only []
        rw [ifp _ _ hkk, ifp _ _ hkk, pushB_iff]
      · simp only []
        rw [ifn _ _ hkk, ifn _ _ hkk, sameB_iff]
  constructor
  · intro h k hk
    exact (key k).mp (h k (List.mem_range.mpr hk))
  · intro h k hk
    exact (key k).mpr (h k (List.mem_range.mp hk))

def chkInitB (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ) (u : ℕ) : Bool :=
  decide (sv β Bc 0 (binW Wt 0) 0 [] = c.pc₀ + 1) && decide (sv β Bc 1 (binW Wt 0) 0 [] = c.state₀) &&
    (List.range c.nstk).all (fun k =>
      if k = c.kin then decide (wv β W2 2 (binW Wt 0) k = binW W2 input.length) &&
        decide (u < input.length → sv β Bc 3 (binW Wt 0) k (binW W2 u) = el input u)
      else decide (wv β W2 2 (binW Wt 0) k = binW W2 0))

theorem chkInitB_iff (c : Code) (input : List ℕ)
    (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc : ℕ) (u : ℕ) :
    chkInitB c input β Wt W2 Bc u = true ↔ ChkInit c input β Wt W2 Bc u := by
  unfold chkInitB ChkInit
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, and_assoc,
    List.all_eq_true]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have key : ∀ k, (if k = c.kin then decide (wv β W2 2 (binW Wt 0) k = binW W2 input.length) &&
        decide (u < input.length → sv β Bc 3 (binW Wt 0) k (binW W2 u) = el input u)
      else decide (wv β W2 2 (binW Wt 0) k = binW W2 0)) = true ↔
      (if k = c.kin then wv β W2 2 (binW Wt 0) k = binW W2 input.length ∧
        (u < input.length → sv β Bc 3 (binW Wt 0) k (binW W2 u) = el input u)
      else wv β W2 2 (binW Wt 0) k = binW W2 0) := by
    intro k
    by_cases hkk : k = c.kin
    · rw [ifp _ _ hkk, ifp _ _ hkk, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    · rw [ifn _ _ hkk, ifn _ _ hkk, decide_eq_true_eq]
  constructor
  · intro h k hk
    exact (key k).mp (h k (List.mem_range.mpr hk))
  · intro h k hk
    exact (key k).mpr (h k (List.mem_range.mp hk))

def chkFinalB (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc : ℕ) : Bool :=
  decide (sv β Bc 0 (binW Wt (2 ^ Wt - 1)) 0 [] = 0) && decide (c.kout < c.nstk) &&
    decide (wv β W2 2 (binW Wt (2 ^ Wt - 1)) c.kout = binW W2 1) &&
    decide (sv β Bc 3 (binW Wt (2 ^ Wt - 1)) c.kout (binW W2 0) = 1)

theorem chkFinalB_iff (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc : ℕ) :
    chkFinalB c β Wt W2 Bc = true ↔ ChkFinal c β Wt W2 Bc := by
  unfold chkFinalB ChkFinal
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-! ## Word formulas for the calculus -/

theorem num_zero : ∀ w : List Bool, decide (num w = 0) = !w.any id
  | [] => rfl
  | b :: w => by
    have := num_zero w
    cases b
    · simp only [num, Bool.false_eq_true, ite_false, List.any_cons, id, Bool.false_or]
      rw [← this]
      simp
    · simp [num]

/-- The number of leading ones. -/
def lead (w : List Bool) : ℕ := (w.takeWhile id).length

theorem succW_eq : ∀ w : List Bool, succW w = List.replicate (lead w) false ++
    (if lead w < w.length then true :: w.drop (lead w + 1) else [])
  | [] => rfl
  | false :: w => by simp [succW, lead]
  | true :: w => by
    have ih := succW_eq w
    have hl : lead (true :: w) = lead w + 1 := by simp [lead]
    rw [succW, hl, ih, List.replicate_succ, List.length_cons]
    simp only [List.cons_append, Nat.add_lt_add_iff_right, List.drop_succ_cons]

/-- The word with every bit flipped. -/
def negW (w : List Bool) : List Bool := (List.range w.length).map (fun i => !w.getD i false)

theorem negW_eq (w : List Bool) : negW w = w.map (fun b => !b) := by
  unfold negW
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h2)]

theorem predW_eq : ∀ w : List Bool, predW w = List.replicate (lead (negW w)) true ++
    (if lead (negW w) < w.length then false :: w.drop (lead (negW w) + 1) else [])
  | [] => rfl
  | true :: w => by simp [predW, lead, negW_eq]
  | false :: w => by
    have ih := predW_eq w
    have hl : lead (negW (false :: w)) = lead (negW w) + 1 := by simp [lead, negW_eq]
    rw [predW, hl, ih, List.replicate_succ, List.length_cons]
    simp only [List.cons_append, Nat.add_lt_add_iff_right, List.drop_succ_cons]

theorem binW_map : ∀ (Wt n : ℕ),
    binW Wt n = (List.range Wt).map (fun i => decide (n / 2 ^ i % 2 = 1))
  | 0, _ => rfl
  | Wt + 1, n => by
    rw [binW, binW_map Wt (n / 2), List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [pow_zero, Nat.div_one, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, pow_succ]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem el_map (x : List Bool) (u : ℕ) :
    el (x.map (fun b => cond b 1 0)) u
      = if u < x.length then (if x.getD (x.length - 1 - u) false = true then 1 else 0) else 0 := by
  unfold el
  rw [← List.map_reverse, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : u < x.length
  · rw [ifp _ _ h, List.getElem?_reverse (by omega),
      List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
    cases x[x.length - 1 - u] <;> rfl
  · rw [ifn _ _ h, List.getElem?_eq_none (by rw [List.length_reverse]; omega)]
    rfl

/-! # M1: the checks in the Words calculus -/

theorem bIf {p : α → Prop} [DecidablePred p] {a b : α → Bool}
    (hp : Test e p) (ha : B e a) (hb : B e b) : B e (fun x => if p x then a x else b x) := by
  refine wEq (propIf hp ha hb) (fun x => ?_)
  show (if p x then [a x] else [b x]) = [if p x then a x else b x]
  split <;> rfl

/-- One division by the first component. -/
noncomputable def dv (y : Word) : Word :=
  pairB (unpairB y).1 (un ((unpairB y).2.length / (unpairB y).1.length))

theorem dv_time : WordTime dv :=
  realize (wEq (wPair (wFst wId) (nDiv (wLen (wSnd wId)) (wLen (wFst wId)))) (fun _ => rfl))

theorem dv_len (y : Word) : (dv y).length ≤ y.length + 1 := by
  have h := unpairB_length y
  unfold dv
  rw [pairB_length, un_length]
  have := Nat.div_le_self (unpairB y).2.length (unpairB y).1.length
  omega

theorem dv_iter (n t : ℕ) : ∀ k, dv^[k] (pairB (un n) (un t)) = pairB (un n) (un (t / n ^ k)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold dv
    rw [unpairB_pairB]
    simp only [un_length]
    rw [Nat.div_div_eq_div_mul, ← pow_succ]

/-- `t / n^k` with all three computed. -/
theorem nDivPow {t n k : α → ℕ} (ht : N e t) (hn : N e n) (hk : N e k) :
    N e (fun x => t x / n x ^ k x) := by
  have hi : WordTime (fun s => dv^[((unpairB s).1).length] ((unpairB s).2)) :=
    cpt_iter dv_time 1 dv_len cpt_unpairB1 cpt_unpairB2
  refine wEq (wSnd (wOne (wPair hk (wPair hn ht)) hi)) (fun x => ?_)
  show (unpairB (dv^[((unpairB (pairB (un (k x)) (pairB (un (n x)) (un (t x))))).1).length]
    ((unpairB (pairB (un (k x)) (pairB (un (n x)) (un (t x))))).2))).2 = _
  rw [unpairB_pairB]
  simp only [un_length]
  rw [dv_iter, unpairB_pairB]

theorem dImp {p q : α → Prop} [DecidablePred p] [DecidablePred q] (hp : Test e p) (hq : Test e q) :
    Test e (fun y => p y → q y) := by
  refine wEq (bOr (bNot hp) hq) (fun y => ?_)
  by_cases h1 : p y <;> by_cases h2 : q y <;> simp [h1, h2]

theorem tNot {p : α → Prop} [DecidablePred p] (hp : Test e p) : Test e (fun y => ¬ p y) := by
  refine wEq (bNot hp) (fun y => ?_)
  by_cases h1 : p y <;> simp [h1]

theorem bAllFin (n : ℕ) {f : ℕ → α → Bool} (h : ∀ k, B e (f k)) :
    B e (fun y => (List.range n).all (fun k => f k y)) := by
  induction n with
  | zero => exact wEq (bK true) (fun _ => rfl)
  | succ n ih =>
    refine wEq (bAnd ih (h n)) (fun y => ?_)
    simp [List.range_succ, List.all_append]

theorem nTbl (tbl : List ℕ) : ∀ {m : α → ℕ}, N e m → N e (fun y => tbl.getD (m y) 0) := by
  induction tbl with
  | nil => intro m _; exact wEq (nK 0) (fun _ => by simp)
  | cons a l ih =>
    intro m hm
    refine wEq (nIf (nEq hm (nK 0)) (nK a) (ih (nSub hm (nK 1)))) (fun y => ?_)
    dsimp only
    cases h : m y with
    | zero => simp
    | succ k => simp

/-- A query word, padded to length `Nq`. -/
noncomputable def Qw (x : Word) (Nq f : ℕ) (t : Word) (k : ℕ) (j : Word) (i : ℕ) : Word :=
  padq Nq (pairB x (pairB (un f) (pairB t (pairB (un k) (pairB j (un i))))))

/-- The oracle a circuit code stands for. -/
noncomputable def βq (code x : Word) (Nq : ℕ) : ℕ → List Bool → ℕ → List Bool → ℕ → Bool :=
  fun f t k j i => evq (code, Qw x Nq f t k j i)

theorem bBeta {cd' xi : α → Word} {nq : α → ℕ} (hcode : W e cd') (hx : W e xi) (hNq : N e nq)
    (f k : ℕ) {t j : α → Word} {i : α → ℕ} (ht : W e t) (hj : W e j) (hi : N e i) :
    B e (fun y => βq (cd' y) (xi y) (nq y) f (t y) k (j y) (i y)) := by
  have hin := wPair hx (wPair (nK (e := e) f) (wPair ht (wPair (nK (e := e) k) (wPair hj hi))))
  have hq : W e (fun y => Qw (xi y) (nq y) f (t y) k (j y) (i y)) :=
    wEq (wApp (nSub (nSub hNq (nK 1)) (wLen hin)) (wApp (wK [false]) hin)) (fun _ => rfl)
  exact bRel cpt_evq hcode hq

theorem filter_len (p : ℕ → Bool) (l : List ℕ) :
    (l.flatMap (fun i => if p i = true then [true] else [])).length = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.filter_cons]
    cases p a
    · simp
    · simp; omega

theorem nSv {cd' xi : α → Word} {nq : α → ℕ} (hcode : W e cd') (hx : W e xi) (hNq : N e nq)
    (f k Bc : ℕ) {t j : α → Word} (ht : W e t) (hj : W e j) :
    N e (fun y => sv (βq (cd' y) (xi y) (nq y)) Bc f (t y) k (j y)) := by
  have hb := bBeta (wLift hcode) (wLift hx) (wLift hNq) f k (wLift ht) (wLift hj) (wIndex (e := e))
  have h := wLen (wRange (n := fun _ => Bc)
    (f := fun i y => if βq (cd' y) (xi y) (nq y) f (t y) k (j y) i = true then [true] else [])
    (nK Bc) (propIf (bTrue hb) (wK [true]) (wK [])))
  refine wEq h (fun y => ?_)
  dsimp only
  rw [filter_len]
  rfl

theorem wWv {cd' xi : α → Word} {nq : α → ℕ} (hcode : W e cd') (hx : W e xi) (hNq : N e nq)
    (k : ℕ) {w2 : α → ℕ} {t : α → Word} (hW2 : N e w2) (ht : W e t) :
    W e (fun y => wv (βq (cd' y) (xi y) (nq y)) (w2 y) 2 (t y) k) :=
  bMap (n := w2) (f := fun i y => βq (cd' y) (xi y) (nq y) 2 (t y) k [] i) hW2
    (bBeta (wLift hcode) (wLift hx) (wLift hNq) 2 k (wLift ht) (wK []) (wIndex (e := e)))

theorem nLead {w : α → Word} (hw : W e w) : N e (fun y => lead (w y)) :=
  wEq (wLen (wOne hw cpt_hd)) (fun _ => rfl)

theorem wSucc {w : α → Word} (hw : W e w) : W e (fun y => succW (w y)) := by
  have hl := nLead hw
  refine wEq (wApp (wRepeat hl false) (propIf (nLt hl (wLen hw))
    (wApp (wK [true]) (wDrop (nAdd hl (nK 1)) hw)) (wK []))) (fun y => ?_)
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_12
  rw [succW_eq]
  rfl

theorem wNeg {w : α → Word} (hw : W e w) : W e (fun y => negW (w y)) :=
  bMap (n := fun y => (w y).length) (f := fun i y => !(w y).getD i false) (wLen hw)
    (bNot (bGet (wLift hw) (wIndex (e := e))))

theorem wPredW {w : α → Word} (hw : W e w) : W e (fun y => predW (w y)) := by
  have hl := nLead (wNeg hw)
  refine wEq (wApp (wRepeat hl true) (propIf (nLt hl (wLen hw))
    (wApp (wK [false]) (wDrop (nAdd hl (nK 1)) hw)) (wK []))) (fun y => ?_)
  rw [predW_eq]
  rfl

theorem tZero {w : α → Word} (hw : W e w) : Test e (fun y => num (w y) = 0) :=
  wEq (bNot (bAny hw)) (fun y => by dsimp only; rw [num_zero])

theorem wPred0 {w : α → Word} (hw : W e w) : W e (fun y => pred0 (w y)) :=
  wEq (propIf (tZero hw) hw (wPredW hw)) (fun _ => rfl)

theorem wBin {wt n : α → ℕ} (hWt : N e wt) (hn : N e n) : W e (fun y => binW (wt y) (n y)) := by
  refine wEq (bMap (n := wt) (f := fun i y => decide (n y / 2 ^ i % 2 = 1)) hWt
    (nEq (nMod (nDivPow (wLift hn) (nK 2) (wIndex (e := e))) (nK 2)) (nK 1))) (fun y => ?_)
  rw [binW_map]

/-- The five numbers of a step result as one word. -/
noncomputable def enc5 (r : Option ℕ × ℕ × Option (ℕ × Option ℕ)) : Word :=
  pairB (un (encPc r.1)) (pairB (un r.2.1) (pairB (un (actKind r.2.2))
    (pairB (un (actK r.2.2)) (un (actS r.2.2)))))

set_option linter.unusedSimpArgs false in
theorem wAex (i : Instr) {v : α → ℕ} {ti : ℕ → α → ℕ} (hv : N e v) (hti : ∀ k, N e (ti k)) :
    W e (fun y => enc5 (aex i (v y) (fun k => ti k y))) := by
  cases i with
  | push k tbl next =>
    exact wEq (wPair (nK (next + 1)) (wPair hv (wPair (nK 1) (wPair (nK k) (nTbl tbl hv)))))
      (fun _ => rfl)
  | pop k tbl w next =>
    exact wEq (wPair (nK (next + 1)) (wPair (nTbl tbl (nAdd (nMul hv (nK w)) (hti k)))
      (wPair (nK 2) (wPair (nK k) (nK 0))))) (fun _ => rfl)
  | peek k tbl w next =>
    exact wEq (wPair (nK (next + 1)) (wPair (nTbl tbl (nAdd (nMul hv (nK w)) (hti k)))
      (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun _ => rfl)
  | load tbl next =>
    exact wEq (wPair (nK (next + 1)) (wPair (nTbl tbl hv)
      (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun _ => rfl)
  | branch tbl n1 n2 =>
    refine wEq (wPair (nAdd (nIf (nEq (nTbl tbl hv) (nK 0)) (nK n2) (nK n1)) (nK 1))
      (wPair hv (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun y => ?_)
    show _ = enc5 (some (if tbl.getD (v y) 0 ≠ 0 then n1 else n2), v y, none)
    by_cases h : tbl.getD (v y) 0 = 0 <;> simp [enc5, encPc, actKind, actK, actS, h]
  | goto tbl =>
    exact wEq (wPair (nAdd (nTbl tbl hv) (nK 1)) (wPair hv
      (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun _ => rfl)
  | halt =>
    exact wEq (wPair (nK 0) (wPair hv (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun _ => rfl)

/-- The step result by a search through the program for the instruction at `p - 1`. -/
def selI : List Instr → ℕ → ℕ → ℕ → (ℕ → ℕ) → Option ℕ × ℕ × Option (ℕ × Option ℕ)
  | [], _, _, v, _ => (none, v, none)
  | i :: l, off, p, v, ti => if p = off + 1 then aex i v ti else selI l (off + 1) p v ti

theorem selI_spec (v : ℕ) (ti : ℕ → ℕ) : ∀ (l : List Instr) (off p : ℕ),
    selI l off p v ti = match (if off < p then l[p - off - 1]? else none) with
      | none => (none, v, none)
      | some i => aex i v ti := by
  intro l
  induction l with
  | nil => intro off p; simp [selI]
  | cons i l ih =>
    intro off p
    rw [selI]
    by_cases h : p = off + 1
    · rw [ifp _ _ h, h, ifp _ _ (Nat.lt_succ_self off)]
      simp
    · rw [ifn _ _ h, ih]
      by_cases h2 : off < p
      · have h3 : off + 1 < p := by omega
        have h4 : p - off - 1 = (p - (off + 1) - 1) + 1 := by omega
        rw [ifp _ _ h2, ifp _ _ h3, h4, List.getElem?_cons_succ]
      · have h3 : ¬ off + 1 < p := by omega
        rw [ifn _ _ h2, ifn _ _ h3]

theorem astep_selI (prog : List Instr) (p v : ℕ) (ti : ℕ → ℕ) :
    astep prog (decPc p) v ti = selI prog 0 p v ti := by
  rw [selI_spec]
  cases p with
  | zero => rfl
  | succ n =>
    rw [ifp _ _ (Nat.succ_pos n)]
    show astep prog (some n) v ti = _
    unfold astep
    simp only [Nat.add_sub_cancel, Nat.sub_zero]

theorem wSelI {p v : α → ℕ} {ti : ℕ → α → ℕ} (hp : N e p) (hv : N e v) (hti : ∀ k, N e (ti k)) :
    ∀ (l : List Instr) (off : ℕ),
      W e (fun y => enc5 (selI l off (p y) (v y) (fun k => ti k y))) := by
  intro l
  induction l with
  | nil =>
    intro off
    exact wEq (wPair (nK 0) (wPair hv (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun _ => rfl)
  | cons i l ih =>
    intro off
    refine wEq (propIf (nEq hp (nK (off + 1))) (wAex i hv hti) (ih (off + 1))) (fun y => ?_)
    show _ = enc5 (if p y = off + 1 then _ else _)
    split <;> rfl

theorem wAstep (prog : List Instr) {p v : α → ℕ} {ti : ℕ → α → ℕ} (hp : N e p) (hv : N e v)
    (hti : ∀ k, N e (ti k)) :
    W e (fun y => enc5 (astep prog (decPc (p y)) (v y) (fun k => ti k y))) :=
  wEq (wSelI hp hv hti prog 0) (fun y => by rw [astep_selI])

theorem enc5_1 (r : Option ℕ × ℕ × Option (ℕ × Option ℕ)) :
    (unpairB (enc5 r)).1 = un (encPc r.1) := by
  unfold enc5; rw [unpairB_pairB]
theorem enc5_2 (r : Option ℕ × ℕ × Option (ℕ × Option ℕ)) :
    (unpairB (unpairB (enc5 r)).2).1 = un r.2.1 := by
  unfold enc5; rw [unpairB_pairB, unpairB_pairB]
theorem enc5_3 (r : Option ℕ × ℕ × Option (ℕ × Option ℕ)) :
    (unpairB (unpairB (unpairB (enc5 r)).2).2).1 = un (actKind r.2.2) := by
  unfold enc5; rw [unpairB_pairB, unpairB_pairB, unpairB_pairB]
theorem enc5_4 (r : Option ℕ × ℕ × Option (ℕ × Option ℕ)) :
    (unpairB (unpairB (unpairB (unpairB (enc5 r)).2).2).2).1 = un (actK r.2.2) := by
  unfold enc5; rw [unpairB_pairB, unpairB_pairB, unpairB_pairB, unpairB_pairB]
theorem enc5_5 (r : Option ℕ × ℕ × Option (ℕ × Option ℕ)) :
    (unpairB (unpairB (unpairB (unpairB (enc5 r)).2).2).2).2 = un (actS r.2.2) := by
  unfold enc5; rw [unpairB_pairB, unpairB_pairB, unpairB_pairB, unpairB_pairB]

/-- The step check is a polynomial-time Boolean function of its parts. -/
theorem chkStep_B (c : Code) (Bc : ℕ) {cd' xi t j : α → Word} {nq w2 : α → ℕ} (hcode : W e cd')
    (hx : W e xi) (hNq : N e nq) (hW2 : N e w2) (ht : W e t) (hj : W e j) :
    B e (fun y => chkStepB c (βq (cd' y) (xi y) (nq y)) (w2 y) Bc (t y) (j y)) := by
  have S : ∀ (f k : ℕ) {tt jj : α → Word}, W e tt → W e jj →
      N e (fun y => sv (βq (cd' y) (xi y) (nq y)) Bc f (tt y) k (jj y)) :=
    fun f k _ _ h1 h2 => nSv hcode hx hNq f k Bc h1 h2
  have Wv : ∀ (k : ℕ) {tt : α → Word}, W e tt →
      W e (fun y => wv (βq (cd' y) (xi y) (nq y)) (w2 y) 2 (tt y) k) :=
    fun k _ h => wWv hcode hx hNq k hW2 h
  have ht' : W e (fun y => succW (t y)) := wSucc ht
  have hti : ∀ k, N e (fun y => tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y) k) := by
    intro k
    by_cases hk : k < c.nstk
    · refine wEq (nIf (tZero (Wv k ht)) (nK 0)
        (nAdd (S 3 k ht (wPred0 (Wv k ht))) (nK 1))) (fun y => ?_)
      dsimp only
      unfold tiW
      rw [ifp _ _ hk]
    · refine wEq (nK 0) (fun y => ?_)
      dsimp only
      unfold tiW
      rw [ifn _ _ hk]
  have hE := wAstep c.prog (S 0 0 ht (wK [])) (S 1 0 ht (wK [])) hti
  have hA1 : N e (fun y => encPc (astep c.prog (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
      (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
      (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).1) :=
    wEq (wFst hE) (fun y => enc5_1 _)
  have hA2 : N e (fun y => (astep c.prog (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
      (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
      (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.1) :=
    wEq (wFst (wSnd hE)) (fun y => enc5_2 _)
  have hKind : N e (fun y => actKind (astep c.prog
      (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
      (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
      (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2) :=
    wEq (wFst (wSnd (wSnd hE))) (fun y => enc5_3 _)
  have hAk : N e (fun y => actK (astep c.prog
      (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
      (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
      (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2) :=
    wEq (wFst (wSnd (wSnd (wSnd hE)))) (fun y => enc5_4 _)
  have hAs : N e (fun y => actS (astep c.prog
      (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
      (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
      (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2) :=
    wEq (wSnd (wSnd (wSnd (wSnd hE)))) (fun y => enc5_5 _)
  have bSame : ∀ k, B e (fun y => sameB (βq (cd' y) (xi y) (nq y)) (w2 y) Bc (t y) (succW (t y))
      k (j y)) :=
    fun k => bAnd (wSame (Wv k ht') (Wv k ht)) (nEq (S 3 k ht' hj) (S 3 k ht hj))
  have bPush : ∀ k, B e (fun y => pushB (βq (cd' y) (xi y) (nq y)) (w2 y) Bc (t y) (succW (t y))
      k (j y) (actS (astep c.prog (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
        (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
        (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2)) :=
    fun k => bAnd (bAnd (bAnd (wSame (Wv k ht') (wSucc (Wv k ht))) (bNot (tZero (Wv k ht'))))
      (dImp (wSame hj (Wv k ht)) (nEq (S 3 k ht' hj) hAs)))
      (dImp (tNot (wSame hj (Wv k ht))) (nEq (S 3 k ht' hj) (S 3 k ht hj)))
  have bPop : ∀ k, B e (fun y => popB (βq (cd' y) (xi y) (nq y)) (w2 y) Bc (t y) (succW (t y))
      k (j y)) :=
    fun k => bAnd (wSame (Wv k ht') (wPred0 (Wv k ht)))
      (dImp (tNot (wSame hj (wPred0 (Wv k ht)))) (nEq (S 3 k ht' hj) (S 3 k ht hj)))
  have bStack : ∀ k, B e (fun y => stackB (βq (cd' y) (xi y) (nq y)) (w2 y) Bc (t y)
      (succW (t y)) (j y)
      (actKind (astep c.prog (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
        (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
        (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2)
      (actK (astep c.prog (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
        (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
        (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2)
      (actS (astep c.prog (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
        (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
        (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2) k) :=
    fun k => bIf (nEq hKind (nK 0)) (bSame k)
      (bIf (nEq hKind (nK 1)) (bIf (nEq hAk (nK k)) (bPush k) (bSame k))
        (bIf (nEq hAk (nK k)) (bPop k) (bSame k)))
  exact bOr (tZero ht')
    (bAnd (bAnd (nEq (S 0 0 ht' (wK [])) hA1) (nEq (S 1 0 ht' (wK [])) hA2))
      (bAllFin c.nstk bStack))

theorem num_ones : ∀ m : ℕ, num (List.replicate m true) = 2 ^ m - 1
  | 0 => rfl
  | m + 1 => by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [List.replicate_succ, num, num_ones m, pow_succ]
    simp only [ite_true]
    omega

theorem binW_ones (m : ℕ) : binW m (2 ^ m - 1) = List.replicate m true := by
  have h := binW_num (List.replicate m true)
  rw [List.length_replicate, num_ones] at h
  exact h

/-- The final check is a polynomial-time Boolean function of its parts. -/
theorem chkFinal_B (c : Code) (Bc : ℕ) {cd' xi : α → Word} {nq wt w2 : α → ℕ} (hcode : W e cd')
    (hx : W e xi) (hNq : N e nq) (hWt : N e wt) (hW2 : N e w2) :
    B e (fun y => chkFinalB c (βq (cd' y) (xi y) (nq y)) (wt y) (w2 y) Bc) := by
  have hT : W e (fun y => binW (wt y) (2 ^ wt y - 1)) :=
    wEq (wRepeat hWt true) (fun y => (binW_ones _).symm)
  exact bAnd (bAnd (bAnd (nEq (nSv hcode hx hNq 0 0 Bc hT (wK [])) (nK 0)) (bK (decide (c.kout < c.nstk))))
    (wSame (wWv hcode hx hNq c.kout hW2 hT) (wBin hW2 (nK 1))))
    (nEq (nSv hcode hx hNq 3 c.kout Bc hT (wBin hW2 (nK 0))) (nK 1))

/-- The initial check, with the input read off the input word. -/
theorem chkInit_B (c : Code) (Bc : ℕ) {cd' xi : α → Word} {nq wt w2 u : α → ℕ} (hcode : W e cd')
    (hx : W e xi) (hNq : N e nq) (hWt : N e wt) (hW2 : N e w2) (hu : N e u) :
    B e (fun y => chkInitB c ((xi y).map (fun b => cond b 1 0)) (βq (cd' y) (xi y) (nq y))
      (wt y) (w2 y) Bc (u y)) := by
  have hz : W e (fun y => binW (wt y) 0) := wBin hWt (nK 0)
  have hn : N e (fun y => (xi y).length) := wLen hx
  have hel : N e (fun y => if u y < (xi y).length then
      (if (xi y).getD ((xi y).length - 1 - u y) false = true then 1 else 0) else 0) :=
    nIf (nLt hu hn) (nIf (bTrue (bGet hx (nSub (nSub hn (nK 1)) hu))) (nK 1) (nK 0)) (nK 0)
  have hk : ∀ k, B e (fun y =>
      if k = c.kin then decide (wv (βq (cd' y) (xi y) (nq y)) (w2 y) 2 (binW (wt y) 0) k
          = binW (w2 y) (xi y).length) &&
        decide (u y < (xi y).length → sv (βq (cd' y) (xi y) (nq y)) Bc 3 (binW (wt y) 0) k
          (binW (w2 y) (u y)) = (if u y < (xi y).length then
            (if (xi y).getD ((xi y).length - 1 - u y) false = true then 1 else 0) else 0))
      else decide (wv (βq (cd' y) (xi y) (nq y)) (w2 y) 2 (binW (wt y) 0) k = binW (w2 y) 0)) := by
    intro k
    by_cases hkk : k = c.kin
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_13
    · refine wEq (bAnd (wSame (wWv hcode hx hNq k hW2 hz) (wBin hW2 hn))
        (dImp (nLt hu hn) (nEq (nSv hcode hx hNq 3 k Bc hz (wBin hW2 hu)) hel))) (fun y => ?_)
      dsimp only
      rw [ifp _ _ hkk]
    · refine wEq (wSame (wWv hcode hx hNq k hW2 hz) (wBin hW2 (nK 0))) (fun y => ?_)
      dsimp only
      rw [ifn _ _ hkk]
  refine wEq (bAnd (bAnd (nEq (nSv hcode hx hNq 0 0 Bc hz (wK [])) (nK (c.pc₀ + 1)))
    (nEq (nSv hcode hx hNq 1 0 Bc hz (wK [])) (nK c.state₀))) (bAllFin c.nstk hk)) (fun y => ?_)
  dsimp only
  unfold chkInitB
  simp only [List.length_map, el_map]

/-! # M2: a simulator of the fixed code in the calculus -/

/-- The `i`-th tail of an encoded list. -/
noncomputable def tlI (i : ℕ) (w : Word) : Word := (fun t : Word => (unpairB t).2)^[i] w

/-- The `k`-th entry of an encoded list of words, the empty word beyond its end. -/
noncomputable def itemW (k : ℕ) (lv : Word) : Word := (unpairB (tlI k lv)).1

theorem itemW_enc (l : List Word) (k : ℕ) : itemW k (encList id l) = l.getD k [] := by
  unfold itemW tlI
  rw [encDrop]
  by_cases h : k < l.length
  · rw [List.drop_eq_getElem_cons h, encCons, unpairB_pairB, List.getD_eq_getElem _ _ h]
    rfl
  · rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

theorem wItem {k : α → ℕ} {lv : α → Word} (hk : N e k) (hl : W e lv) :
    W e (fun x => itemW (k x) (lv x)) := by
  have htl : W e (fun x => tlI (k x) (lv x)) := by
    refine wEq (wTwo hk hl (fun n s => (fun t : Word => (unpairB t).2)^[n.length] s)
      (fun hu hv => cpt_iter cpt_unpairB2 0
        (fun y => by have := unpairB_length y; omega) hu hv)) (fun x => ?_)
    simp only [un_length]
    rfl
  exact wFst htl

/-- One multiplication cut at the cap. -/
noncomputable def cpw (y : Word) : Word :=
  pairB (unpairB y).1 (pairB (unpairB (unpairB y).2).1
    (un (min ((unpairB (unpairB y).2).2.length * (unpairB (unpairB y).2).1.length)
      (unpairB y).1.length)))

theorem cpw_time : WordTime cpw :=
  realize (wEq (wPair (wFst wId) (wPair (wFst (wSnd wId))
    (nMin (nMul (wLen (wSnd (wSnd wId))) (wLen (wFst (wSnd wId)))) (wLen (wFst wId)))))
    (fun _ => rfl))

theorem cap_arith (n k C : ℕ) : min (min (n ^ k) C * n) C = min (n ^ (k + 1)) C := by
  rw [pow_succ]
  rcases Nat.le_total (n ^ k) C with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have h1 : C ≤ C * n := Nat.le_mul_of_pos_right C h0
      have h2 : C * n ≤ n ^ k * n := Nat.mul_le_mul_right n h
      rw [Nat.min_eq_right h1, Nat.min_eq_right (h1.trans h2)]

theorem cpw_iter (c : Word) (n : ℕ) : ∀ k, cpw^[k] (pairB c (pairB (un n) (un (min 1 c.length))))
    = pairB c (pairB (un n) (un (min (n ^ k) c.length))) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold cpw
    rw [unpairB_pairB, unpairB_pairB]
    simp only [un_length]
    rw [cap_arith]

/-- `min (n^k) c` with all three computed. -/
theorem nCapPow {n k c : α → ℕ} (hn : N e n) (hk : N e k) (hc : N e c) :
    N e (fun x => min (n x ^ k x) (c x)) := by
  have hi : WordTime (fun s => cpw^[((unpairB s).1).length] ((unpairB s).2)) := by
    refine cpt_iterMeasure cpw_time (fun y => (unpairB y).1.length + 2) 2 ?_ ?_ ?_
      cpt_unpairB1 cpt_unpairB2
    · intro y
      show (unpairB (cpw y)).1.length + 2 ≤ _
      unfold cpw
      rw [unpairB_pairB]
    · intro y
      have h1 := unpairB_length y
      have h2 := unpairB_length (unpairB y).2
      unfold cpw
      rw [pairB_length, pairB_length, un_length]
      omega
    · intro y
      have h1 := unpairB_length y
      show (unpairB y).1.length + 2 ≤ _
      omega
  refine wEq (wSnd (wSnd (wOne (wPair hk (wPair hc (wPair hn (nMin (nK 1) hc)))) hi)))
    (fun x => ?_)
  show (unpairB (unpairB (cpw^[((unpairB (pairB (un (k x))
      (pairB (un (c x)) (pairB (un (n x)) (un (min 1 (c x))))))).1).length]
    ((unpairB (pairB (un (k x))
      (pairB (un (c x)) (pairB (un (n x)) (un (min 1 (c x))))))).2))).2).2 = _
  rw [unpairB_pairB]
  simp only [un_length]
  have h := cpw_iter (un (c x)) (n x) (k x)
  rw [un_length] at h
  rw [h, unpairB_pairB, unpairB_pairB]

/-- A stack as a word: its height in unary, then its entries. -/
noncomputable def entryOf (st : List ℕ) : Word := pairB (un st.length) (encList un st)

noncomputable def encT (S : List (List ℕ)) : Word := encList id (S.map entryOf)

/-- A configuration as a word. -/
noncomputable def encC (cfg : Cfg) : Word :=
  pairB (un (encPc cfg.pc)) (pairB (un cfg.state) (encT cfg.stk))

noncomputable def setW : ℕ → Word → Word → Word
  | 0, new, tup => pairB new (unpairB tup).2
  | k + 1, new, tup => pairB (unpairB tup).1 (setW k new (unpairB tup).2)

theorem setW_enc : ∀ (k : ℕ) (new : Word) (l : List Word), k < l.length →
    setW k new (encList id l) = encList id (l.set k new) := by
  intro k
  induction k with
  | zero =>
    intro new l hl
    cases l with
    | nil => simp at hl
    | cons a l => rw [encCons, setW, unpairB_pairB, List.set_cons_zero, encCons]; rfl
  | succ k ih =>
    intro new l hl
    cases l with
    | nil => simp at hl
    | cons a l =>
      rw [encCons, setW, unpairB_pairB, List.set_cons_succ, encCons,
        ih new l (by simpa using hl)]

noncomputable def newE (kind as : ℕ) (en : Word) : Word :=
  if kind = 1 then pairB (un ((unpairB en).1.length + 1)) (pairB (un as) (unpairB en).2)
  else pairB (un ((unpairB en).1.length - 1)) (unpairB (unpairB en).2).2

theorem newE_push (s : ℕ) (st : List ℕ) : newE 1 s (entryOf st) = entryOf (s :: st) := by
  unfold newE entryOf
  rw [ifp _ _ rfl, unpairB_pairB, un_length, encCons, List.length_cons]

theorem newE_pop (kind as : ℕ) (hk : kind ≠ 1) (st : List ℕ) :
    newE kind as (entryOf st) = entryOf st.tail := by
  unfold newE entryOf
  rw [ifn _ _ hk, unpairB_pairB, un_length]
  cases st with
  | nil => rfl
  | cons a st => rw [encCons, unpairB_pairB]; rfl

noncomputable def updT (kind ak as : ℕ) (tup : Word) : ℕ → Word
  | 0 => tup
  | n + 1 => if ak = n then setW n (newE kind as (itemW n tup)) tup else updT kind ak as tup n

theorem updT_miss (kind ak as : ℕ) (tup : Word) : ∀ n, n ≤ ak → updT kind ak as tup n = tup := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; rw [updT, ifn _ _ (by omega)]; exact ih (by omega)

theorem updT_hit (kind ak as : ℕ) (tup : Word) : ∀ n, ak < n →
    updT kind ak as tup n = setW ak (newE kind as (itemW ak tup)) tup := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [updT]
    by_cases hk : ak = n
    · rw [ifp _ _ hk, hk]
    · rw [ifn _ _ hk]; exact ih (by omega)

/-- The stacks after an action, on words. -/
noncomputable def actT (nstk kind ak as : ℕ) (tup : Word) : Word :=
  if kind = 0 then tup else updT kind ak as tup nstk

theorem map_set' (f : List ℕ → Word) : ∀ (S : List (List ℕ)) (k : ℕ) (a : List ℕ),
    (S.map f).set k (f a) = (S.set k a).map f := by
  intro S
  induction S with
  | nil => intro k a; simp
  | cons b S ih =>
    intro k a
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.map_cons, List.set_cons_succ, List.set_cons_succ, List.map_cons, ih]

theorem item_encT (S : List (List ℕ)) (k : ℕ) (hk : k < S.length) :
    itemW k (encT S) = entryOf (S.getD k []) := by
  unfold encT
  rw [itemW_enc, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map,
    List.getD_eq_getElem _ _ hk]

theorem actT_enc (act : Option (ℕ × Option ℕ)) (S : List (List ℕ)) :
    actT S.length (actKind act) (actK act) (actS act) (encT S) = encT (applyAct act S) := by
  rcases act with _ | ⟨k, _ | s⟩
  · rfl
  · show (if (2 : ℕ) = 0 then _ else updT 2 k 0 (encT S) S.length) = encT (S.set k (S.getD k []).tail)
    rw [ifn _ _ (by decide)]
    by_cases hk : k < S.length
    · rw [updT_hit _ _ _ _ _ hk, item_encT S k hk, newE_pop 2 0 (by decide)]
      unfold encT
      rw [setW_enc _ _ _ (by rw [List.length_map]; exact hk), map_set']
    · rw [updT_miss _ _ _ _ _ (by omega), List.set_eq_of_length_le (by omega)]
  · show (if (1 : ℕ) = 0 then _ else updT 1 k s (encT S) S.length) = encT (S.set k (s :: S.getD k []))
    rw [ifn _ _ (by decide)]
    by_cases hk : k < S.length
    · rw [updT_hit _ _ _ _ _ hk, item_encT S k hk, newE_push]
      unfold encT
      rw [setW_enc _ _ _ (by rw [List.length_map]; exact hk), map_set']
    · rw [updT_miss _ _ _ _ _ (by omega), List.set_eq_of_length_le (by omega)]

/-- The top index of stack `k`, on words. -/
noncomputable def tiT (tup : Word) (k : ℕ) : ℕ :=
  if (unpairB (itemW k tup)).2 = [] then 0
  else (unpairB (unpairB (itemW k tup)).2).1.length + 1

theorem tiT_enc (S : List (List ℕ)) (k : ℕ) : tiT (encT S) k = topIndex (S.getD k []) := by
  unfold tiT
  by_cases hk : k < S.length
  · rw [item_encT S k hk]
    unfold entryOf
    rw [unpairB_pairB]
    cases S.getD k [] with
    | nil => rfl
    | cons a st =>
      rw [encCons, ifn _ _ (by simp [pairBits]), unpairB_pairB, un_length]
      rfl
  · have h1 : itemW k (encT S) = [] := by
      unfold encT
      rw [itemW_enc, List.getD_eq_default _ _ (by rw [List.length_map]; omega)]
    rw [h1, List.getD_eq_default _ _ (by omega)]
    rfl

/-- One step of the code on configuration words. -/
noncomputable def gsim (c : Code) (y : Word) : Word :=
  pairB (un (encPc (astep c.prog (decPc (unpairB y).1.length) (unpairB (unpairB y).2).1.length
      (tiT (unpairB (unpairB y).2).2)).1))
    (pairB (un (astep c.prog (decPc (unpairB y).1.length) (unpairB (unpairB y).2).1.length
        (tiT (unpairB (unpairB y).2).2)).2.1)
      (actT c.nstk
        (actKind (astep c.prog (decPc (unpairB y).1.length) (unpairB (unpairB y).2).1.length
          (tiT (unpairB (unpairB y).2).2)).2.2)
        (actK (astep c.prog (decPc (unpairB y).1.length) (unpairB (unpairB y).2).1.length
          (tiT (unpairB (unpairB y).2).2)).2.2)
        (actS (astep c.prog (decPc (unpairB y).1.length) (unpairB (unpairB y).2).1.length
          (tiT (unpairB (unpairB y).2).2)).2.2)
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_14
        (unpairB (unpairB y).2).2))

theorem gsim_enc (c : Code) (cfg : Cfg) (h : cfg.stk.length = c.nstk) :
    gsim c (encC cfg) = encC (step c.prog cfg) := by
  have ht : tiT (encT cfg.stk) = fun k => topIndex (cfg.stk.getD k []) := funext (tiT_enc _)
  unfold gsim encC
  rw [unpairB_pairB, unpairB_pairB]
  simp only [un_length]
  rw [decPc_encPc, ht, ← h, actT_enc, step_eq]

theorem wSetW : ∀ (k : ℕ) {new tup : α → Word}, W e new → W e tup →
    W e (fun y => setW k (new y) (tup y)) := by
  intro k
  induction k with
  | zero => intro new tup hn ht; exact wEq (wPair hn (wSnd ht)) (fun _ => rfl)
  | succ k ih => intro new tup hn ht; exact wEq (wPair (wFst ht) (ih hn (wSnd ht))) (fun _ => rfl)

theorem wNewE {kind as : α → ℕ} {en : α → Word} (hk : N e kind) (ha : N e as) (he : W e en) :
    W e (fun y => newE (kind y) (as y) (en y)) :=
  wEq (propIf (nEq hk (nK 1))
    (wPair (nAdd (wLen (wFst he)) (nK 1)) (wPair ha (wSnd he)))
    (wPair (nSub (wLen (wFst he)) (nK 1)) (wSnd (wSnd he)))) (fun _ => rfl)

theorem wUpdT {kind ak as : α → ℕ} {tup : α → Word} (hk : N e kind) (hak : N e ak) (ha : N e as)
    (ht : W e tup) : ∀ n, W e (fun y => updT (kind y) (ak y) (as y) (tup y) n) := by
  intro n
  induction n with
  | zero => exact ht
  | succ n ih =>
    exact wEq (propIf (nEq hak (nK n)) (wSetW n (wNewE hk ha (wItem (nK n) ht)) ht) ih)
      (fun _ => rfl)

theorem nTiT {tup : α → Word} (ht : W e tup) (k : ℕ) : N e (fun y => tiT (tup y) k) := by
  have h := wSnd (wItem (nK (e := e) k) ht)
  exact wEq (nIf (wSame h (wK [])) (nK 0) (nAdd (wLen (wFst h)) (nK 1))) (fun _ => rfl)

theorem gsim_time (c : Code) : WordTime (gsim c) := by
  have hp : N (id : Word → Word) (fun y => (unpairB y).1.length) := wLen (wFst wId)
  have hv : N (id : Word → Word) (fun y => (unpairB (unpairB y).2).1.length) :=
    wLen (wFst (wSnd wId))
  have htup : W (id : Word → Word) (fun y => (unpairB (unpairB y).2).2) := wSnd (wSnd wId)
  have hE := wAstep c.prog hp hv (nTiT htup)
  have hA1 := wEq (wFst hE) (fun y => enc5_1 _)
  have hA2 := wEq (wFst (wSnd hE)) (fun y => enc5_2 _)
  have hKind := wEq (wFst (wSnd (wSnd hE))) (fun y => enc5_3 _)
  have hAk := wEq (wFst (wSnd (wSnd (wSnd hE)))) (fun y => enc5_4 _)
  have hAs := wEq (wSnd (wSnd (wSnd (wSnd hE)))) (fun y => enc5_5 _)
  have hact := propIf (nEq hKind (nK 0)) htup (wUpdT hKind hAk hAs htup c.nstk)
  exact realize (wEq (wPair hA1 (wPair hA2 hact)) (fun _ => rfl))

/-! ## The simulator on the real run -/

theorem set_len : ∀ (l : List Word) (k : ℕ) (a : Word), k < l.length →
    (encList id (l.set k a)).length + 2 * (l.getD k []).length
      = (encList id l).length + 2 * a.length := by
  intro l
  induction l with
  | nil => intro k a h; simp at h
  | cons b l ih =>
    intro k a h
    cases k with
    | zero =>
      rw [List.set_cons_zero, encCons, encCons, pairB_length, pairB_length]
      show 2 * a.length + _ + 1 + 2 * b.length = 2 * b.length + _ + 1 + 2 * a.length
      omega
    | succ k =>
      have := ih k a (by simpa using h)
      rw [List.set_cons_succ, encCons, encCons, pairB_length, pairB_length]
      show _ + 2 * (l.getD k []).length = _
      omega

theorem entry_len (st : List ℕ) :
    (entryOf st).length = 2 * st.length + (encList un st).length + 1 := by
  unfold entryOf; rw [pairB_length, un_length]

theorem entry_push (s : ℕ) (st : List ℕ) :
    (entryOf (s :: st)).length = (entryOf st).length + 2 * s + 3 := by
  rw [entry_len, entry_len, encCons, pairB_length, un_length, List.length_cons]; omega

theorem entry_tail (st : List ℕ) : (entryOf st.tail).length ≤ (entryOf st).length := by
  cases st with
  | nil => exact Nat.le_refl _
  | cons a st => rw [List.tail_cons, entry_push]; omega

theorem encT_act_len (act : Option (ℕ × Option ℕ)) (S : List (List ℕ)) (Bd : ℕ)
    (hs : ∀ k s, act = some (k, some s) → s ≤ Bd) :
    (encT (applyAct act S)).length ≤ (encT S).length + 2 * (2 * Bd + 3) := by
  have key : ∀ (k : ℕ) (st : List ℕ), k < S.length →
      (encT (S.set k st)).length + 2 * (entryOf (S.getD k [])).length
        = (encT S).length + 2 * (entryOf st).length := by
    intro k st hk
    unfold encT
    have := set_len (S.map entryOf) k (entryOf st) (by rw [List.length_map]; exact hk)
    rw [map_set', List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk),
      List.getElem_map] at this
    rw [List.getD_eq_getElem _ _ hk]
    exact this
  rcases act with _ | ⟨k, _ | s⟩
  · exact Nat.le_add_right _ _
  · show (encT (S.set k (S.getD k []).tail)).length ≤ _
    by_cases hk : k < S.length
    · have h1 := key k (S.getD k []).tail hk
      have h2 := entry_tail (S.getD k [])
      omega
    · rw [List.set_eq_of_length_le (by omega)]; omega
  · show (encT (S.set k (s :: S.getD k []))).length ≤ _
    by_cases hk : k < S.length
    · have h1 := key k (s :: S.getD k []) hk
      have h2 := entry_push s (S.getD k [])
      have h3 := hs k s rfl
      omega
    · rw [List.set_eq_of_length_le (by omega)]; omega

theorem encC_len (cfg : Cfg) :
    (encC cfg).length = 2 * encPc cfg.pc + 2 * cfg.state + (encT cfg.stk).length + 2 := by
  unfold encC; rw [pairB_length, pairB_length, un_length, un_length]; omega

theorem R_step (c : Code) (input : List ℕ) (t : ℕ) :
    R c input (t + 1) = step c.prog (R c input t) := by
  unfold R Code.run
  rw [Function.iterate_succ_apply']

theorem grow (c : Code) (input : List ℕ) (hin : ∀ a ∈ input, a ≤ 1) (t : ℕ) :
    (encC (R c input (t + 1))).length ≤ (encC (R c input t)).length + (8 * bnd c + 8) := by
  have hrb := run_bound c input hin t
  have hA := astep_bound c (R c input t).pc (R c input t).state
    (fun k => topIndex (stk c input k t)) hrb.2.1
  have hR := R_succ c input t
  have hT := encT_act_len (actR c input t).2.2 (R c input t).stk (bnd c) hA.2.2
  have hpc : encPc (actR c input t).1 ≤ bnd c + 1 := by
    cases hp : (actR c input t).1 with
    | none => exact Nat.zero_le _
    | some m => exact Nat.succ_le_succ (hA.1 m hp)
  have hst : (actR c input t).2.1 ≤ bnd c := hA.2.1
  rw [encC_len, encC_len, hR]
  simp only []
  omega

/-- One step, cut at the growth of the real run. -/
noncomputable def gcut (c : Code) (y : Word) : Word := (gsim c y).take (y.length + (8 * bnd c + 8))

theorem gcut_time (c : Code) : WordTime (gcut c) := by
  obtain ⟨g, hg, hge⟩ : W (id : Word → Word) (gsim c) := ⟨_, gsim_time c, fun _ => rfl⟩
  have h : W (id : Word → Word) (gsim c) := ⟨g, hg, hge⟩
  exact realize (wEq (wTake (nAdd (wLen wId) (nK (8 * bnd c + 8))) h) (fun _ => rfl))

theorem sim_iter (c : Code) (input : List ℕ) (hin : ∀ a ∈ input, a ≤ 1) : ∀ t,
    (gcut c)^[t] (encC (c.init input)) = encC (R c input t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold gcut
    rw [gsim_enc c _ (R_len c input t), ← R_step,
      List.take_of_length_le (grow c input hin t)]

theorem wSim (c : Code) {cnt : α → ℕ} {arg : α → Word} (hc : N e cnt) (ha : W e arg) :
    W e (fun y => (gcut c)^[cnt y] (arg y)) := by
  have hi : WordTime (fun s => (gcut c)^[((unpairB s).1).length] ((unpairB s).2)) :=
    cpt_iter (gcut_time c) (8 * bnd c + 8)
      (fun y => by unfold gcut; rw [List.length_take]; omega) cpt_unpairB1 cpt_unpairB2
  refine wEq (wOne (wPair hc ha) hi) (fun x => ?_)
  show (gcut c)^[((unpairB (pairB (un (cnt x)) (arg x))).1).length]
    ((unpairB (pairB (un (cnt x)) (arg x))).2) = _
  rw [unpairB_pairB]
  simp only [un_length]

/-! ## Binary to unary under a cap -/

/-- The number of a word, each power of two cut at `cap`. -/
noncomputable def numU (cap : ℕ) (w : Word) : ℕ :=
  ((List.range w.length).flatMap
    (fun i => if w.getD i false = true then un (min (2 ^ i) cap) else [])).length

theorem num_snoc : ∀ (l : List Bool) (a : Bool),
    num (l ++ [a]) = num l + (if a then 2 ^ l.length else 0)
  | [], a => by cases a <;> simp [num]
  | b :: l, a => by
    have := num_snoc l a
    rw [List.cons_append, num, num, this, List.length_cons, pow_succ]
    cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split <;> omega

theorem numU_eq (cap : ℕ) (w : Word) (h : 2 ^ w.length ≤ cap) : numU cap w = num w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.length_append, List.length_cons, List.length_nil] at h
    have hl : 2 ^ l.length ≤ cap :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)).trans h
    unfold numU at ih ⊢
    rw [List.length_append, List.length_cons, List.length_nil, List.range_succ,
      List.flatMap_append, List.length_append, num_snoc]
    have e1 : (List.range l.length).flatMap
        (fun i => if (l ++ [a]).getD i false = true then un (min (2 ^ i) cap) else [])
        = (List.range l.length).flatMap
          (fun i => if l.getD i false = true then un (min (2 ^ i) cap) else []) := by
      apply List.flatMap_congr
      intro i hi
      have hi' := List.mem_range.mp hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', ← List.getD_eq_getElem?_getD]
    have e2 : (l ++ [a]).getD l.length false = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    rw [e1, ih hl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e2]
    cases a
    · simp
    · simp only [ite_true, un_length]
      rw [Nat.min_eq_left hl]

theorem nNumU {cap : α → ℕ} {w : α → Word} (hc : N e cap) (hw : W e w) :
    N e (fun y => numU (cap y) (w y)) :=
  wLen (wRange (n := fun y => (w y).length)
    (f := fun i y => if (w y).getD i false = true then un (min (2 ^ i) (cap y)) else [])
    (wLen hw)
    (propIf (bTrue (bGet (wLift hw) (wIndex (e := e))))
      (nCapPow (nK 2) (wIndex (e := e)) (wLift hc)) (wK [])))

/-! ## The real oracle as a polynomial-time function of a padded query -/

/-- The input word as the machine's input symbols. -/
def xsOf (x : Word) : List ℕ := x.map (fun b => cond b 1 0)

theorem xsOf_le (x : Word) : ∀ a ∈ xsOf x, a ≤ 1 := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  cases b <;> simp

noncomputable def px (w : Word) : Word := (unpairB w).1
noncomputable def pf (w : Word) : ℕ := (unpairB (unpairB w).2).1.length
noncomputable def pt (w : Word) : Word := (unpairB (unpairB (unpairB w).2).2).1
noncomputable def pkk (w : Word) : ℕ := (unpairB (unpairB (unpairB (unpairB w).2).2).2).1.length
noncomputable def pjj (w : Word) : Word :=
  (unpairB (unpairB (unpairB (unpairB (unpairB w).2).2).2).2).1
noncomputable def pii (w : Word) : ℕ :=
  (unpairB (unpairB (unpairB (unpairB (unpairB w).2).2).2).2).2.length

/-- The inside of a query word. -/
noncomputable def inner (x : Word) (f : ℕ) (t : Word) (k : ℕ) (j : Word) (i : ℕ) : Word :=
  pairB x (pairB (un f) (pairB t (pairB (un k) (pairB j (un i)))))

theorem parse_inner (x : Word) (f : ℕ) (t : Word) (k : ℕ) (j : Word) (i : ℕ) :
    px (inner x f t k j i) = x ∧ pf (inner x f t k j i) = f ∧ pt (inner x f t k j i) = t ∧
      pkk (inner x f t k j i) = k ∧ pjj (inner x f t k j i) = j ∧ pii (inner x f t k j i) = i := by
  unfold px pf pt pkk pjj pii inner
  simp only [unpairB_pairB, un_length, and_self]

/-- The bit of the real certificate asked for by the inside `w` of a query, with powers of two
cut at `cap`. -/
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_15
noncomputable def Gin (c : Code) (pW : Polynomial ℕ) (cap : ℕ) (w : Word) : Bool :=
  if pf w = 0 then
    decide (pii w < (unpairB ((gcut c)^[numU cap (pt w)] (encC (c.init (xsOf (px w)))))).1.length)
  else if pf w = 1 then
    decide (pii w < (unpairB (unpairB
      ((gcut c)^[numU cap (pt w)] (encC (c.init (xsOf (px w)))))).2).1.length)
  else if pf w = 2 then
    (binW (pW.eval (px w).length + (px w).length + 2)
      (unpairB (itemW (pkk w) (unpairB (unpairB
        ((gcut c)^[numU cap (pt w)] (encC (c.init (xsOf (px w)))))).2).2)).1.length).getD (pii w) false
  else
    decide (pii w < (if numU cap (pjj w) < (unpairB (itemW (pkk w) (unpairB (unpairB
        ((gcut c)^[numU cap (pt w)] (encC (c.init (xsOf (px w)))))).2).2)).1.length
      then (itemW ((unpairB (itemW (pkk w) (unpairB (unpairB
          ((gcut c)^[numU cap (pt w)] (encC (c.init (xsOf (px w)))))).2).2)).1.length - 1
            - numU cap (pjj w))
        (unpairB (itemW (pkk w) (unpairB (unpairB
          ((gcut c)^[numU cap (pt w)] (encC (c.init (xsOf (px w)))))).2).2)).2).length
      else 0))

theorem enc_un_map (S : List ℕ) : encList un S = encList id (S.map un) := by
  unfold encList
  rw [List.flatMap_map]
  rfl

theorem item_un (S : List ℕ) (m : ℕ) : (itemW m (encList un S)).length = S.getD m 0 := by
  rw [enc_un_map, itemW_enc]
  by_cases h : m < S.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map, un_length,
      List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), List.getD_eq_default _ _ (by omega)]
    rfl

theorem el_eq (S : List ℕ) (pos : ℕ) :
    el S pos = if pos < S.length then S.getD (S.length - 1 - pos) 0 else 0 := by
  unfold el
  by_cases h : pos < S.length
  · rw [ifp _ _ h, List.getD_eq_getElem _ _ (by rw [List.length_reverse]; exact h),
      List.getElem_reverse, List.getD_eq_getElem _ _ (by omega)]
  · rw [ifn _ _ h, List.getD_eq_default _ _ (by rw [List.length_reverse]; omega)]

theorem entry_spec (c : Code) (input : List ℕ) (k τ : ℕ) :
    (unpairB (itemW k (encT (R c input τ).stk))).1.length = (stk c input k τ).length ∧
      (unpairB (itemW k (encT (R c input τ).stk))).2 = encList un (stk c input k τ) := by
  by_cases hk : k < c.nstk
  · rw [item_encT _ k (by rw [R_len]; exact hk)]
    unfold entryOf
    rw [unpairB_pairB, un_length]
    exact ⟨rfl, rfl⟩
  · have h1 : itemW k (encT (R c input τ).stk) = [] := by
      unfold encT
      rw [itemW_enc, List.getD_eq_default _ _ (by rw [List.length_map, R_len]; omega)]
    rw [h1, stk_out c input k τ hk]
    exact ⟨rfl, rfl⟩

/-- On the inside of a query, `Gin` is the oracle of the real run. -/
theorem Gin_correct (c : Code) (pW : Polynomial ℕ) (cap : ℕ) (x : Word) (f : ℕ) (t : Word)
    (k : ℕ) (j : Word) (i : ℕ) (ht : 2 ^ t.length ≤ cap) (hj : 2 ^ j.length ≤ cap) :
    Gin c pW cap (inner x f t k j i)
      = βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2) f t k j i := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := parse_inner x f t k j i
  unfold Gin
  rw [e1, e2, e3, e4, e5, e6, numU_eq cap t ht, numU_eq cap j hj,
    sim_iter c (xsOf x) (xsOf_le x) (num t)]
  have hc : encC (R c (xsOf x) (num t)) = pairB (un (encPc (R c (xsOf x) (num t)).pc))
      (pairB (un (R c (xsOf x) (num t)).state) (encT (R c (xsOf x) (num t)).stk)) := rfl
  rw [hc, unpairB_pairB, unpairB_pairB, un_length, un_length,
    (entry_spec c (xsOf x) k (num t)).1, (entry_spec c (xsOf x) k (num t)).2]
  rcases f with _ | _ | _ | f
  · rfl
  · rfl
  · rfl
  · show decide (i < _) = decide (i < el (stk c (xsOf x) k (num t)) (num j))
    rw [el_eq]
    by_cases h : num j < (stk c (xsOf x) k (num t)).length
    · rw [ifp _ _ h, ifp _ _ h, item_un]
    · rw [ifn _ _ h, ifn _ _ h]

/-! ## The oracle function is polynomial-time, and its language is in EXP -/

theorem wEncRange (n : ℕ) {f : ℕ → α → Word} (h : ∀ k, W e (f k)) :
    W e (fun y => encList id ((List.range n).map (fun k => f k y))) := by
  induction n with
  | zero => exact wK []
  | succ n ih =>
    refine wEq (wApp ih (wPair (h n) (wK []))) (fun y => ?_)
    rw [List.range_succ, List.map_append, encApp, List.map_cons, List.map_nil, encCons]
    rfl

theorem init_stk (c : Code) (input : List ℕ) :
    (c.init input).stk = (List.range c.nstk).map (fun k => if k = c.kin then input else []) := by
  unfold Code.init
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_set, List.getElem_replicate, List.getElem_map, List.getElem_range]
    by_cases h : c.kin = i
    · simp [h]
    · simp [h, Ne.symm h]

theorem xs_flat (x : Word) : encList un (xsOf x) = (List.range x.length).flatMap
    (fun i => if x.getD i false = true then pairB (un 1) [] else pairB (un 0) []) := by
  have h := rangeGet x false
  have e : x.flatMap (fun b => pairB (un (cond b 1 0)) [])
      = ((List.range x.length).map (fun i => x.getD i false)).flatMap
        (fun b => pairB (un (cond b 1 0)) []) := by rw [h]
  unfold encList xsOf
  rw [List.flatMap_map, e, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  cases x.getD i false <;> rfl

theorem wInit (c : Code) {x : α → Word} (hx : W e x) :
    W e (fun y => encC (c.init (xsOf (x y)))) := by
  have hXs : W e (fun y => encList un (xsOf (x y))) := by
    refine wEq (wRange (n := fun y => (x y).length)
      (f := fun i y => if (x y).getD i false = true then pairB (un 1) [] else pairB (un 0) [])
      (wLen hx) (propIf (bTrue (bGet (wLift hx) (wIndex (e := e))))
        (wK (pairB (un 1) [])) (wK (pairB (un 0) [])))) (fun y => ?_)
    rw [xs_flat]
  have hen : ∀ k, W e (fun y => entryOf (if k = c.kin then xsOf (x y) else [])) := by
    intro k
    by_cases hk : k = c.kin
    · refine wEq (wPair (wLen hx) hXs) (fun y => ?_)
      rw [ifp _ _ hk]
      unfold entryOf xsOf
      rw [List.length_map]
    · refine wEq (wK (entryOf [])) (fun y => ?_)
      rw [ifn _ _ hk]
  refine wEq (wPair (nK (c.pc₀ + 1)) (wPair (nK c.state₀) (wEncRange c.nstk hen))) (fun y => ?_)
  unfold encC encT
  rw [init_stk, List.map_map]
  rfl

theorem bGin (c : Code) (pW : Polynomial ℕ) {cap : α → ℕ} {w : α → Word} (hcap : N e cap)
    (hw : W e w) : B e (fun y => Gin c pW (cap y) (w y)) := by
  have hx : W e (fun y => px (w y)) := wFst hw
  have hf : N e (fun y => pf (w y)) := wLen (wFst (wSnd hw))
  have ht : W e (fun y => pt (w y)) := wFst (wSnd (wSnd hw))
  have hk : N e (fun y => pkk (w y)) := wLen (wFst (wSnd (wSnd (wSnd hw))))
  have hj : W e (fun y => pjj (w y)) := wFst (wSnd (wSnd (wSnd (wSnd hw))))
  have hi : N e (fun y => pii (w y)) := wLen (wSnd (wSnd (wSnd (wSnd (wSnd hw)))))
  have hcfg := wSim c (nNumU hcap ht) (wInit c hx)
  have hP := wLen (wFst hcfg)
  have hV := wLen (wFst (wSnd hcfg))
  have hen := wItem hk (wSnd (wSnd hcfg))
  have hh := wLen (wFst hen)
  have hW2 := nAdd (nAdd (nPoly pW hx) (wLen hx)) (nK 2)
  have hpos := nNumU hcap hj
  exact bIf (nEq hf (nK 0)) (nLt hi hP)
    (bIf (nEq hf (nK 1)) (nLt hi hV)
    (bIf (nEq hf (nK 2)) (bGet (wBin hW2 hh) hi)
      (nLt hi (nIf (nLt hpos hh)
        (wLen (wItem (nSub (nSub hh (nK 1)) hpos) (wSnd hen))) (nK 0)))))

open PEqualNP.Library.Machines.ExpPad in
theorem hd_expPad' (q : Word) : hd (expPad q) = un (2 ^ q.length) := by
  unfold hd expPad
  induction (2 ^ q.length) with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

open PEqualNP.Library.Machines.ExpPad in
theorem dropN_expPad' (q : Word) : dropN (expPad q) = q := by
  unfold dropN expPad
  induction (2 ^ q.length) with
  | zero => simp
  | succ m ih => simp [List.replicate_succ]

/-- The language of the queries whose bit in the real certificate is true is in EXP. -/
theorem oracle_exp (c : Code) (pW : Polynomial ℕ) :
    ({q | Gin c pW (2 ^ q.length) (dropN q) = true} : Language Bool) ∈ EXP := by
  have hB : B (id : Word → Word) (fun z => Gin c pW (hd z).length (dropN (dropN z))) :=
    bGin c pW (wLen (wOne wId cpt_hd)) (wOne (wOne wId cpt_dropN) cpt_dropN)
  have hpoly : ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun z : Word => Gin c pW (hd z).length (dropN (dropN z))) := by
    obtain ⟨g, ⟨m⟩, hm⟩ := hB
    have e (x : Word) : g x = [Gin c pW (hd x).length (dropN (dropN x))] := hm x
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    have := m.outputsFun x
    rw [e x] at this
    exact this
  obtain ⟨p, hp⟩ := PEqualNP.Library.Machines.time_of_polyTime hpoly
  obtain ⟨k, hk⟩ := PEqualNP.Library.Universal.expTime_bound p
  have h := PEqualNP.Library.Machines.comp_time (fun x : List Bool => x) (fun x : List Bool => x)
    Computability.encodeBool PEqualNP.Library.Machines.ExpPad.expPad
    (fun z : Word => Gin c pW (hd z).length (dropN (dropN z)))
    (fun n : ℕ => 8 * 2 ^ n + 8 * n + 8) (fun n => p.eval n) (fun n => 2 ^ n + n + 1)
    PEqualNP.Library.Machines.ExpPad.expPad_time hp (fun _ _ hxy => eval_mono p hxy)
    (fun a => by
      show (PEqualNP.Library.Machines.ExpPad.expPad a).length ≤ _
      unfold PEqualNP.Library.Machines.ExpPad.expPad
      simp
      omega)
  refine ⟨k, fun q => Gin c pW (hd (PEqualNP.Library.Machines.ExpPad.expPad q)).length
    (dropN (dropN (PEqualNP.Library.Machines.ExpPad.expPad q))), fun q => ?_,
    PEqualNP.Library.Machines.time_mono h hk⟩
  dsimp only
  rw [hd_expPad', dropN_expPad', un_length]
  exact Iff.rfl

theorem inner_len (x : Word) (f : ℕ) (t : Word) (k : ℕ) (j : Word) (i : ℕ) :
    (inner x f t k j i).length
      = 2 * x.length + 2 * f + 2 * t.length + 2 * k + 2 * j.length + i + 5 := by
  unfold inner
  simp only [pairB_length, un_length]
  omega

/-- With circuits for EXP: for every query length a circuit code on which the evaluator gives
the bits of the real certificate, on all queries that fit the length. -/
theorem code_for (hE : EXP ⊆ PEqualNP.CircuitLowerBounds.PPoly) (c : Code) (pW : Polynomial ℕ) :
    ∃ sp : Polynomial ℕ, ∀ Nq : ℕ, ∃ code : Word, code.length ≤ cb Nq (sp.eval Nq) ∧
      ∀ (x : Word) (f : ℕ) (t : Word) (k : ℕ) (j : Word) (i : ℕ),
        (inner x f t k j i).length + 1 ≤ Nq →
        βq code x Nq f t k j i
          = βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2) f t k j i := by
  obtain ⟨sp, hsp⟩ := hE (oracle_exp c pW)
  refine ⟨sp, fun Nq => ?_⟩
  obtain ⟨C, hfan, hsize, hdec⟩ := hsp Nq
  obtain ⟨c0, hc0, hev⟩ := code_exists C hfan Nq (sp.eval Nq) hsize
  refine ⟨c0, hc0, fun x f t k j i hlen => ?_⟩
  have hq : (padq Nq (inner x f t k j i)).length = Nq := padq_length _ _ hlen
  have hil := inner_len x f t k j i
  show evq (c0, padq Nq (inner x f t k j i)) = _
  rw [hev _ hq]
  have h1 := hdec _ hq
  have h2 : (padq Nq (inner x f t k j i)) ∈
      ({q | Gin c pW (2 ^ q.length) (dropN q) = true} : Language Bool) ↔
      Gin c pW (2 ^ Nq) (inner x f t k j i) = true := by
    show Gin c pW (2 ^ (padq Nq (inner x f t k j i)).length)
      (dropN (padq Nq (inner x f t k j i))) = true ↔ _
    rw [hq, dropN_padq]
  rw [← Gin_correct c pW (2 ^ Nq) x f t k j i
    (Nat.pow_le_pow_right (by norm_num) (by omega))
    (Nat.pow_le_pow_right (by norm_num) (by omega))]
  exact Bool.eq_iff_iff.mpr (h1.trans h2)

/-! # M3: assembly -/

theorem chk_complete' (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (W W2 Bc : ℕ)
    (he0 : ∀ t' : List Bool, t'.length = W →
      sv β Bc 0 t' 0 [] = encPc (R c input (num t')).pc)
    (he1 : ∀ t' : List Bool, t'.length = W → sv β Bc 1 t' 0 [] = (R c input (num t')).state)
    (he2 : ∀ (t' : List Bool) (k' : ℕ), t'.length = W → k' < c.nstk →
      wv β W2 2 t' k' = binW W2 (stk c input k' (num t')).length)
    (he3 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool), t'.length = W → k' < c.nstk →
      j'.length = W2 → sv β Bc 3 t' k' j' = el (stk c input k' (num t')) (num j'))
    (hh : ∀ t k, t < 2 ^ W → (stk c input k t).length + 1 < 2 ^ W2)
    (hout : c.outputsWithin input (2 ^ W - 1) [1])
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_16
    (t j : List Bool) (u : ℕ) (ht : t.length = W) (hj : j.length = W2) :
    ChkInit c input β W W2 Bc u ∧ ChkStep c β W2 Bc t j ∧ ChkFinal c β W W2 Bc := by
  have hpos : 0 < 2 ^ W := Nat.pow_pos (by norm_num)
  have hst' : (succW t).length = W := by rw [succW_length]; exact ht
  refine ⟨?_, ?_, ?_⟩
  · -- the initial row
    have hz : num (binW W 0) = 0 := num_binW W 0 hpos
    refine ⟨by rw [he0 _ (binW_length _ _), hz]; rfl, by rw [he1 _ (binW_length _ _), hz]; rfl,
      fun k hk => ?_⟩
    have hs0 : stk c input k (num (binW W 0)) = stk0 c input k := by rw [hz]; rfl
    by_cases hkin : k = c.kin
    · rw [ifp _ _ hkin]
      have hst0 : stk0 c input k = input := by
        rw [stk0_eq, ifp _ _ (show c.kin = k ∧ c.kin < c.nstk from ⟨hkin.symm, hkin ▸ hk⟩)]
      have hinl : input.length + 1 < 2 ^ W2 := by
        have := hh 0 k hpos
        rw [stk_zero, hst0] at this
        exact this
      refine ⟨by rw [he2 _ _ (binW_length _ _) hk, hs0, hst0], fun hu => ?_⟩
      rw [he3 _ _ _ (binW_length _ _) hk (binW_length _ _), hs0, hst0, num_binW _ _ (by omega)]
    · rw [ifn _ _ hkin]
      have hst0 : stk0 c input k = [] := by
        rw [stk0_eq, ifn _ _ (show ¬ (c.kin = k ∧ c.kin < c.nstk) from fun h => hkin h.1.symm)]
      rw [he2 _ _ (binW_length _ _) hk, hs0, hst0]
      rfl
  · -- one step
    intro hsn
    have hτ : num (succW t) = num t + 1 := num_succW t hsn
    have hτlt : num t < 2 ^ W := by have := num_lt t; rw [ht] at this; exact this
    have hti : tiW β W2 Bc c.nstk t
        = fun k => topIndex (stk c input k (num t)) := by
      funext k
      unfold tiW
      by_cases hk : k < c.nstk
      · rw [ifp _ _ hk, he2 _ _ ht hk, he3 _ _ _ ht hk (by rw [pred0_length, binW_length]),
          topIndex_el]
        have hl := hh (num t) k hτlt
        rw [num_binW _ _ (by omega), pred0_binW _ _ (by omega), num_binW _ _ (by omega)]
      · rw [ifn _ _ hk, stk_out c input k _ hk]
        rfl
    have hact : astep c.prog (decPc (sv β Bc 0 t 0 []))
        (sv β Bc 1 t 0 []) (tiW β W2 Bc c.nstk t)
        = actR c input (num t) := by
      unfold actR
      rw [he0 _ ht, he1 _ ht, decPc_encPc, hti]
    rw [hact]
    have hR := R_succ c input (num t)
    refine ⟨by rw [he0 _ hst', hτ, hR], by rw [he1 _ hst', hτ, hR], fun k hk => ?_⟩
    have hs := stk_succ c input k (num t)
    have hl := hh (num t) k hτlt
    have hjl : num j < 2 ^ W2 := by have := num_lt j; rw [hj] at this; exact this
    rw [he2 _ _ hst' hk, he2 _ _ ht hk, he3 _ _ _ hst' hk hj, he3 _ _ _ ht hk hj, hτ]
    generalize (actR c input (num t)).2.2 = act at hs
    match act, hs with
    | none, hs =>
      simp only [] at hs ⊢
      rw [hs]
      exact ⟨rfl, rfl⟩
    | some (k0, some s), hs =>
      simp only [] at hs ⊢
      by_cases hkk : k0 = k
      swap
      · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)] at hs
        rw [ifn _ _ hkk, hs]
        exact ⟨rfl, rfl⟩
      rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)] at hs
      rw [ifp _ _ hkk, hs, List.length_cons]
      refine ⟨(succW_binW _ _ hl).symm, by rw [num_binW _ _ hl]; omega, fun he => ?_, fun hne => ?_⟩
      · have : num j = (stk c input k (num t)).length := by
          rw [he, num_binW _ _ (by omega)]
        rw [this, el_cons_top]
      · have hnj : num j ≠ (stk c input k (num t)).length := by
          intro he
          apply hne
          apply num_inj _ _ (by rw [hj, binW_length])
          rw [he, num_binW _ _ (by omega)]
        rcases Nat.lt_or_ge (num j) (stk c input k (num t)).length with h | h
        · exact el_cons_lt s _ _ h
        · rw [el_ge _ _ (by rw [List.length_cons]; omega), el_ge _ _ h]
    | some (k0, none), hs =>
      simp only [] at hs ⊢
      by_cases hkk : k0 = k
      swap
      · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)] at hs
        rw [ifn _ _ hkk, hs]
        exact ⟨rfl, rfl⟩
      rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)] at hs
      rw [ifp _ _ hkk, hs, List.length_tail]
      refine ⟨(pred0_binW _ _ (by omega)).symm, fun hne => ?_⟩
      have hnj : num j ≠ (stk c input k (num t)).length - 1 := by
        intro he
        apply hne
        apply num_inj _ _ (by rw [hj, pred0_length, binW_length])
        rw [he, pred0_binW _ _ (by omega), num_binW _ _ (by omega)]
      rcases Nat.lt_or_ge (num j) ((stk c input k (num t)).length - 1) with h | h
      · exact el_tail _ _ h
      · rw [el_ge _ _ (by rw [List.length_tail]; exact h), el_ge _ _ (by omega)]
  · -- the last row
    have hT : num (binW W (2 ^ W - 1)) = 2 ^ W - 1 := num_binW _ _ (by omega)
    have hpcT : (R c input (2 ^ W - 1)).pc = none := hout.1
    have hstk : stk c input c.kout (2 ^ W - 1) = [1] := hout.2
    have hk : c.kout < c.nstk := by
      by_contra hk
      rw [stk_out c input _ _ hk] at hstk
      exact absurd hstk (by simp)
    refine ⟨by rw [he0 _ (binW_length _ _), hT, hpcT]; rfl, hk,
      by rw [he2 _ _ (binW_length _ _) hk, hT, hstk]; rfl, ?_⟩
    rw [he3 _ _ _ (binW_length _ _) hk (binW_length _ _), hT, hstk]
    have h0 : num (binW W2 0) = 0 := num_binW _ _ (Nat.pow_pos (by norm_num))
    rw [h0]
    rfl

theorem sv_congr (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Bc f : ℕ) (t : List Bool)
    (k : ℕ) (j : List Bool) (h : ∀ i, i < Bc → β f t k j i = β' f t k j i) :
    sv β Bc f t k j = sv β' Bc f t k j := by
  unfold sv
  congr 1
  exact List.filter_congr (fun i hi => h i (List.mem_range.mp hi))

theorem wv_congr (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 f : ℕ) (t : List Bool)
    (k : ℕ) (h : ∀ i, i < W2 → β f t k [] i = β' f t k [] i) :
    wv β W2 f t k = wv β' W2 f t k := by
  unfold wv
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

theorem chkInit_mono (c : Code) (input : List ℕ)
    (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc u0 u : ℕ)
    (h : ChkInit c input β Wt W2 Bc u0) (hu : input.length ≤ u) : ChkInit c input β Wt W2 Bc u := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun k hk => ?_⟩
  have := h3 k hk
  by_cases hkk : k = c.kin
  · rw [ifp _ _ hkk] at this ⊢
    exact ⟨this.1, fun hlt => absurd hlt (by omega)⟩
  · rw [ifn _ _ hkk] at this ⊢
    exact this

theorem big_height (n Wt m : ℕ) (hm : m ≤ n + 2 ^ Wt) : m + 1 < 2 ^ (Wt + n + 2) := by
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ Wt := Nat.one_le_two_pow
  have e : 2 ^ (Wt + n + 2) = 2 ^ Wt * 2 ^ n * 4 := by
    rw [pow_add, pow_add]; norm_num
  have h3 : 2 ^ n ≤ 2 ^ Wt * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : 2 ^ Wt ≤ 2 ^ Wt * 2 ^ n := Nat.le_mul_of_pos_right _ (by omega)
  rw [e]
  omega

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

/-- The second-level verifier: the first block holds a circuit code, the second a time word,
a position word and an input position. -/
noncomputable def chiM (c : Code) (pW pN pS : Polynomial ℕ) (q : Word × Word) : Bool :=
  chkInitB c (xsOf q.1)
      (βq (unpairB (q.2.take (pS.eval q.1.length))).1 q.1 (pN.eval q.1.length))
      (pW.eval q.1.length) (pW.eval q.1.length + q.1.length + 2) (bnd c + 1)
      (hd (List.take q.1.length ((((q.2.drop (pS.eval q.1.length)).take (pS.eval q.1.length)).drop
        (pW.eval q.1.length)).drop (pW.eval q.1.length + q.1.length + 2)))).length &&
    chkStepB c (βq (unpairB (q.2.take (pS.eval q.1.length))).1 q.1 (pN.eval q.1.length))
      (pW.eval q.1.length + q.1.length + 2) (bnd c + 1)
      (((q.2.drop (pS.eval q.1.length)).take (pS.eval q.1.length)).take (pW.eval q.1.length))
      ((((q.2.drop (pS.eval q.1.length)).take (pS.eval q.1.length)).drop
        (pW.eval q.1.length)).take (pW.eval q.1.length + q.1.length + 2)) &&
    chkFinalB c (βq (unpairB (q.2.take (pS.eval q.1.length))).1 q.1 (pN.eval q.1.length))
      (pW.eval q.1.length) (pW.eval q.1.length + q.1.length + 2) (bnd c + 1)

theorem chiM_B (c : Code) (pW pN pS : Polynomial ℕ) : B ePair (chiM c pW pN pS) := by
  have hx : W ePair (fun q : Word × Word => q.1) := pFst
  have hn : N ePair (fun q : Word × Word => q.1.length) := wLen hx
  have hs := nPoly pS hx
  have hWt := nPoly pW hx
  have hNq := nPoly pN hx
  have hW2 := nAdd (nAdd hWt hn) (nK 2)
  have hcode := wFst (wTake hs pSnd)
  have y2 := wTake hs (wDrop hs pSnd)
  have ht := wTake hWt y2
  have hj := wTake hW2 (wDrop hWt y2)
  have hu := wLen (wOne (wTake hn (wDrop hW2 (wDrop hWt y2))) cpt_hd)
  exact bAnd (bAnd (chkInit_B c (bnd c + 1) hcode hx hNq hWt hW2 hu)
    (chkStep_B c (bnd c + 1) hcode hx hNq hW2 ht hj))
    (chkFinal_B c (bnd c + 1) hcode hx hNq hWt hW2)

theorem chiM_blocks (c : Code) (pW pN pS : Polynomial ℕ) (x y1 y2 : Word)
    (h1 : y1.length = pS.eval x.length) (h2 : y2.length = pS.eval x.length) :
    chiM c pW pN pS (x, y1 ++ y2) =
      (chkInitB c (xsOf x) (βq (unpairB y1).1 x (pN.eval x.length))
        (pW.eval x.length) (pW.eval x.length + x.length + 2) (bnd c + 1)
        (hd (List.take x.length
          ((y2.drop (pW.eval x.length)).drop (pW.eval x.length + x.length + 2)))).length &&
      chkStepB c (βq (unpairB y1).1 x (pN.eval x.length))
        (pW.eval x.length + x.length + 2) (bnd c + 1) (y2.take (pW.eval x.length))
        ((y2.drop (pW.eval x.length)).take (pW.eval x.length + x.length + 2)) &&
      chkFinalB c (βq (unpairB y1).1 x (pN.eval x.length))
        (pW.eval x.length) (pW.eval x.length + x.length + 2) (bnd c + 1)) := by
  unfold chiM
  simp only []
  rw [List.take_left' h1, List.drop_left' h1, List.take_of_length_le h2.le]

theorem pow_room (a K : ℕ) : 2 ^ a + K + 1 ≤ 2 ^ (a + K + 1) := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2 : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
  have e : 2 ^ (a + K + 1) = 2 ^ a * 2 ^ K * 2 := by rw [pow_succ, pow_add]
  have h3 : 2 ^ a ≤ 2 ^ a * 2 ^ K := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : 2 ^ K ≤ 2 ^ a * 2 ^ K := Nat.le_mul_of_pos_left _ (by omega)
  rw [e]
  omega

/-- Meyer's collapse (cut 2): with polynomial-size circuits for EXP, every language of EXP is
in the second level. -/
theorem meyer (hE : EXP ⊆ PEqualNP.CircuitLowerBounds.PPoly) :
    ∀ L : Language Bool, L ∈ EXP → L ∈ SigmaP 2 := by
  rintro L ⟨k, f, hf, cM, htime⟩
  obtain ⟨c, d, hc⟩ :=
    PEqualNP.Library.Universal.compileBool cM.tm cM.inputAlphabet cM.outputAlphabet
  have hrun : ∀ z : List Bool, ∃ n, n ≤ cM.time z.length ∧
      c.outputsWithin (xsOf z) (d * n + d) [PEqualNP.Library.Universal.bitCode (f z)] := by
    intro z
    obtain ⟨n, hn, hev⟩ : ∃ n, n ≤ cM.time z.length ∧
        (flip bind (Turing.TM2.step cM.tm.m))^[n]
          (some (Turing.initList cM.tm (z.map cM.inputAlphabet.invFun))) =
        some (Turing.haltList cM.tm [cM.outputAlphabet.invFun (f z)]) :=
      ⟨(cM.outputsFun z).steps, (cM.outputsFun z).steps_le_m, (cM.outputsFun z).evals_in_steps⟩
    exact ⟨n, hn, hc z (f z) n hev⟩
  obtain ⟨K, hK⟩ := clock_bound d k
  obtain ⟨sp, hsp⟩ := code_for hE c (Polynomial.X ^ K + Polynomial.C (K + 1))
  let pW : Polynomial ℕ := Polynomial.X ^ K + Polynomial.C (K + 1)
  let pN : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * pW
    + Polynomial.C 3 * (pW + Polynomial.X + Polynomial.C 2)
    + Polynomial.C (2 * c.nstk + (bnd c + 1) + 12)
  let sp1 : Polynomial ℕ := sp.comp pN
  let cp : Polynomial ℕ := sp1 * (Polynomial.C 4 * (pN + sp1) + Polynomial.C 8)
    + Polynomial.C 2 * (pN + sp1) + Polynomial.C 3
  let pS : Polynomial ℕ := Polynomial.C 2 * cp + Polynomial.C 1 + pW
    + (pW + Polynomial.X + Polynomial.C 2) + Polynomial.X
  have hpW (n : ℕ) : pW.eval n = n ^ K + (K + 1) := by
    simp only [pW, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hpN (n : ℕ) : pN.eval n = 2 * n + 2 * pW.eval n + 3 * (pW.eval n + n + 2)
      + (2 * c.nstk + (bnd c + 1) + 12) := by
    simp only [pN, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hcp (n : ℕ) : cp.eval n = cb (pN.eval n) (sp.eval (pN.eval n)) := by
    simp only [cp, sp1, cb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp]
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_17
  have hpS (n : ℕ) : pS.eval n = 2 * cp.eval n + 1 + pW.eval n + (pW.eval n + n + 2) + n := by
    simp only [pS, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  refine ⟨{q | chiM c pW pN pS q = true}, pS,
    relOfB _ (chiM c pW pN pS) (fun _ => Iff.rfl) (chiM_B c pW pN pS), fun x => ?_⟩
  rw [alt2]
  have hA : x ∈ L ↔ c.outputsWithin (xsOf x) (2 ^ pW.eval x.length - 1) [1] := by
    obtain ⟨n0, hn0, ho⟩ := hrun x
    have hle : d * n0 + d ≤ 2 ^ pW.eval x.length - 1 := by
      have h1 : n0 ≤ 2 ^ (x.length ^ k) + k := hn0.trans (htime x.length)
      have h2 : d * n0 ≤ d * (2 ^ (x.length ^ k) + k) := Nat.mul_le_mul_left d h1
      have h3 := hK x.length
      have h4 := pow_room (x.length ^ K) K
      rw [hpW, ← Nat.add_assoc]
      omega
    constructor
    · intro hx
      have hfx := (hf x).mp hx
      rw [hfx] at ho
      have := PEqualNP.Library.Universal.Code.outputsWithin_mono c _ hle _ ho
      simpa [PEqualNP.Library.Universal.bitCode] using this
    · intro hw
      have h1 := PEqualNP.Library.Universal.Code.outputsWithin_mono c _
        (le_max_left (2 ^ pW.eval x.length - 1) (d * n0 + d)) _ hw
      have h2 := PEqualNP.Library.Universal.Code.outputsWithin_mono c _
        (le_max_right (2 ^ pW.eval x.length - 1) (d * n0 + d)) _ ho
      have heq : [1] = [PEqualNP.Library.Universal.bitCode (f x)] := h1.2.symm.trans h2.2
      apply (hf x).mpr
      cases hb : f x with
      | true => rfl
      | false => rw [hb] at heq; simp [PEqualNP.Library.Universal.bitCode] at heq
  have hxl : (xsOf x).length = x.length := List.length_map _
  have hM := meyer_oracle c (xsOf x) (xsOf_le x) (pW.eval x.length)
  rw [hxl] at hM
  have hfit : pW.eval x.length + (pW.eval x.length + x.length + 2) + x.length
      ≤ pS.eval x.length := by rw [hpS]; omega
  constructor
  · -- completeness: the code of a circuit for the real oracle passes
    intro hx
    have hout := hA.mp hx
    obtain ⟨code, hcl, hag⟩ := hsp (pN.eval x.length)
    have hc2 : 2 * code.length + 1 ≤ pS.eval x.length := by rw [hpS, hcp]; omega
    have hy1 : (pairB code (List.replicate (pS.eval x.length - (2 * code.length + 1)) false)).length
        = pS.eval x.length := by
      rw [pairB_length, List.length_replicate]; omega
    refine ⟨_, hy1, fun y2 h2 => ?_⟩
    show chiM c pW pN pS (x, _ ++ y2) = true
    rw [chiM_blocks c pW pN pS x _ y2 hy1 h2, unpairB_pairB]
    have hrb := run_bound c (xsOf x) (xsOf_le x)
    have hdom : ∀ (f' : ℕ) (t' : Word) (k' : ℕ) (j' : Word) (i : ℕ), f' ≤ 3 →
        t'.length = pW.eval x.length → k' ≤ c.nstk →
        j'.length ≤ pW.eval x.length + x.length + 2 →
        i ≤ (bnd c + 1) + (pW.eval x.length + x.length + 2) →
        βq code x (pN.eval x.length) f' t' k' j' i
          = βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2) f' t' k' j' i := by
      intro f' t' k' j' i h1 h2' h3 h4 h5
      apply hag
      rw [inner_len, hpN, h2']
      omega
    have checks := chk_complete' c (xsOf x) (βq code x (pN.eval x.length)) (pW.eval x.length)
      (pW.eval x.length + x.length + 2) (bnd c + 1)
      (fun t' ht' => by
        rw [sv_congr _ (βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2)) _ 0 t' 0 []
          (fun i hi => hdom 0 t' 0 [] i (by omega) ht' (Nat.zero_le _) (Nat.zero_le _) (by omega)),
          sv_pc]
        refine Nat.min_eq_left ?_
        show encPc (R c (xsOf x) (num t')).pc ≤ bnd c + 1
        cases hp : (R c (xsOf x) (num t')).pc with
        | none => exact Nat.zero_le _
        | some m => exact Nat.succ_le_succ ((hrb (num t')).1 m hp))
      (fun t' ht' => by
        rw [sv_congr _ (βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2)) _ 1 t' 0 []
          (fun i hi => hdom 1 t' 0 [] i (by omega) ht' (Nat.zero_le _) (Nat.zero_le _) (by omega)),
          sv_st]
        exact Nat.min_eq_left (((hrb (num t')).2.1).trans (Nat.le_succ _)))
      (fun t' k' ht' hk' => by
        rw [wv_congr _ (βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2)) _ 2 t' k'
          (fun i hi => hdom 2 t' k' [] i (by omega) ht' hk'.le (Nat.zero_le _) (by omega)), wv_h]
        rfl)
      (fun t' k' j' ht' hk' hj' => by
        rw [sv_congr _ (βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2)) _ 3 t' k' j'
          (fun i hi => hdom 3 t' k' j' i (by omega) ht' hk'.le hj'.le (by omega)), sv_sym]
        exact Nat.min_eq_left ((el_le _ _ _ ((hrb (num t')).2.2 k')).trans (Nat.le_succ _)))
      (fun t' k' ht' => big_height x.length (pW.eval x.length) _
        ((height_bound c (xsOf x) k' t').trans (by rw [hxl]; exact Nat.add_le_add_left ht'.le _)))
      hout (y2.take (pW.eval x.length))
      ((y2.drop (pW.eval x.length)).take (pW.eval x.length + x.length + 2))
      (hd (List.take x.length
        ((y2.drop (pW.eval x.length)).drop (pW.eval x.length + x.length + 2)))).length
      (by rw [List.length_take, h2]; omega)
      (by rw [List.length_take, List.length_drop, h2]; omega)
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨(chkInitB_iff _ _ _ _ _ _ _).mpr checks.1, (chkStepB_iff _ _ _ _ _ _).mpr checks.2.1⟩,
      (chkFinalB_iff _ _ _ _ _).mpr checks.2.2⟩
  · -- soundness: whatever the first block is, a passed check gives an accepting run
    rintro ⟨y1, h1, hall⟩
    apply hA.mpr
    apply hM.mpr
    refine ⟨βq (unpairB y1).1 x (pN.eval x.length), fun t j u ht hj => ?_⟩
    have hu0 : (if u < x.length then u else 0) ≤ x.length := by split <;> omega
    generalize hu0d : (if u < x.length then u else 0) = u0 at hu0
    have hub : (un u0 ++ List.replicate (x.length - u0) false).length = x.length := by
      rw [List.length_append, un_length, List.length_replicate]; omega
    have hy2 : (t ++ (j ++ ((un u0 ++ List.replicate (x.length - u0) false) ++
        List.replicate (pS.eval x.length
          - (pW.eval x.length + (pW.eval x.length + x.length + 2) + x.length)) false))).length
        = pS.eval x.length := by
      rw [List.length_append, List.length_append, List.length_append, hub, ht, hj,
        List.length_replicate]
      omega
    have h := hall _ hy2
    have h' : chiM c pW pN pS (x, y1 ++ (t ++ (j ++ ((un u0 ++
        List.replicate (x.length - u0) false) ++ List.replicate (pS.eval x.length
          - (pW.eval x.length + (pW.eval x.length + x.length + 2) + x.length)) false)))) = true := h
    rw [chiM_blocks c pW pN pS x y1 _ h1 hy2, List.take_left' ht, List.drop_left' ht,
      List.take_left' hj, List.drop_left' hj, List.take_left' hub, hd_un_false, un_length,
      Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨⟨hi, hs⟩, hfn⟩ := h'
    have hi' := (chkInitB_iff _ _ _ _ _ _ _).mp hi
    refine ⟨?_, (chkStepB_iff _ _ _ _ _ _).mp hs, (chkFinalB_iff _ _ _ _ _).mp hfn⟩
    by_cases hu : u < x.length
    · rw [ifp _ _ hu] at hu0d
      rw [← hu0d] at hi'
      exact hi'
    · exact chkInit_mono c (xsOf x) _ _ _ _ u0 u hi' (by rw [hxl]; omega)

/-! # P4a: the checks with the top index as a field of its own -/

/-- The step check with the top indices given from outside. -/
def chkStepGB (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (ti : ℕ → ℕ) (t j : List Bool) : Bool :=
  decide (num (succW t) = 0) ||
    (decide (sv β Bc 0 (succW t) 0 [] = encPc (astep c.prog (decPc (sv β Bc 0 t 0 []))
        (sv β Bc 1 t 0 []) ti).1) &&
      decide (sv β Bc 1 (succW t) 0 [] = (astep c.prog (decPc (sv β Bc 0 t 0 []))
        (sv β Bc 1 t 0 []) ti).2.1) &&
      (List.range c.nstk).all (fun k => stackB β W2 Bc t (succW t) j
        (actKind (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 []) ti).2.2)
        (actK (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 []) ti).2.2)
        (actS (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 []) ti).2.2) k))

theorem chkStepB_eq (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool) :
    chkStepB c β W2 Bc t j = chkStepGB c β W2 Bc (tiW β W2 Bc c.nstk t) t j := rfl

/-- The top-index field (field 4) of the oracle. -/
def tauF (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Bc nstk : ℕ) (t : List Bool)
    (k : ℕ) : ℕ :=
  if k < nstk then sv β Bc 4 t k [] else 0

/-- The top-index field agrees with the stack entries, at the position word `j`. -/
def consB (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool) : Bool :=
  (List.range c.nstk).all (fun k =>
    if num (wv β W2 2 t k) = 0 then decide (sv β Bc 4 t k [] = 0)
    else decide (j = pred0 (wv β W2 2 t k) → sv β Bc 3 t k j + 1 = sv β Bc 4 t k []))

theorem cons_tau (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t : List Bool) (h : ∀ j : List Bool, j.length = W2 → consB c β W2 Bc t j = true) :
    tauF β Bc c.nstk t = tiW β W2 Bc c.nstk t := by
  funext k
  unfold tauF tiW
  by_cases hk : k < c.nstk
  · rw [ifp _ _ hk, ifp _ _ hk]
    have hj : (pred0 (wv β W2 2 t k)).length = W2 := by rw [pred0_length, wv_length]
    have := List.all_eq_true.mp (h _ hj) k (List.mem_range.mpr hk)
    by_cases hz : num (wv β W2 2 t k) = 0
    · rw [ifp _ _ hz] at this ⊢
      exact of_decide_eq_true this
    · rw [ifn _ _ hz] at this ⊢
      exact ((of_decide_eq_true this) rfl).symm
  · rw [ifn _ _ hk, ifn _ _ hk]

/-- The check with the top-index field. -/
def nchkB (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ) (t j : List Bool) (u : ℕ) : Bool :=
  chkInitB c input β Wt W2 Bc u && consB c β W2 Bc t j &&
    chkStepGB c β W2 Bc (tauF β Bc c.nstk t) t j && chkFinalB c β Wt W2 Bc

/-- If the new checks pass everywhere, so do the old ones. -/
theorem nchk_old (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ)
    (h : ∀ (t j : List Bool) (u : ℕ), t.length = Wt → j.length = W2 →
      nchkB c input β Wt W2 Bc t j u = true)
    (t j : List Bool) (u : ℕ) (ht : t.length = Wt) (hj : j.length = W2) :
    ChkInit c input β Wt W2 Bc u ∧ ChkStep c β W2 Bc t j ∧ ChkFinal c β Wt W2 Bc := by
  have hall := h t j u ht hj
  unfold nchkB at hall
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hall
  obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := hall
  have hτ : tauF β Bc c.nstk t = tiW β W2 Bc c.nstk t :=
    cons_tau c β W2 Bc t (fun j' hj' => by
      have := h t j' u ht hj'
      unfold nchkB at this
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at this
      exact this.1.1.2)
  rw [hτ, ← chkStepB_eq] at h3
  exact ⟨(chkInitB_iff _ _ _ _ _ _ _).mp h1, (chkStepB_iff _ _ _ _ _ _).mp h3,
    (chkFinalB_iff _ _ _ _ _).mp h4⟩

theorem tiW_real (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ)
    (he2 : ∀ (t' : List Bool) (k' : ℕ), t'.length = Wt → k' < c.nstk →
      wv β W2 2 t' k' = binW W2 (stk c input k' (num t')).length)
    (he3 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool), t'.length = Wt → k' < c.nstk →
      j'.length = W2 → sv β Bc 3 t' k' j' = el (stk c input k' (num t')) (num j'))
    (hh : ∀ t k, t < 2 ^ Wt → (stk c input k t).length + 1 < 2 ^ W2)
    (t : List Bool) (ht : t.length = Wt) :
    tiW β W2 Bc c.nstk t = fun k => topIndex (stk c input k (num t)) := by
  have hτlt : num t < 2 ^ Wt := by have := num_lt t; rw [ht] at this; exact this
  funext k
  unfold tiW
  by_cases hk : k < c.nstk
  · rw [ifp _ _ hk, he2 _ _ ht hk, he3 _ _ _ ht hk (by rw [pred0_length, binW_length]),
      topIndex_el]
    have hl := hh (num t) k hτlt
    rw [num_binW _ _ (by omega), pred0_binW _ _ (by omega), num_binW _ _ (by omega)]
  · rw [ifn _ _ hk, stk_out c input k _ hk]
    rfl

/-- Completeness of the new checks: an oracle that is right about the real run on the domain,
the top-index field included, passes. -/
theorem nchk_complete (c : Code) (input : List ℕ)
    (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc : ℕ)
    (he0 : ∀ t' : List Bool, t'.length = Wt →
      sv β Bc 0 t' 0 [] = encPc (R c input (num t')).pc)
    (he1 : ∀ t' : List Bool, t'.length = Wt → sv β Bc 1 t' 0 [] = (R c input (num t')).state)
    (he2 : ∀ (t' : List Bool) (k' : ℕ), t'.length = Wt → k' < c.nstk →
      wv β W2 2 t' k' = binW W2 (stk c input k' (num t')).length)
    (he3 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool), t'.length = Wt → k' < c.nstk →
      j'.length = W2 → sv β Bc 3 t' k' j' = el (stk c input k' (num t')) (num j'))
    (he4 : ∀ (t' : List Bool) (k' : ℕ), t'.length = Wt → k' < c.nstk →
      sv β Bc 4 t' k' [] = topIndex (stk c input k' (num t')))
    (hh : ∀ t k, t < 2 ^ Wt → (stk c input k t).length + 1 < 2 ^ W2)
    (hout : c.outputsWithin input (2 ^ Wt - 1) [1])
    (t j : List Bool) (u : ℕ) (ht : t.length = Wt) (hj : j.length = W2) :
    nchkB c input β Wt W2 Bc t j u = true := by
  obtain ⟨h1, h2, h3⟩ := chk_complete' c input β Wt W2 Bc he0 he1 he2 he3 hh hout t j u ht hj
  have hti := tiW_real c input β Wt W2 Bc he2 he3 hh t ht
  have hτ : tauF β Bc c.nstk t = tiW β W2 Bc c.nstk t := by
    rw [hti]
    funext k
    unfold tauF
    by_cases hk : k < c.nstk
    · rw [ifp _ _ hk, he4 _ _ ht hk]
    · rw [ifn _ _ hk, stk_out c input k _ hk]
      rfl
  have hτlt : num t < 2 ^ Wt := by have := num_lt t; rw [ht] at this; exact this
  unfold nchkB
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, hτ, ← chkStepB_eq]
  refine ⟨⟨⟨(chkInitB_iff _ _ _ _ _ _ _).mpr h1, ?_⟩, (chkStepB_iff _ _ _ _ _ _).mpr h2⟩,
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_18
    (chkFinalB_iff _ _ _ _ _).mpr h3⟩
  unfold consB
  rw [List.all_eq_true]
  intro k hk
  have hk' := List.mem_range.mp hk
  have hl := hh (num t) k hτlt
  rw [he2 _ _ ht hk', he4 _ _ ht hk', num_binW _ _ (by omega)]
  by_cases hz : (stk c input k (num t)).length = 0
  · rw [ifp _ _ hz, List.length_eq_zero_iff.mp hz]
    exact decide_eq_true rfl
  · rw [ifn _ _ hz]
    apply decide_eq_true
    intro hjp
    rw [he3 _ _ _ ht hk' hj, hjp, pred0_binW _ _ (by omega), num_binW _ _ (by omega),
      topIndex_el, ifn _ _ hz]

/-! # P4b: each check depends on a fixed list of oracle bits -/

theorem all_congr' (l : List ℕ) (f g : ℕ → Bool) (h : ∀ k ∈ l, f k = g k) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, h a List.mem_cons_self,
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]

theorem stackB_congr (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t t' j : List Bool) (kind ak as k : ℕ)
    (h1 : wv β W2 2 t' k = wv β' W2 2 t' k) (h2 : wv β W2 2 t k = wv β' W2 2 t k)
    (h3 : sv β Bc 3 t' k j = sv β' Bc 3 t' k j) (h4 : sv β Bc 3 t k j = sv β' Bc 3 t k j) :
    stackB β W2 Bc t t' j kind ak as k = stackB β' W2 Bc t t' j kind ak as k := by
  unfold stackB sameB pushB popB
  rw [h1, h2, h3, h4]

theorem chkStepGB_congr (c : Code) (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (W2 Bc : ℕ) (ti : ℕ → ℕ) (t j : List Bool)
    (a0 : sv β Bc 0 t 0 [] = sv β' Bc 0 t 0 []) (a1 : sv β Bc 1 t 0 [] = sv β' Bc 1 t 0 [])
    (b0 : sv β Bc 0 (succW t) 0 [] = sv β' Bc 0 (succW t) 0 [])
    (b1 : sv β Bc 1 (succW t) 0 [] = sv β' Bc 1 (succW t) 0 [])
    (hk : ∀ k, k < c.nstk →
      wv β W2 2 (succW t) k = wv β' W2 2 (succW t) k ∧ wv β W2 2 t k = wv β' W2 2 t k ∧
      sv β Bc 3 (succW t) k j = sv β' Bc 3 (succW t) k j ∧ sv β Bc 3 t k j = sv β' Bc 3 t k j) :
    chkStepGB c β W2 Bc ti t j = chkStepGB c β' W2 Bc ti t j := by
  unfold chkStepGB
  rw [a0, a1, b0, b1]
  congr 1
  congr 1
  apply all_congr'
  intro k hk'
  obtain ⟨h1, h2, h3, h4⟩ := hk k (List.mem_range.mp hk')
  exact stackB_congr β β' W2 Bc t (succW t) j _ _ _ k h1 h2 h3 h4

theorem consB_congr (c : Code) (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool)
    (hk : ∀ k, k < c.nstk → wv β W2 2 t k = wv β' W2 2 t k ∧
      sv β Bc 4 t k [] = sv β' Bc 4 t k [] ∧ sv β Bc 3 t k j = sv β' Bc 3 t k j) :
    consB c β W2 Bc t j = consB c β' W2 Bc t j := by
  unfold consB
  apply all_congr'
  intro k hk'
  obtain ⟨h1, h2, h3⟩ := hk k (List.mem_range.mp hk')
  rw [h1, h2, h3]

theorem tauF_congr (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Bc nstk : ℕ)
    (t : List Bool) (hk : ∀ k, k < nstk → sv β Bc 4 t k [] = sv β' Bc 4 t k []) :
    tauF β Bc nstk t = tauF β' Bc nstk t := by
  funext k
  unfold tauF
  by_cases h : k < nstk
  · rw [ifp _ _ h, ifp _ _ h, hk k h]
  · rw [ifn _ _ h, ifn _ _ h]

theorem chkInitB_congr (c : Code) (input input' : List ℕ)
    (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc u : ℕ)
    (hl : input.length = input'.length) (he : el input u = el input' u)
    (a0 : sv β Bc 0 (binW Wt 0) 0 [] = sv β' Bc 0 (binW Wt 0) 0 [])
    (a1 : sv β Bc 1 (binW Wt 0) 0 [] = sv β' Bc 1 (binW Wt 0) 0 [])
    (hk : ∀ k, k < c.nstk → wv β W2 2 (binW Wt 0) k = wv β' W2 2 (binW Wt 0) k)
    (h3 : sv β Bc 3 (binW Wt 0) c.kin (binW W2 u) = sv β' Bc 3 (binW Wt 0) c.kin (binW W2 u)) :
    chkInitB c input β Wt W2 Bc u = chkInitB c input' β' Wt W2 Bc u := by
  unfold chkInitB
  rw [a0, a1, hl, he]
  congr 1
  apply all_congr'
  intro k hk'
  rw [hk k (List.mem_range.mp hk')]
  by_cases hkk : k = c.kin
  · rw [ifp _ _ hkk, ifp _ _ hkk, hkk, h3]
  · rw [ifn _ _ hkk, ifn _ _ hkk]

theorem chkFinalB_congr (c : Code) (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ)
    (a0 : sv β Bc 0 (binW Wt (2 ^ Wt - 1)) 0 [] = sv β' Bc 0 (binW Wt (2 ^ Wt - 1)) 0 [])
    (a2 : wv β W2 2 (binW Wt (2 ^ Wt - 1)) c.kout = wv β' W2 2 (binW Wt (2 ^ Wt - 1)) c.kout)
    (a3 : sv β Bc 3 (binW Wt (2 ^ Wt - 1)) c.kout (binW W2 0)
      = sv β' Bc 3 (binW Wt (2 ^ Wt - 1)) c.kout (binW W2 0)) :
    chkFinalB c β Wt W2 Bc = chkFinalB c β' Wt W2 Bc := by
  unfold chkFinalB
  rw [a0, a2, a3]

/-- The parameters of the variable numbering. -/
structure Par where
  s0 : ℕ
  Wt : ℕ
  W2 : ℕ
  nstk : ℕ
  I : ℕ

/-- The code of a position word: 0 for the empty word, the number plus one otherwise. -/
def jc (j : List Bool) : ℕ := if j = [] then 0 else num j + 1

/-- The variable of the oracle bit `(f, t, k, j, i)`. The first `s0` variables are free for
the universal block. -/
def idx (P : Par) (f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) (i : ℕ) : ℕ :=
  P.s0 + ((((f * 2 ^ P.Wt + num t) * (P.nstk + 1) + min k P.nstk) * (2 ^ P.W2 + 1) + jc j) * P.I + i)

/-- The oracle an assignment stands for. -/
def bS (P : Par) (σ : ℕ → Bool) : ℕ → List Bool → ℕ → List Bool → ℕ → Bool :=
  fun f t k j i => σ (idx P f t k j i)

/-- The variables of `n` bits of one field. -/
def blk (P : Par) (f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) (n : ℕ) : List ℕ :=
  (List.range n).map (idx P f t k j)

theorem sv_dep (P : Par) (σ σ' : ℕ → Bool) (Bc f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool)
    (h : ∀ v ∈ blk P f t k j Bc, σ v = σ' v) :
    sv (bS P σ) Bc f t k j = sv (bS P σ') Bc f t k j :=
  sv_congr _ _ _ _ _ _ _ (fun i hi => h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem wv_dep (P : Par) (σ σ' : ℕ → Bool) (W2 f : ℕ) (t : List Bool) (k : ℕ)
    (h : ∀ v ∈ blk P f t k [] W2, σ v = σ' v) :
    wv (bS P σ) W2 f t k = wv (bS P σ') W2 f t k :=
  wv_congr _ _ _ _ _ _ (fun i hi => h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

/-- The variables one time row of one stack contributes: height, entry at `j`. -/
def rowS (P : Par) (Bc : ℕ) (t j : List Bool) (k : ℕ) : List ℕ :=
  blk P 2 t k [] P.W2 ++ blk P 3 t k j Bc

/-- The variables read by the check at `(t, j, u)`; `yv` lists the variables of the universal
block that the input symbol at `u` depends on. -/
def depS (P : Par) (c : Code) (Bc : ℕ) (yv : List ℕ) (t j : List Bool) (u : ℕ) : List ℕ :=
  yv ++
  (blk P 0 (binW P.Wt 0) 0 [] Bc ++ blk P 1 (binW P.Wt 0) 0 [] Bc ++
    (List.range c.nstk).flatMap (fun k => blk P 2 (binW P.Wt 0) k [] P.W2) ++
    blk P 3 (binW P.Wt 0) c.kin (binW P.W2 u) Bc) ++
  ((List.range c.nstk).flatMap (fun k => rowS P Bc t j k ++ blk P 4 t k [] Bc)) ++
  (blk P 0 t 0 [] Bc ++ blk P 1 t 0 [] Bc ++ blk P 0 (succW t) 0 [] Bc ++
    blk P 1 (succW t) 0 [] Bc ++ (List.range c.nstk).flatMap (fun k => rowS P Bc (succW t) j k)) ++
  (blk P 0 (binW P.Wt (2 ^ P.Wt - 1)) 0 [] Bc ++ blk P 2 (binW P.Wt (2 ^ P.Wt - 1)) c.kout [] P.W2 ++
    blk P 3 (binW P.Wt (2 ^ P.Wt - 1)) c.kout (binW P.W2 0) Bc)

/-- The check at `(t, j, u)` as a function of the assignment depends only on `depS`. -/
theorem nchk_dep (P : Par) (c : Code) (Bc : ℕ) (inp : (ℕ → Bool) → List ℕ)
    (yv : List ℕ) (t j : List Bool) (u : ℕ) (σ σ' : ℕ → Bool)
    (hl : (inp σ).length = (inp σ').length)
    (hel : (∀ v ∈ yv, σ v = σ' v) → el (inp σ) u = el (inp σ') u)
    (h : ∀ v ∈ depS P c Bc yv t j u, σ v = σ' v) :
    nchkB c (inp σ) (bS P σ) P.Wt P.W2 Bc t j u = nchkB c (inp σ') (bS P σ') P.Wt P.W2 Bc t j u := by
  have hm : ∀ {l : List ℕ}, (∀ v ∈ l, v ∈ depS P c Bc yv t j u) → ∀ v ∈ l, σ v = σ' v :=
    fun hsub v hv => h v (hsub v hv)
  have mrow : ∀ (T : List Bool) (k : ℕ), (∀ v ∈ rowS P Bc T j k, σ v = σ' v) →
      wv (bS P σ) P.W2 2 T k = wv (bS P σ') P.W2 2 T k ∧
        sv (bS P σ) Bc 3 T k j = sv (bS P σ') Bc 3 T k j := fun T k hr =>
    ⟨wv_dep P σ σ' P.W2 2 T k (fun v hv => hr v (List.mem_append_left _ hv)),
      sv_dep P σ σ' Bc 3 T k j (fun v hv => hr v (List.mem_append_right _ hv))⟩
  unfold nchkB
  -- the four parts read disjoint pieces of the list
  have e1 : chkInitB c (inp σ) (bS P σ) P.Wt P.W2 Bc u
      = chkInitB c (inp σ') (bS P σ') P.Wt P.W2 Bc u := by
    refine chkInitB_congr c _ _ _ _ _ _ _ _ hl (hel (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 0 _ 0 [] (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 1 _ 0 [] (hm (fun v hv => ?_)))
      (fun k hk => wv_dep P σ σ' P.W2 2 _ k (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 3 _ c.kin _ (hm (fun v hv => ?_)))
    all_goals unfold depS
    · simp only [List.mem_append]; tauto
    · simp only [List.mem_append]; tauto
    · simp only [List.mem_append]; tauto
    · simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨k, hk, hv⟩)))))
    · simp only [List.mem_append]; tauto
  have hrow : ∀ k, k < c.nstk → ∀ v ∈ rowS P Bc t j k ++ blk P 4 t k [] Bc,
      v ∈ depS P c Bc yv t j u := by
    intro k hk v hv
    unfold depS
    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨k, hk, List.mem_append.mp hv⟩))
  have hrow' : ∀ k, k < c.nstk → ∀ v ∈ rowS P Bc (succW t) j k, v ∈ depS P c Bc yv t j u := by
    intro k hk v hv
    unfold depS
    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inr (Or.inr ⟨k, hk, hv⟩))
  have e4 : ∀ k, k < c.nstk → sv (bS P σ) Bc 4 t k [] = sv (bS P σ') Bc 4 t k [] := fun k hk =>
    sv_dep P σ σ' Bc 4 t k [] (hm (fun v hv => hrow k hk v (List.mem_append_right _ hv)))
  have e2 : consB c (bS P σ) P.W2 Bc t j = consB c (bS P σ') P.W2 Bc t j :=
    consB_congr c _ _ _ _ _ _ (fun k hk => by
      obtain ⟨h1, h2⟩ := mrow t k (hm (fun v hv => hrow k hk v (List.mem_append_left _ hv)))
      exact ⟨h1, e4 k hk, h2⟩)
  have eτ : tauF (bS P σ) Bc c.nstk t = tauF (bS P σ') Bc c.nstk t := tauF_congr _ _ _ _ _ e4
  have e3 : chkStepGB c (bS P σ) P.W2 Bc (tauF (bS P σ) Bc c.nstk t) t j
      = chkStepGB c (bS P σ') P.W2 Bc (tauF (bS P σ') Bc c.nstk t) t j := by
    rw [eτ]
    refine chkStepGB_congr c _ _ _ _ _ _ _
      (sv_dep P σ σ' Bc 0 _ 0 [] (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 1 _ 0 [] (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 0 _ 0 [] (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 1 _ 0 [] (hm (fun v hv => ?_)))
      (fun k hk => ?_)
    · unfold depS; simp only [List.mem_append]; tauto
    · unfold depS; simp only [List.mem_append]; tauto
    · unfold depS; simp only [List.mem_append]; tauto
    · unfold depS; simp only [List.mem_append]; tauto
    · obtain ⟨h1, h3⟩ := mrow (succW t) k (hm (hrow' k hk))
      obtain ⟨h2, h4⟩ := mrow t k (hm (fun v hv => hrow k hk v (List.mem_append_left _ hv)))
      exact ⟨h1, h2, h3, h4⟩
  have e5 : chkFinalB c (bS P σ) P.Wt P.W2 Bc = chkFinalB c (bS P σ') P.Wt P.W2 Bc := by
    refine chkFinalB_congr c _ _ _ _ _
      (sv_dep P σ σ' Bc 0 _ 0 [] (hm (fun v hv => ?_)))
      (wv_dep P σ σ' P.W2 2 _ c.kout (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 3 _ c.kout _ (hm (fun v hv => ?_)))
    all_goals (unfold depS; simp only [List.mem_append]; tauto)
  rw [e1, e2, e3, e5]

/-! ## The numbering is one-to-one on the domain -/

theorem radix (a a' b b' M : ℕ) (hb : b < M) (hb' : b' < M) (h : a * M + b = a' * M + b') :
    a = a' ∧ b = b' := by
  have hM : 0 < M := by omega
  have h1 : (a * M + b) / M = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : (a' * M + b') / M = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hb', Nat.zero_add]
  have ha : a = a' := by rw [← h1, ← h2, h]
  subst ha
  exact ⟨rfl, by omega⟩

/-- The domain of the numbering. -/
def Dom (P : Par) (t : List Bool) (k : ℕ) (j : List Bool) (i : ℕ) : Prop :=
  t.length = P.Wt ∧ k ≤ P.nstk ∧ (j = [] ∨ j.length = P.W2) ∧ i < P.I

theorem jc_le (P : Par) (j : List Bool) (h : j = [] ∨ j.length = P.W2) : jc j < 2 ^ P.W2 + 1 := by
  unfold jc
  rcases h with h | h
  · rw [ifp _ _ h]; exact Nat.succ_pos _
  · have := num_lt j
    rw [h] at this
    split <;> omega

theorem jc_inj (P : Par) (j j' : List Bool) (h : j = [] ∨ j.length = P.W2)
    (h' : j' = [] ∨ j'.length = P.W2) (he : jc j = jc j') : j = j' := by
  unfold jc at he
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_19
  by_cases hj : j = []
  · by_cases hj' : j' = []
    · rw [hj, hj']
    · rw [ifp _ _ hj, ifn _ _ hj'] at he; omega
  · by_cases hj' : j' = []
    · rw [ifn _ _ hj, ifp _ _ hj'] at he; omega
    · rw [ifn _ _ hj, ifn _ _ hj'] at he
      have l1 : j.length = P.W2 := by rcases h with h | h; exact absurd h hj; exact h
      have l2 : j'.length = P.W2 := by rcases h' with h | h; exact absurd h hj'; exact h
      exact num_inj j j' (l1.trans l2.symm) (by omega)

theorem idx_inj (P : Par) (f f' : ℕ) (t t' : List Bool) (k k' : ℕ) (j j' : List Bool) (i i' : ℕ)
    (hd : Dom P t k j i) (hd' : Dom P t' k' j' i') (he : idx P f t k j i = idx P f' t' k' j' i') :
    f = f' ∧ t = t' ∧ k = k' ∧ j = j' ∧ i = i' := by
  obtain ⟨ht, hk, hj, hi⟩ := hd
  obtain ⟨ht', hk', hj', hi'⟩ := hd'
  unfold idx at he
  obtain ⟨e1, ei⟩ := radix _ _ _ _ _ hi hi' (Nat.add_left_cancel he)
  obtain ⟨e2, ej⟩ := radix _ _ _ _ _ (jc_le P j hj) (jc_le P j' hj') e1
  obtain ⟨e3, ek⟩ := radix _ _ _ _ _ (Nat.lt_succ_of_le (Nat.min_le_right k P.nstk))
    (Nat.lt_succ_of_le (Nat.min_le_right k' P.nstk)) e2
  rw [Nat.min_eq_left hk, Nat.min_eq_left hk'] at ek
  have n1 : num t < 2 ^ P.Wt := by have := num_lt t; rw [ht] at this; exact this
  have n2 : num t' < 2 ^ P.Wt := by have := num_lt t'; rw [ht'] at this; exact this
  obtain ⟨ef, et⟩ := radix _ _ _ _ _ n1 n2 e3
  exact ⟨ef, num_inj t t' (ht.trans ht'.symm) et, ek, jc_inj P j j' hj hj' ej, ei⟩

/-- The oracle of the real run with the top-index field. -/
def βx (c : Code) (input : List ℕ) (W2 : ℕ) : ℕ → List Bool → ℕ → List Bool → ℕ → Bool :=
  fun f t k j i =>
    if f = 4 then decide (i < topIndex (stk c input k (num t)))
    else βof (realC2 c input) W2 f t k j i

open Classical in
/-- The assignment of an accepting run: `σ0` on the free variables, the oracle of the run on
the numbered ones. -/
noncomputable def sigR (P : Par) (c : Code) (input : List ℕ) (σ0 : ℕ → Bool) : ℕ → Bool :=
  fun v => if v < P.s0 then σ0 v
    else decide (∃ f t k j i, Dom P t k j i ∧ idx P f t k j i = v ∧ βx c input P.W2 f t k j i = true)

theorem sigR_free (P : Par) (c : Code) (input : List ℕ) (σ0 : ℕ → Bool) (v : ℕ) (hv : v < P.s0) :
    sigR P c input σ0 v = σ0 v := by
  unfold sigR
  rw [ifp _ _ hv]

theorem sigR_dom (P : Par) (c : Code) (input : List ℕ) (σ0 : ℕ → Bool) (f : ℕ) (t : List Bool)
    (k : ℕ) (j : List Bool) (i : ℕ) (hd : Dom P t k j i) :
    bS P (sigR P c input σ0) f t k j i = βx c input P.W2 f t k j i := by
  classical
  unfold bS sigR
  rw [ifn _ _ (by unfold idx; omega)]
  cases hb : βx c input P.W2 f t k j i with
  | true => exact decide_eq_true ⟨f, t, k, j, i, hd, rfl, hb⟩
  | false =>
    apply decide_eq_false
    rintro ⟨f', t', k', j', i', hd', he, hb'⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := idx_inj P f' f t' t k' k j' j i' i hd' hd he
    rw [hb] at hb'
    exact absurd hb' (by decide)

/-! ## Assignments that pass all checks, and accepting runs -/

theorem nchkB_mono (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ) (t j : List Bool) (u0 u : ℕ)
    (h : nchkB c input β Wt W2 Bc t j u0 = true) (hu : input.length ≤ u) :
    nchkB c input β Wt W2 Bc t j u = true := by
  unfold nchkB at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨⟨(chkInitB_iff _ _ _ _ _ _ _).mpr
    (chkInit_mono c input β Wt W2 Bc u0 u ((chkInitB_iff _ _ _ _ _ _ _).mp h1) hu), h2⟩, h3⟩, h4⟩

/-- Soundness on assignments: if the checks pass at all time numbers, position numbers and
input positions, the code accepts. -/
theorem good_sound (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ) (hW2 : 1 ≤ W2) (hin : input.length < 2 ^ W2)
    (h : ∀ t, t < 2 ^ Wt → ∀ j, j < 2 ^ W2 → ∀ u, u ≤ input.length →
      nchkB c input β Wt W2 Bc (binW Wt t) (binW W2 j) u = true) :
    c.outputsWithin input (2 ^ Wt - 1) [1] := by
  have hall : ∀ (t j : List Bool) (u : ℕ), t.length = Wt → j.length = W2 →
      nchkB c input β Wt W2 Bc t j u = true := by
    intro t j u ht hj
    have et : binW Wt (num t) = t := by rw [← ht]; exact binW_num t
    have ej : binW W2 (num j) = j := by rw [← hj]; exact binW_num j
    have nt : num t < 2 ^ Wt := by have := num_lt t; rw [ht] at this; exact this
    have nj : num j < 2 ^ W2 := by have := num_lt j; rw [hj] at this; exact this
    rcases Nat.le_total u input.length with hu | hu
    · have := h (num t) nt (num j) nj u hu
      rw [et, ej] at this
      exact this
    · have := h (num t) nt (num j) nj input.length (Nat.le_refl _)
      rw [et, ej] at this
      exact nchkB_mono c input β Wt W2 Bc t j _ u this hu
  have hV := chk_sound c input β Wt W2 Bc hW2 hin (nchk_old c input β Wt W2 Bc hall)
  exact (meyer_core2 c input (2 ^ Wt - 1)).mp ⟨_, hV⟩

theorem topIndex_le (S : List ℕ) (Bd : ℕ) (h : ∀ a ∈ S, a ≤ Bd) : topIndex S ≤ Bd + 1 := by
  cases S with
  | nil => exact Nat.zero_le _
  | cons a S => exact Nat.succ_le_succ (h a List.mem_cons_self)

/-- Completeness on assignments: the assignment of an accepting run passes every check,
whatever its values on the free variables. -/
theorem good_complete (P : Par) (c : Code) (Bc : ℕ) (input : List ℕ) (σ0 : ℕ → Bool)
    (hn : P.nstk = c.nstk) (hB : bnd c + 1 ≤ Bc) (hI1 : Bc ≤ P.I) (hI2 : P.W2 ≤ P.I)
    (hin : ∀ a ∈ input, a ≤ 1)
    (hh : ∀ t k, t < 2 ^ P.Wt → (stk c input k t).length + 1 < 2 ^ P.W2)
    (hout : c.outputsWithin input (2 ^ P.Wt - 1) [1])
    (t j : List Bool) (u : ℕ) (ht : t.length = P.Wt) (hj : j.length = P.W2) :
    nchkB c input (bS P (sigR P c input σ0)) P.Wt P.W2 Bc t j u = true := by
  have hrb := run_bound c input hin
  have es : ∀ (f : ℕ) (t' : List Bool) (k' : ℕ) (j' : List Bool), t'.length = P.Wt →
      k' ≤ P.nstk → (j' = [] ∨ j'.length = P.W2) →
      sv (bS P (sigR P c input σ0)) Bc f t' k' j' = sv (βx c input P.W2) Bc f t' k' j' :=
    fun f t' k' j' h1 h2 h3 => sv_congr _ _ _ _ _ _ _
      (fun i hi => sigR_dom P c input σ0 f t' k' j' i ⟨h1, h2, h3, by omega⟩)
  have ew : ∀ (t' : List Bool) (k' : ℕ), t'.length = P.Wt → k' ≤ P.nstk →
      wv (bS P (sigR P c input σ0)) P.W2 2 t' k' = wv (βx c input P.W2) P.W2 2 t' k' :=
    fun t' k' h1 h2 => wv_congr _ _ _ _ _ _
      (fun i hi => sigR_dom P c input σ0 2 t' k' [] i ⟨h1, h2, Or.inl rfl, by omega⟩)
  refine nchk_complete c input _ P.Wt P.W2 Bc ?_ ?_ ?_ ?_ ?_ hh hout t j u ht hj
  · intro t' ht'
    rw [es 0 t' 0 [] ht' (Nat.zero_le _) (Or.inl rfl)]
    show sv (βof (realC2 c input) P.W2) Bc 0 t' 0 [] = _
    rw [sv_pc]
    refine Nat.min_eq_left (le_trans ?_ hB)
    show encPc (R c input (num t')).pc ≤ bnd c + 1
    cases hp : (R c input (num t')).pc with
    | none => exact Nat.zero_le _
    | some m => exact Nat.succ_le_succ ((hrb (num t')).1 m hp)
  · intro t' ht'
    rw [es 1 t' 0 [] ht' (Nat.zero_le _) (Or.inl rfl)]
    show sv (βof (realC2 c input) P.W2) Bc 1 t' 0 [] = _
    rw [sv_st]
    exact Nat.min_eq_left (((hrb (num t')).2.1).trans (by omega))
  · intro t' k' ht' hk'
    rw [ew t' k' ht' (by omega)]
    show wv (βof (realC2 c input) P.W2) P.W2 2 t' k' = _
    rw [wv_h]
    rfl
  · intro t' k' j' ht' hk' hj'
    rw [es 3 t' k' j' ht' (by omega) (Or.inr hj')]
    show sv (βof (realC2 c input) P.W2) Bc 3 t' k' j' = _
    rw [sv_sym]
    exact Nat.min_eq_left ((el_le _ _ _ ((hrb (num t')).2.2 k')).trans (by omega))
  · intro t' k' ht' hk'
    rw [es 4 t' k' [] ht' (by omega) (Or.inl rfl)]
    show ((List.range Bc).filter
      (fun i => decide (i < topIndex (stk c input k' (num t'))))).length = _
    rw [count_lt]
    exact Nat.min_eq_left ((topIndex_le _ _ ((hrb (num t')).2.2 k')).trans hB)

/-! # The algebra for cut 3 (from `PolyCount.lean`) -/


section sumcheck

open Polynomial

variable {F : Type} [Field F]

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
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_20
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
def ptF (l : List F) : ℕ → F := fun j => l.getD j 0

/-- The sum over `k` further Boolean coordinates. -/
def sumB : ℕ → (List F → F) → List F → F
  | 0, f, pre => f pre
  | k + 1, f, pre => sumB k f (pre ++ [0]) + sumB k f (pre ++ [1])

/-- The value of `g` at the first `m` coordinates of a list. -/
noncomputable def gval (g : MvPolynomial ℕ F) (m : ℕ) (l : List F) : F :=
  MvPolynomial.eval (ptF (l.take m)) g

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
  have h2 : (evalRingHom t) ∘ ptP (l.take m) = ptF ((l.map (eval t)).take m) := by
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
    Sg g m r = MvPolynomial.eval (ptF r) g := by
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
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_21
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

-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_22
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

/-- The assignment given by the bits of `a` on the variables of `S` (false elsewhere): a
variable is true when some position of `S` holding it has a true bit. -/
def asg (S : List ℕ) (a : ℕ) : ℕ → Bool :=
  fun v => (List.range S.length).any (fun pos => decide (S.getD pos 0 = v) && a.testBit pos)

theorem asg_codeA (S : List ℕ) (σ : ℕ → Bool) (v : ℕ) (hv : v ∈ S) :
    asg S (codeA S σ) v = σ v := by
  have h := List.idxOf_lt_length_of_mem hv
  unfold asg
  cases hσ : σ v with
  | true =>
    rw [List.any_eq_true]
    refine ⟨S.idxOf v, List.mem_range.mpr h, ?_⟩
    rw [testBit_codeA S σ _ h, List.getD_eq_getElem _ _ h, List.getElem_idxOf, hσ]
    simp
  | false =>
    rw [List.any_eq_false]
    intro pos hpos
    have hp := List.mem_range.mp hpos
    rw [testBit_codeA S σ pos hp]
    by_cases he : S.getD pos 0 = v
    · rw [he, hσ]; simp
    · rw [decide_eq_false he]; simp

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
  simp

/-- The product over a list of checks. -/
noncomputable def gprod {ι : Type} (L : List ι) (S : ι → List ℕ) (f : ι → (ℕ → Bool) → Bool) :
    MvPolynomial ℕ F :=
  (L.map (fun c => mleL (S c) (f c))).prod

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

theorem pt_bool (l : List Bool) : ptF (l.map (b2f : Bool → F)) = bpt (sigOf l) := by
  funext v
  unfold ptF bpt sigOf
  induction l generalizing v with
  | nil => simp [b2f]
  | cons a l ih =>
    cases v with
    | zero => simp
    | succ v => simpa using ih v

/-- The sum of a polynomial over the Boolean cube is the count of the points where it is 1,
when its values on the cube are 0 or 1 as `G` says. -/
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_23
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

/-! # The count of passing assignments and the universal block -/

section count

/-- The machine's input for the assignment `σ`: the pair of `x` and `y1` followed by the bits
`σ 0, …, σ (s0 - 1)`. -/
noncomputable def inpS (P : Par) (x y1 : Word) (σ : ℕ → Bool) : List ℕ :=
  xsOf (pairB x (y1 ++ (List.range P.s0).map σ))

theorem pairB_app (x a b : Word) : pairB x (a ++ b) = pairB x a ++ b := by
  simp [pairBits]

theorem inpS_split (P : Par) (x y1 : Word) (σ : ℕ → Bool) :
    inpS P x y1 σ = xsOf (pairB x y1) ++ xsOf ((List.range P.s0).map σ) := by
  unfold inpS xsOf
  rw [pairB_app, List.map_append]

theorem inpS_len (P : Par) (x y1 : Word) (σ : ℕ → Bool) :
    (inpS P x y1 σ).length = 2 * x.length + y1.length + P.s0 + 1 := by
  rw [inpS_split]
  unfold xsOf
  simp [pairB_length]
  omega

theorem el_append (A Bl : List ℕ) (u : ℕ) :
    el (A ++ Bl) u = if u < Bl.length then el Bl u else el A (u - Bl.length) := by
  unfold el
  rw [List.reverse_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD]
  by_cases h : u < Bl.length
  · rw [ifp _ _ h, List.getElem?_append_left (by rw [List.length_reverse]; exact h)]
  · rw [ifn _ _ h, List.getElem?_append_right (by rw [List.length_reverse]; omega),
      List.length_reverse]

/-- The variable of the universal block that the input symbol at `u` depends on. -/
def yv (P : Par) (u : ℕ) : List ℕ := [P.s0 - 1 - u]

theorem el_inpS (P : Par) (x y1 : Word) (σ σ' : ℕ → Bool) (u : ℕ)
    (h : ∀ v ∈ yv P u, σ v = σ' v) : el (inpS P x y1 σ) u = el (inpS P x y1 σ') u := by
  have hl : ∀ τ : ℕ → Bool, (xsOf ((List.range P.s0).map τ)).length = P.s0 := fun τ => by
    unfold xsOf; simp
  rw [inpS_split, inpS_split, el_append, el_append, hl, hl]
  by_cases hu : u < P.s0
  · rw [ifp _ _ hu, ifp _ _ hu]
    unfold xsOf
    rw [el_map, el_map]
    simp only [List.length_map, List.length_range, hu, ite_true]
    have hv : σ (P.s0 - 1 - u) = σ' (P.s0 - 1 - u) := h _ (by unfold yv; simp)
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range, hv]
  · rw [ifn _ _ hu, ifn _ _ hu]

theorem radix_lt (a b M A : ℕ) (ha : a < A) (hb : b < M) : a * M + b < A * M := by
  have : (a + 1) * M ≤ A * M := Nat.mul_le_mul_right M ha
  rw [Nat.add_mul] at this
  omega

/-- The check instance number `n`: time number, position number, input position. -/
def decI (P : Par) (len n : ℕ) : ℕ × ℕ × ℕ :=
  (n / (len + 1) / 2 ^ P.W2, n / (len + 1) % 2 ^ P.W2, n % (len + 1))

/-- The check instances. -/
def instL (P : Par) (len : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (2 ^ P.Wt * 2 ^ P.W2 * (len + 1))).map (decI P len)

theorem mem_instL (P : Par) (len t j u : ℕ) :
    (t, j, u) ∈ instL P len ↔ t < 2 ^ P.Wt ∧ j < 2 ^ P.W2 ∧ u ≤ len := by
  have h2 : 0 < 2 ^ P.W2 := Nat.pow_pos (by norm_num)
  unfold instL decI
  rw [List.mem_map]
  constructor
  · rintro ⟨n, hn, he⟩
    have hn' := List.mem_range.mp hn
    injection he with e1 e23
    injection e23 with e2 e3
    refine ⟨?_, ?_, ?_⟩
    · rw [← e1, Nat.div_lt_iff_lt_mul h2, Nat.div_lt_iff_lt_mul (Nat.succ_pos len)]
      exact hn'
    · rw [← e2]; exact Nat.mod_lt _ h2
    · rw [← e3]; exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos len))
  · rintro ⟨ht, hj, hu⟩
    refine ⟨(t * 2 ^ P.W2 + j) * (len + 1) + u, List.mem_range.mpr ?_, ?_⟩
    · have h1 : t * 2 ^ P.W2 + j < 2 ^ P.Wt * 2 ^ P.W2 := radix_lt _ _ _ _ ht hj
      exact radix_lt _ _ _ _ h1 (by omega)
    · have e1 : ((t * 2 ^ P.W2 + j) * (len + 1) + u) / (len + 1) = t * 2 ^ P.W2 + j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos len),
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have e2 : (t * 2 ^ P.W2 + j) / 2 ^ P.W2 = t := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2, Nat.div_eq_of_lt hj, Nat.zero_add]
      have e3 : (t * 2 ^ P.W2 + j) % 2 ^ P.W2 = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      have e4 : ((t * 2 ^ P.W2 + j) * (len + 1) + u) % (len + 1) = u := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [e1, e2, e3, e4]

/-- One check as a function of the assignment. -/
noncomputable def fchk (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (q : ℕ × ℕ × ℕ) (σ : ℕ → Bool) : Bool :=
  nchkB c (inpS P x y1 σ) (bS P σ) P.Wt P.W2 Bc (binW P.Wt q.1) (binW P.W2 q.2.1) q.2.2

/-- The variables of one check. -/
def Schk (P : Par) (c : Code) (Bc : ℕ) (q : ℕ × ℕ × ℕ) : List ℕ :=
  depS P c Bc (yv P q.2.2) (binW P.Wt q.1) (binW P.W2 q.2.1) q.2.2

theorem fchk_dep (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (q : ℕ × ℕ × ℕ) (σ σ' : ℕ → Bool)
    (h : ∀ v ∈ Schk P c Bc q, σ v = σ' v) : fchk P c Bc x y1 q σ = fchk P c Bc x y1 q σ' :=
  nchk_dep P c Bc (inpS P x y1) (yv P q.2.2) _ _ _ σ σ'
    (by rw [inpS_len, inpS_len]) (el_inpS P x y1 σ σ' q.2.2) h

/-- All checks pass. -/
noncomputable def Good (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (σ : ℕ → Bool) : Bool :=
  (instL P (2 * x.length + y1.length + P.s0 + 1)).all (fun q => fchk P c Bc x y1 q σ)

/-- If all checks pass, the code accepts the input of the assignment. -/
theorem Good_sound (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (σ : ℕ → Bool) (hW2 : 1 ≤ P.W2)
    (hin : 2 * x.length + y1.length + P.s0 + 1 < 2 ^ P.W2) (h : Good P c Bc x y1 σ = true) :
    c.outputsWithin (inpS P x y1 σ) (2 ^ P.Wt - 1) [1] := by
  have hl := inpS_len P x y1 σ
  refine good_sound c _ (bS P σ) P.Wt P.W2 Bc hW2 (by rw [hl]; exact hin) (fun t ht j hj u hu => ?_)
  unfold Good at h
  rw [List.all_eq_true] at h
  exact h (t, j, u) ((mem_instL P _ t j u).mpr ⟨ht, hj, by rw [hl] at hu; exact hu⟩)

/-- The assignment of an accepting run passes all checks. -/
theorem Good_complete (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (σ0 : ℕ → Bool)
    (hn : P.nstk = c.nstk) (hB : bnd c + 1 ≤ Bc) (hI1 : Bc ≤ P.I) (hI2 : P.W2 ≤ P.I)
    (hh : ∀ t k, t < 2 ^ P.Wt → (stk c (inpS P x y1 σ0) k t).length + 1 < 2 ^ P.W2)
    (hout : c.outputsWithin (inpS P x y1 σ0) (2 ^ P.Wt - 1) [1]) :
    Good P c Bc x y1 (sigR P c (inpS P x y1 σ0) σ0) = true := by
  have hinp : inpS P x y1 (sigR P c (inpS P x y1 σ0) σ0) = inpS P x y1 σ0 := by
    unfold inpS
    congr 3
    apply List.map_congr_left
    intro v hv
    exact sigR_free P c _ σ0 v (List.mem_range.mp hv)
  unfold Good
  rw [List.all_eq_true]
  rintro ⟨t, j, u⟩ _
  unfold fchk
  rw [hinp]
  exact good_complete P c Bc _ σ0 hn hB hI1 hI2 (xsOf_le _) hh hout _ _ u
    (binW_length _ _) (binW_length _ _)

/-- A bound on the variables. -/
def mTot (P : Par) : ℕ := P.s0 + 5 * 2 ^ P.Wt * (P.nstk + 1) * (2 ^ P.W2 + 1) * P.I

theorem idx_lt (P : Par) (f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) (i : ℕ) (hf : f ≤ 4)
    (ht : t.length = P.Wt) (hj : j = [] ∨ j.length = P.W2) (hi : i < P.I) :
    idx P f t k j i < mTot P := by
  have n1 : num t < 2 ^ P.Wt := by have := num_lt t; rw [ht] at this; exact this
  have h1 : f * 2 ^ P.Wt + num t < 5 * 2 ^ P.Wt := radix_lt _ _ _ _ (by omega) n1
  have h2 := radix_lt _ (min k P.nstk) (P.nstk + 1) _ h1
    (Nat.lt_succ_of_le (Nat.min_le_right k P.nstk))
  have h3 := radix_lt _ (jc j) (2 ^ P.W2 + 1) _ h2 (jc_le P j hj)
  have h4 := radix_lt _ i P.I _ h3 hi
  unfold idx mTot
  omega

theorem blk_lt (P : Par) (f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) (n : ℕ) (hf : f ≤ 4)
    (ht : t.length = P.Wt) (hj : j = [] ∨ j.length = P.W2) (hn : n ≤ P.I) :
    ∀ v ∈ blk P f t k j n, v < mTot P := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  exact idx_lt P f t k j i hf ht hj (by have := List.mem_range.mp hi; omega)

theorem fa_app {p : ℕ → Prop} {l1 l2 : List ℕ} (h1 : ∀ v ∈ l1, p v) (h2 : ∀ v ∈ l2, p v) :
    ∀ v ∈ l1 ++ l2, p v := by
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact h1 v h
  · exact h2 v h

theorem fa_flat {p : ℕ → Prop} {n : ℕ} {g : ℕ → List ℕ} (h : ∀ k, ∀ v ∈ g k, p v) :
    ∀ v ∈ (List.range n).flatMap g, p v := by
  intro v hv
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hv
  exact h k v hk

theorem Schk_lt (P : Par) (c : Code) (Bc : ℕ) (q : ℕ × ℕ × ℕ) (hI0 : 0 < P.I)
    (hI1 : Bc ≤ P.I) (hI2 : P.W2 ≤ P.I) : ∀ v ∈ Schk P c Bc q, v < mTot P := by
  have hs : P.s0 ≤ mTot P := Nat.le_add_right _ _
  have z0 := binW_length P.Wt 0
  have zt := binW_length P.Wt q.1
  have zs : (succW (binW P.Wt q.1)).length = P.Wt := by rw [succW_length, binW_length]
  have zA := binW_length P.Wt (2 ^ P.Wt - 1)
  have zj := binW_length P.W2 q.2.1
  have zu := binW_length P.W2 q.2.2
  have zz := binW_length P.W2 0
  have row : ∀ (T : List Bool), T.length = P.Wt → ∀ k, ∀ v ∈ rowS P Bc T (binW P.W2 q.2.1) k,
      v < mTot P := fun T hT k =>
    fa_app (blk_lt P 2 T k [] P.W2 (by omega) hT (Or.inl rfl) hI2)
      (blk_lt P 3 T k _ Bc (by omega) hT (Or.inr zj) hI1)
  unfold Schk depS
  refine fa_app (fa_app (fa_app (fa_app ?_ ?_) ?_) ?_) ?_
  · intro v hv
    unfold yv at hv
    have : v = P.s0 - 1 - q.2.2 := by simpa using hv
    have hm : 0 < mTot P := by
      unfold mTot
      have h1 : 0 < 5 * 2 ^ P.Wt * (P.nstk + 1) * (2 ^ P.W2 + 1) * P.I :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num)
          (Nat.pow_pos (by norm_num))) (Nat.succ_pos _)) (Nat.succ_pos _)) hI0
      omega
    omega
  · exact fa_app (fa_app (fa_app (blk_lt P 0 _ 0 [] Bc (by omega) z0 (Or.inl rfl) hI1)
      (blk_lt P 1 _ 0 [] Bc (by omega) z0 (Or.inl rfl) hI1))
      (fa_flat (fun k => blk_lt P 2 _ k [] P.W2 (by omega) z0 (Or.inl rfl) hI2)))
      (blk_lt P 3 _ c.kin _ Bc (by omega) z0 (Or.inr zu) hI1)
  · exact fa_flat (fun k => fa_app (row _ zt k)
      (blk_lt P 4 _ k [] Bc (by omega) zt (Or.inl rfl) hI1))
  · exact fa_app (fa_app (fa_app (fa_app (blk_lt P 0 _ 0 [] Bc (by omega) zt (Or.inl rfl) hI1)
      (blk_lt P 1 _ 0 [] Bc (by omega) zt (Or.inl rfl) hI1))
      (blk_lt P 0 _ 0 [] Bc (by omega) zs (Or.inl rfl) hI1))
      (blk_lt P 1 _ 0 [] Bc (by omega) zs (Or.inl rfl) hI1))
      (fa_flat (fun k => row _ zs k))
  · exact fa_app (fa_app (blk_lt P 0 _ 0 [] Bc (by omega) zA (Or.inl rfl) hI1)
      (blk_lt P 2 _ c.kout [] P.W2 (by omega) zA (Or.inl rfl) hI2))
      (blk_lt P 3 _ c.kout _ Bc (by omega) zA (Or.inr zz) hI1)

/-- Passing all checks depends only on the first `mTot` variables. -/
theorem Good_dep (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (σ σ' : ℕ → Bool)
    (hI0 : 0 < P.I) (hI1 : Bc ≤ P.I) (hI2 : P.W2 ≤ P.I) (h : ∀ v, v < mTot P → σ v = σ' v) :
    Good P c Bc x y1 σ = Good P c Bc x y1 σ' := by
  unfold Good
  congr 1
  funext q
  exact fchk_dep P c Bc x y1 q σ σ' (fun v hv => h v (Schk_lt P c Bc q hI0 hI1 hI2 v hv))

/-- The count of passing assignments is not zero exactly when some universal block makes the
code accept. -/
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_24
theorem count_iff (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word)
    (hn : P.nstk = c.nstk) (hB : bnd c + 1 ≤ Bc) (hI1 : Bc ≤ P.I) (hI2 : P.W2 ≤ P.I)
    (hW2 : 1 ≤ P.W2) (hin : 2 * x.length + y1.length + P.s0 + 1 + 2 ^ P.Wt + 1 < 2 ^ P.W2) :
    cnt (mTot P) (fun l => Good P c Bc x y1 (sigOf l)) [] ≠ 0 ↔
      ∃ y2 : Word, y2.length = P.s0 ∧
        c.outputsWithin (xsOf (pairB x (y1 ++ y2))) (2 ^ P.Wt - 1) [1] := by
  rw [cnt_pos]
  constructor
  · rintro ⟨l, _, hG⟩
    rw [List.nil_append] at hG
    refine ⟨(List.range P.s0).map (sigOf l), by simp, ?_⟩
    exact Good_sound P c Bc x y1 (sigOf l) hW2
      (lt_trans (Nat.lt_succ_of_le (Nat.le_add_right _ _)) hin) hG
  · rintro ⟨y2, hy2, hout⟩
    have hinp : inpS P x y1 (sigOf y2) = xsOf (pairB x (y1 ++ y2)) := by
      unfold inpS
      congr 3
      apply List.ext_getElem
      · simp [hy2]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        unfold sigOf
        exact List.getD_eq_getElem _ _ h2
    rw [← hinp] at hout
    have hG := Good_complete P c Bc x y1 (sigOf y2) hn hB hI1 hI2 (fun t k ht => by
      have h1 := height_bound c (inpS P x y1 (sigOf y2)) k t
      rw [inpS_len] at h1
      omega) hout
    refine ⟨(List.range (mTot P)).map (sigR P c (inpS P x y1 (sigOf y2)) (sigOf y2)),
      by simp, ?_⟩
    rw [List.nil_append, ← hG]
    apply Good_dep P c Bc x y1 _ _ (by omega) hI1 hI2
    intro v hv
    unfold sigOf
    rw [List.getD_eq_getElem _ _ (by simp; exact hv)]
    simp

/-- The polynomial of cut 3: the product over all check instances of the multilinear extension
of the check. -/
noncomputable def gPoly (F : Type) [Field F] (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) :
    MvPolynomial ℕ F :=
  gprod (instL P (2 * x.length + y1.length + P.s0 + 1)) (Schk P c Bc) (fchk P c Bc x y1)

/-- Its sum over the cube of the first `mTot` variables is the count of passing assignments. -/
theorem gPoly_sum (F : Type) [Field F] (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) :
    Sg (gPoly F P c Bc x y1) (mTot P) []
      = ((cnt (mTot P) (fun l => Good P c Bc x y1 (sigOf l)) [] : ℕ) : F) := by
  have h := sum_cnt (gPoly F P c Bc x y1) (mTot P) (fun l => Good P c Bc x y1 (sigOf l))
    (fun l _ => gprod_eval _ _ _ (fun q _ σ σ' hd => fchk_dep P c Bc x y1 q σ σ' hd) (sigOf l))
    (mTot P) [] (by simp)
  exact h

/-- Its degree in every variable is at most the total length of the variable lists. -/
theorem gPoly_deg (F : Type) [Field F] (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (v : ℕ) :
    (gPoly F P c Bc x y1).degreeOf v
      ≤ ((instL P (2 * x.length + y1.length + P.s0 + 1)).map
        (fun q => (Schk P c Bc q).length)).sum :=
  gprod_deg _ _ _ v

end count

/-! # The checks for an arbitrary oracle term -/

/-- An oracle family whose bits are polynomial-time in a context extended by one index. -/
def OrcOK (e : α → Word) (β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool) : Prop :=
  ∀ (f k : ℕ) {t j : ℕ × α → Word} {i : ℕ × α → ℕ}, W (extended e) t → W (extended e) j →
    N (extended e) i → B (extended e) (fun z => β z.2 f (t z) k (j z) (i z))

theorem nSvG {β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool} (hβ : OrcOK e β)
    (f k Bc : ℕ) {t j : α → Word} (ht : W e t) (hj : W e j) :
    N e (fun y => sv (β y) Bc f (t y) k (j y)) := by
  have hb := hβ f k (wLift ht) (wLift hj) (wIndex (e := e))
  have h := wLen (wRange (n := fun _ => Bc)
    (f := fun i y => if β y f (t y) k (j y) i = true then [true] else [])
    (nK Bc) (propIf (bTrue hb) (wK [true]) (wK [])))
  refine wEq h (fun y => ?_)
  dsimp only
  rw [filter_len]
  rfl

theorem wWvG {β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool} (hβ : OrcOK e β)
    (k : ℕ) {w2 : α → ℕ} {t : α → Word} (hW2 : N e w2) (ht : W e t) :
    W e (fun y => wv (β y) (w2 y) 2 (t y) k) :=
  bMap (n := w2) (f := fun i y => β y 2 (t y) k [] i) hW2
    (hβ 2 k (wLift ht) (wK []) (wIndex (e := e)))

/-- The step check is a polynomial-time Boolean function of its parts. -/
theorem chkStepG_B (c : Code) (Bc : ℕ) {β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool} {t j : α → Word} {w2 : α → ℕ}
    {tiK : ℕ → α → ℕ} (hβ : OrcOK e β) (hW2 : N e w2) (ht : W e t) (hj : W e j)
    (hti : ∀ k, N e (tiK k)) :
    B e (fun y => chkStepGB c (β y) (w2 y) Bc (fun k => tiK k y) (t y) (j y)) := by
  have S : ∀ (f k : ℕ) {tt jj : α → Word}, W e tt → W e jj →
      N e (fun y => sv (β y) Bc f (tt y) k (jj y)) :=
    fun f k _ _ h1 h2 => nSvG hβ f k Bc h1 h2
  have Wv : ∀ (k : ℕ) {tt : α → Word}, W e tt →
      W e (fun y => wv (β y) (w2 y) 2 (tt y) k) :=
    fun k _ h => wWvG hβ k hW2 h
  have ht' : W e (fun y => succW (t y)) := wSucc ht
  have hE := wAstep c.prog (S 0 0 ht (wK [])) (S 1 0 ht (wK [])) hti
  have hA1 : N e (fun y => encPc (astep c.prog (decPc (sv (β y) Bc 0 (t y) 0 []))
      (sv (β y) Bc 1 (t y) 0 [])
      (fun k => tiK k y)).1) :=
    wEq (wFst hE) (fun y => enc5_1 _)
  have hA2 : N e (fun y => (astep c.prog (decPc (sv (β y) Bc 0 (t y) 0 []))
      (sv (β y) Bc 1 (t y) 0 [])
      (fun k => tiK k y)).2.1) :=
    wEq (wFst (wSnd hE)) (fun y => enc5_2 _)
  have hKind : N e (fun y => actKind (astep c.prog
      (decPc (sv (β y) Bc 0 (t y) 0 []))
      (sv (β y) Bc 1 (t y) 0 [])
      (fun k => tiK k y)).2.2) :=
    wEq (wFst (wSnd (wSnd hE))) (fun y => enc5_3 _)
  have hAk : N e (fun y => actK (astep c.prog
      (decPc (sv (β y) Bc 0 (t y) 0 []))
      (sv (β y) Bc 1 (t y) 0 [])
      (fun k => tiK k y)).2.2) :=
    wEq (wFst (wSnd (wSnd (wSnd hE)))) (fun y => enc5_4 _)
  have hAs : N e (fun y => actS (astep c.prog
      (decPc (sv (β y) Bc 0 (t y) 0 []))
      (sv (β y) Bc 1 (t y) 0 [])
      (fun k => tiK k y)).2.2) :=
    wEq (wSnd (wSnd (wSnd (wSnd hE)))) (fun y => enc5_5 _)
  have bSame : ∀ k, B e (fun y => sameB (β y) (w2 y) Bc (t y) (succW (t y))
      k (j y)) :=
    fun k => bAnd (wSame (Wv k ht') (Wv k ht)) (nEq (S 3 k ht' hj) (S 3 k ht hj))
  have bPush : ∀ k, B e (fun y => pushB (β y) (w2 y) Bc (t y) (succW (t y))
      k (j y) (actS (astep c.prog (decPc (sv (β y) Bc 0 (t y) 0 []))
        (sv (β y) Bc 1 (t y) 0 [])
        (fun k => tiK k y)).2.2)) :=
    fun k => bAnd (bAnd (bAnd (wSame (Wv k ht') (wSucc (Wv k ht))) (bNot (tZero (Wv k ht'))))
      (dImp (wSame hj (Wv k ht)) (nEq (S 3 k ht' hj) hAs)))
      (dImp (tNot (wSame hj (Wv k ht))) (nEq (S 3 k ht' hj) (S 3 k ht hj)))
  have bPop : ∀ k, B e (fun y => popB (β y) (w2 y) Bc (t y) (succW (t y))
      k (j y)) :=
    fun k => bAnd (wSame (Wv k ht') (wPred0 (Wv k ht)))
      (dImp (tNot (wSame hj (wPred0 (Wv k ht)))) (nEq (S 3 k ht' hj) (S 3 k ht hj)))
  have bStack : ∀ k, B e (fun y => stackB (β y) (w2 y) Bc (t y)
      (succW (t y)) (j y)
      (actKind (astep c.prog (decPc (sv (β y) Bc 0 (t y) 0 []))
        (sv (β y) Bc 1 (t y) 0 [])
        (fun k => tiK k y)).2.2)
      (actK (astep c.prog (decPc (sv (β y) Bc 0 (t y) 0 []))
        (sv (β y) Bc 1 (t y) 0 [])
        (fun k => tiK k y)).2.2)
      (actS (astep c.prog (decPc (sv (β y) Bc 0 (t y) 0 []))
        (sv (β y) Bc 1 (t y) 0 [])
        (fun k => tiK k y)).2.2) k) :=
    fun k => bIf (nEq hKind (nK 0)) (bSame k)
      (bIf (nEq hKind (nK 1)) (bIf (nEq hAk (nK k)) (bPush k) (bSame k))
        (bIf (nEq hAk (nK k)) (bPop k) (bSame k)))
  exact bOr (tZero ht')
    (bAnd (bAnd (nEq (S 0 0 ht' (wK [])) hA1) (nEq (S 1 0 ht' (wK [])) hA2))
      (bAllFin c.nstk bStack))

/-- The final check is a polynomial-time Boolean function of its parts. -/
theorem chkFinalG_B (c : Code) (Bc : ℕ) {β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool} {wt w2 : α → ℕ}
    (hβ : OrcOK e β) (hWt : N e wt) (hW2 : N e w2) :
    B e (fun y => chkFinalB c (β y) (wt y) (w2 y) Bc) := by
  have hT : W e (fun y => binW (wt y) (2 ^ wt y - 1)) :=
    wEq (wRepeat hWt true) (fun y => (binW_ones _).symm)
  exact bAnd (bAnd (bAnd (nEq (nSvG hβ 0 0 Bc hT (wK [])) (nK 0)) (bK (decide (c.kout < c.nstk))))
    (wSame (wWvG hβ c.kout hW2 hT) (wBin hW2 (nK 1))))
    (nEq (nSvG hβ 3 c.kout Bc hT (wBin hW2 (nK 0))) (nK 1))

/-- The initial check, with the input read off the input word. -/
theorem chkInitG_B (c : Code) (Bc : ℕ) {β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool} {xi : α → Word} {wt w2 u : α → ℕ}
    (hβ : OrcOK e β) (hx : W e xi) (hWt : N e wt) (hW2 : N e w2) (hu : N e u) :
    B e (fun y => chkInitB c ((xi y).map (fun b => cond b 1 0)) (β y)
      (wt y) (w2 y) Bc (u y)) := by
  have hz : W e (fun y => binW (wt y) 0) := wBin hWt (nK 0)
  have hn : N e (fun y => (xi y).length) := wLen hx
  have hel : N e (fun y => if u y < (xi y).length then
      (if (xi y).getD ((xi y).length - 1 - u y) false = true then 1 else 0) else 0) :=
    nIf (nLt hu hn) (nIf (bTrue (bGet hx (nSub (nSub hn (nK 1)) hu))) (nK 1) (nK 0)) (nK 0)
  have hk : ∀ k, B e (fun y =>
      if k = c.kin then decide (wv (β y) (w2 y) 2 (binW (wt y) 0) k
          = binW (w2 y) (xi y).length) &&
        decide (u y < (xi y).length → sv (β y) Bc 3 (binW (wt y) 0) k
          (binW (w2 y) (u y)) = (if u y < (xi y).length then
            (if (xi y).getD ((xi y).length - 1 - u y) false = true then 1 else 0) else 0))
      else decide (wv (β y) (w2 y) 2 (binW (wt y) 0) k = binW (w2 y) 0)) := by
    intro k
    by_cases hkk : k = c.kin
    · refine wEq (bAnd (wSame (wWvG hβ k hW2 hz) (wBin hW2 hn))
        (dImp (nLt hu hn) (nEq (nSvG hβ 3 k Bc hz (wBin hW2 hu)) hel))) (fun y => ?_)
      dsimp only
      rw [ifp _ _ hkk]
    · refine wEq (wSame (wWvG hβ k hW2 hz) (wBin hW2 (nK 0))) (fun y => ?_)
      dsimp only
      rw [ifn _ _ hkk]
  refine wEq (bAnd (bAnd (nEq (nSvG hβ 0 0 Bc hz (wK [])) (nK (c.pc₀ + 1)))
    (nEq (nSvG hβ 1 0 Bc hz (wK [])) (nK c.state₀))) (bAllFin c.nstk hk)) (fun y => ?_)
  dsimp only
  unfold chkInitB
  simp only [List.length_map, el_map]

/-- The check with the top-index field is a polynomial-time Boolean function of its parts. -/
theorem nchkG_B (c : Code) (Bc : ℕ) {β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool}
    {xi t j : α → Word} {wt w2 u : α → ℕ} (hβ : OrcOK e β) (hx : W e xi) (hWt : N e wt)
    (hW2 : N e w2) (ht : W e t) (hj : W e j) (hu : N e u) :
    B e (fun y => nchkB c ((xi y).map (fun b => cond b 1 0)) (β y) (wt y) (w2 y) Bc
      (t y) (j y) (u y)) := by
  have hτ : ∀ k, N e (fun y => tauF (β y) Bc c.nstk (t y) k) := by
    intro k
    by_cases hk : k < c.nstk
    · refine wEq (nSvG hβ 4 k Bc ht (wK [])) (fun y => ?_)
      dsimp only
      unfold tauF
      rw [ifp _ _ hk]
    · refine wEq (nK 0) (fun y => ?_)
      dsimp only
      unfold tauF
      rw [ifn _ _ hk]
  have hcons : B e (fun y => consB c (β y) (w2 y) Bc (t y) (j y)) :=
    bAllFin c.nstk (fun k => bIf (tZero (wWvG hβ k hW2 ht))
      (nEq (nSvG hβ 4 k Bc ht (wK [])) (nK 0))
      (dImp (wSame hj (wPred0 (wWvG hβ k hW2 ht)))
        (nEq (nAdd (nSvG hβ 3 k Bc ht hj) (nK 1)) (nSvG hβ 4 k Bc ht (wK [])))))
  exact bAnd (bAnd (bAnd (chkInitG_B c Bc hβ hx hWt hW2 hu) hcons)
    (chkStepG_B c Bc hβ hW2 ht hj hτ)) (chkFinalG_B c Bc hβ hWt hW2)

/-! # Arithmetic modulo `p` in the calculus: products -/

/-- The product of a list modulo `p`, as the calculus computes it. -/
def prodMod (p : ℕ) (l : List ℕ) : ℕ := l.foldl (fun acc v => min (acc * v % p) p) 1

theorem prodMod_snoc (p : ℕ) (l : List ℕ) (v : ℕ) :
    prodMod p (l ++ [v]) = min (prodMod p l * v % p) p := by
  unfold prodMod
  rw [List.foldl_append]
  rfl

/-- The product modulo `p` of `f 0, …, f (n - 1)`, all computed. -/
theorem nProd {n p : α → ℕ} {f : ℕ → α → ℕ} (hn : N e n) (hp : N e p)
    (hf : N (extended e) (fun y => f y.1 y.2)) :
    N e (fun x => prodMod (p x) ((List.range (n x)).map (fun i => f i x))) := by
  obtain ⟨gf, hgf, egf⟩ := hf
  let stepP : Word → Word := fun y =>
    pairB (unpairB y).1 (pairB (unpairB (unpairB y).2).1
      (pairB ((unpairB (unpairB (unpairB y).2).2).1 ++ [true])
        (un (min (((unpairB (unpairB (unpairB y).2).2).2.length *
            (gf (pairB (unpairB (unpairB (unpairB y).2).2).1 (unpairB (unpairB y).2).1)).length)
          % (unpairB y).1.length) (unpairB y).1.length))))
  have hstep : WordTime stepP := by
    have A : W (id : Word → Word) (fun y => (unpairB y).1) := wFst wId
    have C : W (id : Word → Word) (fun y => (unpairB (unpairB y).2).1) := wFst (wSnd wId)
    have IW : W (id : Word → Word) (fun y => (unpairB (unpairB (unpairB y).2).2).1) :=
      wFst (wSnd (wSnd wId))
    have ACC : W (id : Word → Word) (fun y => (unpairB (unpairB (unpairB y).2).2).2) :=
      wSnd (wSnd (wSnd wId))
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_25
    have val := wOne (wPair IW C) hgf
    exact realize (wEq (wPair A (wPair C (wPair (wApp IW (wK [true]))
      (nMin (nMod (nMul (wLen ACC) (wLen val)) (wLen A)) (wLen A))))) (fun _ => rfl))
  have hi : WordTime (fun s => stepP^[((unpairB s).1).length] ((unpairB s).2)) := by
    refine cpt_iterMeasure hstep (fun y => (unpairB y).1.length + 5) 5 ?_ ?_ ?_
      cpt_unpairB1 cpt_unpairB2
    · intro y
      show (unpairB (stepP y)).1.length + 5 ≤ _
      show (unpairB (pairB _ _)).1.length + 5 ≤ _
      rw [unpairB_pairB]
    · intro y
      have h1 := unpairB_length y
      have h2 := unpairB_length (unpairB y).2
      have h3 := unpairB_length (unpairB (unpairB y).2).2
      show (pairB _ (pairB _ (pairB _ _))).length ≤ _
      rw [pairB_length, pairB_length, pairB_length, un_length, List.length_append,
        List.length_cons, List.length_nil]
      omega
    · intro y
      have h1 := unpairB_length y
      show (unpairB y).1.length + 5 ≤ _
      omega
  have key : ∀ (x : α) (i : ℕ),
      stepP^[i] (pairB (un (p x)) (pairB (e x) (pairB [] (un 1))))
        = pairB (un (p x)) (pairB (e x) (pairB (un i)
          (un (prodMod (p x) ((List.range i).map (fun i => f i x)))))) := by
    intro x i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      show pairB _ (pairB _ (pairB _ _)) = _
      rw [unpairB_pairB, unpairB_pairB, unpairB_pairB]
      have eg : gf (pairB (un i) (e x)) = un (f i x) := egf (i, x)
      rw [eg, un_length, un_length, un_length, List.range_succ, List.map_append, List.map_cons,
        List.map_nil, prodMod_snoc]
      have e1 : un i ++ [true] = un (i + 1) := (List.replicate_succ' ..).symm
      rw [e1]
  refine wEq (wSnd (wSnd (wSnd (wOne (wPair hn (wPair hp (wPair wId
    (wPair (wK []) (nK 1))))) hi)))) (fun x => ?_)
  show (unpairB (unpairB (unpairB (stepP^[((unpairB (pairB (un (n x))
      (pairB (un (p x)) (pairB (e x) (pairB [] (un 1)))))).1).length]
    ((unpairB (pairB (un (n x)) (pairB (un (p x)) (pairB (e x) (pairB [] (un 1)))))).2))).2).2).2
    = _
  rw [unpairB_pairB]
  simp only [un_length]
  rw [key, unpairB_pairB, unpairB_pairB, unpairB_pairB]

/-! # The polynomial evaluated in natural numbers modulo `p` -/

section natEval

open MvPolynomial

/-- One factor: the value at a variable, or one minus it, modulo `p`. -/
def facN (p : ℕ) (r : ℕ → ℕ) (S : List ℕ) (a i : ℕ) : ℕ :=
  if a.testBit i then r (S.getD i 0) else (p + 1 - r (S.getD i 0)) % p

/-- The multilinear extension at the point `r`, modulo `p`. -/
def mleN (p : ℕ) (r : ℕ → ℕ) (S : List ℕ) (f : (ℕ → Bool) → Bool) : ℕ :=
  ((List.range (2 ^ S.length)).map (fun a =>
    (if f (asg S a) then 1 else 0) * prodMod p ((List.range S.length).map (facN p r S a)))).sum % p

/-- The product over the checks at the point `r`, modulo `p`. -/
def gN {ι : Type} (p : ℕ) (r : ℕ → ℕ) (L : List ι) (S : ι → List ℕ)
    (f : ι → (ℕ → Bool) → Bool) : ℕ :=
  prodMod p (L.map (fun q => mleN p r (S q) (f q)))

theorem prodMod_cast (p : ℕ) (hp : 0 < p) (l : List ℕ) :
    ((prodMod p l : ℕ) : ZMod p) = (l.map (Nat.cast : ℕ → ZMod p)).prod := by
  induction l using List.reverseRecOn with
  | nil => simp [prodMod]
  | append_singleton l v ih =>
    rw [prodMod_snoc, Nat.min_eq_left (Nat.mod_lt _ hp).le, ZMod.natCast_mod, Nat.cast_mul, ih,
      List.map_append, List.prod_append]
    simp

theorem sum_range_list {R : Type} [AddCommMonoid R] (g : ℕ → R) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem prod_range_list {R : Type} [CommMonoid R] (g : ℕ → R) (n : ℕ) :
    ((List.range n).map g).prod = ∏ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
    simp

theorem mleL_eval_any {F : Type} [Field F] (S : List ℕ) (f : (ℕ → Bool) → Bool) (x : ℕ → F) :
    eval x (mleL S f : MvPolynomial ℕ F) = ∑ a ∈ Finset.range (2 ^ S.length),
      b2f (f (asg S a)) * ∏ i ∈ Finset.range S.length,
        (if a.testBit i then x (S.getD i 0) else 1 - x (S.getD i 0)) := by
  unfold mleL
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, eval_C, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp

theorem mleN_cast (p : ℕ) [Fact p.Prime] (r : ℕ → ℕ) (hr : ∀ v, r v ≤ p) (S : List ℕ)
    (f : (ℕ → Bool) → Bool) :
    ((mleN p r S f : ℕ) : ZMod p)
      = eval (fun v => (r v : ZMod p)) (mleL S f : MvPolynomial ℕ (ZMod p)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [mleL_eval_any]
  unfold mleN
  rw [ZMod.natCast_mod, Nat.cast_list_sum, List.map_map, sum_range_list]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Function.comp]
  rw [Nat.cast_mul, prodMod_cast p hp, List.map_map, prod_range_list]
  congr 1
  · unfold b2f
    split <;> simp
  · apply Finset.prod_congr rfl
    intro i _
    simp only [Function.comp]
    unfold facN
    split
    · rfl
    · rw [ZMod.natCast_mod, Nat.cast_sub (by have := hr (S.getD i 0); omega), Nat.cast_add,
        ZMod.natCast_self]
      simp

theorem gN_cast {ι : Type} (p : ℕ) [Fact p.Prime] (r : ℕ → ℕ) (hr : ∀ v, r v ≤ p) (L : List ι)
    (S : ι → List ℕ) (f : ι → (ℕ → Bool) → Bool) :
    ((gN p r L S f : ℕ) : ZMod p)
      = eval (fun v => (r v : ZMod p)) (gprod L S f : MvPolynomial ℕ (ZMod p)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold gN gprod
  rw [prodMod_cast p hp, List.map_map, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  exact mleN_cast p r hr (S q) (f q)

end natEval

/-! # Numbers of the words the checks use, a capped oracle, and congruence on the domain -/

theorem num_binW_mod : ∀ (Wd n : ℕ), num (binW Wd n) = n % 2 ^ Wd
  | 0, n => by simp [binW, num, Nat.mod_one]
  | Wd + 1, n => by
    rw [binW, num, num_binW_mod Wd (n / 2), pow_succ', Nat.mod_mul]
    by_cases h : n % 2 = 1
    · simp [h]
    · have : n % 2 = 0 := by omega
      simp [this]

theorem num_succ_zero : ∀ w : List Bool, num w + 1 = 2 ^ w.length → num (succW w) = 0
  | [], _ => rfl
  | false :: w, h => by
    have := num_lt w
    simp only [num, Bool.false_eq_true, ite_false, List.length_cons, pow_succ] at h
    omega
  | true :: w, h => by
    have h' : num w + 1 = 2 ^ w.length := by
      simp only [num, ite_true, List.length_cons, pow_succ] at h
      omega
    have := num_succ_zero w h'
    simp [succW, num, this]

theorem num_succW_mod (w : List Bool) : num (succW w) = (num w + 1) % 2 ^ w.length := by
  have hlt := num_lt w
  rcases Nat.lt_or_ge (num w + 1) (2 ^ w.length) with h | h
  · rw [num_succW' w h, Nat.mod_eq_of_lt h]
  · have he : num w + 1 = 2 ^ w.length := by omega
    rw [num_succ_zero w he, he, Nat.mod_self]

/-- The variable number from numbers. -/
def idxN (s0 A nstk B2 I f tn k jcode i : ℕ) : ℕ :=
  s0 + ((((f * A + tn) * (nstk + 1) + min k nstk) * B2 + jcode) * I + i)

theorem idx_eq (P : Par) (f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) (i : ℕ) :
    idx P f t k j i = idxN P.s0 (2 ^ P.Wt) P.nstk (2 ^ P.W2 + 1) P.I f (num t) k (jc j) i := rfl

/-- The oracle of an assignment, with the numbers of the words computed under a cap. -/
noncomputable def bC (s0 A nstk B2 I cap : ℕ) (σ : ℕ → Bool) :
    ℕ → List Bool → ℕ → List Bool → ℕ → Bool :=
  fun f t k j i =>
    σ (idxN s0 A nstk B2 I f (numU cap t) k (if j = [] then 0 else numU cap j + 1) i)

theorem bC_eq (P : Par) (cap : ℕ) (σ : ℕ → Bool) (f : ℕ) (t : List Bool) (k : ℕ)
    (j : List Bool) (i : ℕ) (ht : 2 ^ t.length ≤ cap) (hj : 2 ^ j.length ≤ cap) :
    bC P.s0 (2 ^ P.Wt) P.nstk (2 ^ P.W2 + 1) P.I cap σ f t k j i = bS P σ f t k j i := by
  unfold bC bS
  rw [idx_eq, numU_eq cap t ht, numU_eq cap j hj]
  rfl

/-- The check reads the oracle only at time words of length `Wt` and position words that are
empty or of length `W2`. -/
theorem nchkB_congr_dom (c : Code) (input : List ℕ)
    (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc : ℕ)
    (h : ∀ (f : ℕ) (t' : List Bool) (k : ℕ) (j' : List Bool) (i : ℕ), t'.length = Wt →
      (j' = [] ∨ j'.length = W2) → β f t' k j' i = β' f t' k j' i)
    (t j : List Bool) (u : ℕ) (ht : t.length = Wt) (hj : j.length = W2) :
    nchkB c input β Wt W2 Bc t j u = nchkB c input β' Wt W2 Bc t j u := by
  have hs : ∀ (f : ℕ) (t' : List Bool) (k : ℕ) (j' : List Bool), t'.length = Wt →
      (j' = [] ∨ j'.length = W2) → sv β Bc f t' k j' = sv β' Bc f t' k j' :=
    fun f t' k j' h1 h2 => sv_congr _ _ _ _ _ _ _ (fun i _ => h f t' k j' i h1 h2)
  have hw : ∀ (t' : List Bool) (k : ℕ), t'.length = Wt → wv β W2 2 t' k = wv β' W2 2 t' k :=
    fun t' k h1 => wv_congr _ _ _ _ _ _ (fun i _ => h 2 t' k [] i h1 (Or.inl rfl))
  have z0 := binW_length Wt 0
  have zs : (succW t).length = Wt := by rw [succW_length]; exact ht
  have zA := binW_length Wt (2 ^ Wt - 1)
  unfold nchkB
  have e1 : chkInitB c input β Wt W2 Bc u = chkInitB c input β' Wt W2 Bc u :=
    chkInitB_congr c input input β β' Wt W2 Bc u rfl rfl (hs 0 _ 0 [] z0 (Or.inl rfl))
      (hs 1 _ 0 [] z0 (Or.inl rfl)) (fun k _ => hw _ k z0)
      (hs 3 _ c.kin _ z0 (Or.inr (binW_length _ _)))
  have e4 : ∀ k, k < c.nstk → sv β Bc 4 t k [] = sv β' Bc 4 t k [] :=
    fun k _ => hs 4 t k [] ht (Or.inl rfl)
  have e2 : consB c β W2 Bc t j = consB c β' W2 Bc t j :=
    consB_congr c β β' W2 Bc t j (fun k hk => ⟨hw t k ht, e4 k hk, hs 3 t k j ht (Or.inr hj)⟩)
  have eτ : tauF β Bc c.nstk t = tauF β' Bc c.nstk t := tauF_congr _ _ _ _ _ e4
  have e3 : chkStepGB c β W2 Bc (tauF β Bc c.nstk t) t j
      = chkStepGB c β' W2 Bc (tauF β' Bc c.nstk t) t j := by
    rw [eτ]
    exact chkStepGB_congr c β β' W2 Bc _ t j (hs 0 t 0 [] ht (Or.inl rfl))
      (hs 1 t 0 [] ht (Or.inl rfl)) (hs 0 _ 0 [] zs (Or.inl rfl)) (hs 1 _ 0 [] zs (Or.inl rfl))
      (fun k _ => ⟨hw _ k zs, hw t k ht, hs 3 _ k j zs (Or.inr hj), hs 3 t k j ht (Or.inr hj)⟩)
  have e5 : chkFinalB c β Wt W2 Bc = chkFinalB c β' Wt W2 Bc :=
    chkFinalB_congr c β β' Wt W2 Bc (hs 0 _ 0 [] zA (Or.inl rfl)) (hw _ c.kout zA)
      (hs 3 _ c.kout _ zA (Or.inr (binW_length _ _)))
  rw [e1, e2, e3, e5]

theorem sum_as_len (b : ℕ → Bool) (g : ℕ → ℕ) (l : List ℕ) :
    (l.map (fun a => (if b a = true then 1 else 0) * g a)).sum
      = (l.flatMap (fun a => if b a = true then un (g a) else [])).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.length_append]
    cases b a <;> simp

/-! # The assignment oracle in the calculus -/

theorem bAsg {S : α → List ℕ} {a v : α → ℕ} (hS : L e un S) (ha : N e a) (hv : N e v) :
    B e (fun y => asg (S y) (a y) (v y)) := by
  have ha' : N (extended e) (fun z : ℕ × α => a z.2) := wLift ha
  have hv' : N (extended e) (fun z : ℕ × α => v z.2) := wLift hv
  have hS' : L (extended e) un (fun z : ℕ × α => S z.2) := wLift hS
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_26
  have htb : B (extended e) (fun z : ℕ × α => (a z.2).testBit z.1) := by
    refine wEq (nEq (nMod (nDivPow ha' (nK 2) (wIndex (e := e))) (nK 2)) (nK 1)) (fun z => ?_)
    dsimp only
    rw [Nat.testBit_eq_decide_div_mod_eq]
  have hg : N (extended e) (fun z : ℕ × α => (S z.2).getD z.1 0) :=
    lGet (v := un) hS' (wIndex (e := e)) 0
  exact wExists (n := fun y => (S y).length)
    (f := fun pos y => decide ((S y).getD pos 0 = v y) && (a y).testBit pos) (lLen hS)
    (bAnd (nEq hg hv') htb)

/-- The capped oracle of an assignment given by a list and a number is a polynomial-time
oracle family. -/
theorem bC_ok {s0 A B2 I cap a : α → ℕ} {S : α → List ℕ} (nstk : ℕ) (hs0 : N e s0) (hA : N e A)
    (hB2 : N e B2) (hI : N e I) (hcap : N e cap) (ha : N e a) (hS : L e un S) :
    OrcOK e (fun y => bC (s0 y) (A y) nstk (B2 y) (I y) (cap y) (asg (S y) (a y))) := by
  intro f k t j i ht hj hi
  have hs0' : N (extended e) (fun z : ℕ × α => s0 z.2) := wLift hs0
  have hA' : N (extended e) (fun z : ℕ × α => A z.2) := wLift hA
  have hB2' : N (extended e) (fun z : ℕ × α => B2 z.2) := wLift hB2
  have hI' : N (extended e) (fun z : ℕ × α => I z.2) := wLift hI
  have hcap' : N (extended e) (fun z : ℕ × α => cap z.2) := wLift hcap
  have ha' : N (extended e) (fun z : ℕ × α => a z.2) := wLift ha
  have hS' : L (extended e) un (fun z : ℕ × α => S z.2) := wLift hS
  have hjc : N (extended e) (fun z : ℕ × α => if j z = [] then 0 else numU (cap z.2) (j z) + 1) :=
    nIf (wSame hj (wK [])) (nK 0) (nAdd (nNumU hcap' hj) (nK 1))
  have hv : N (extended e) (fun z : ℕ × α => idxN (s0 z.2) (A z.2) nstk (B2 z.2) (I z.2) f
      (numU (cap z.2) (t z)) k (if j z = [] then 0 else numU (cap z.2) (j z) + 1) (i z)) :=
    nAdd hs0' (nAdd (nMul (nAdd (nMul (nAdd (nMul (nAdd (nMul (nK f) hA') (nNumU hcap' ht))
      (nK (nstk + 1))) (nK (min k nstk))) hB2') hjc) hI') hi)
  exact bAsg hS' ha' hv

/-! # The variable list of a check from numbers -/

/-- A block of variables from numbers. -/
def blkN (s0 A nstk B2 I f tn k jcode n : ℕ) : List ℕ :=
  (List.range n).map (idxN s0 A nstk B2 I f tn k jcode)

theorem blk_eq (P : Par) (f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) (n : ℕ) :
    blk P f t k j n = blkN P.s0 (2 ^ P.Wt) P.nstk (2 ^ P.W2 + 1) P.I f (num t) k (jc j) n := rfl

theorem jc_binW (Wd n : ℕ) (h : 1 ≤ Wd) : jc (binW Wd n) = n % 2 ^ Wd + 1 := by
  unfold jc
  have hne : binW Wd n ≠ [] := by
    intro he
    have := binW_length Wd n
    rw [he] at this
    simp at this
    omega
  rw [ifn _ _ hne, num_binW_mod]

/-- The variable list of the check `(tn, jn, u)` from numbers: `A = 2^Wt`, `E2 = 2^W2`. -/
def SchkN (c : Code) (Bc s0 A E2 I W2 nstk tn jn u : ℕ) : List ℕ :=
  [s0 - 1 - u] ++
  (blkN s0 A nstk (E2 + 1) I 0 0 0 0 Bc ++ blkN s0 A nstk (E2 + 1) I 1 0 0 0 Bc ++
    (List.range c.nstk).flatMap (fun k => blkN s0 A nstk (E2 + 1) I 2 0 k 0 W2) ++
    blkN s0 A nstk (E2 + 1) I 3 0 c.kin (u % E2 + 1) Bc) ++
  ((List.range c.nstk).flatMap (fun k =>
    (blkN s0 A nstk (E2 + 1) I 2 (tn % A) k 0 W2 ++
      blkN s0 A nstk (E2 + 1) I 3 (tn % A) k (jn % E2 + 1) Bc) ++
    blkN s0 A nstk (E2 + 1) I 4 (tn % A) k 0 Bc)) ++
  (blkN s0 A nstk (E2 + 1) I 0 (tn % A) 0 0 Bc ++ blkN s0 A nstk (E2 + 1) I 1 (tn % A) 0 0 Bc ++
    blkN s0 A nstk (E2 + 1) I 0 ((tn % A + 1) % A) 0 0 Bc ++
    blkN s0 A nstk (E2 + 1) I 1 ((tn % A + 1) % A) 0 0 Bc ++
    (List.range c.nstk).flatMap (fun k =>
      blkN s0 A nstk (E2 + 1) I 2 ((tn % A + 1) % A) k 0 W2 ++
        blkN s0 A nstk (E2 + 1) I 3 ((tn % A + 1) % A) k (jn % E2 + 1) Bc)) ++
  (blkN s0 A nstk (E2 + 1) I 0 ((A - 1) % A) 0 0 Bc ++
    blkN s0 A nstk (E2 + 1) I 2 ((A - 1) % A) c.kout 0 W2 ++
    blkN s0 A nstk (E2 + 1) I 3 ((A - 1) % A) c.kout (0 % E2 + 1) Bc)

theorem Schk_eq (P : Par) (c : Code) (Bc : ℕ) (hW2 : 1 ≤ P.W2) (tn jn u : ℕ) :
    Schk P c Bc (tn, jn, u)
      = SchkN c Bc P.s0 (2 ^ P.Wt) (2 ^ P.W2) P.I P.W2 P.nstk tn jn u := by
  have j0 : jc ([] : List Bool) = 0 := rfl
  have hs : num (succW (binW P.Wt tn)) = (tn % 2 ^ P.Wt + 1) % 2 ^ P.Wt := by
    rw [num_succW_mod, num_binW_mod, binW_length]
  unfold Schk depS SchkN rowS yv
  simp only [blk_eq, num_binW_mod, hs, jc_binW _ _ hW2, j0, Nat.zero_mod]

theorem len_flat (n c : ℕ) (g : ℕ → List ℕ) (h : ∀ k, (g k).length = c) :
    ((List.range n).flatMap g).length = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [h]
    ring

theorem blkN_len (s0 A nstk B2 I f tn k jcode n : ℕ) :
    (blkN s0 A nstk B2 I f tn k jcode n).length = n := by
  unfold blkN; simp

theorem SchkN_len (c : Code) (Bc s0 A E2 I W2 nstk tn jn u : ℕ) :
    (SchkN c Bc s0 A E2 I W2 nstk tn jn u).length
      = 1 + 9 * Bc + 3 * c.nstk * Bc + (3 * c.nstk + 1) * W2 := by
  unfold SchkN
  simp only [List.length_append, List.length_cons, List.length_nil, blkN_len]
  rw [len_flat c.nstk W2 _ (fun k => blkN_len _ _ _ _ _ _ _ _ _ _),
    len_flat c.nstk (W2 + Bc + Bc) _ (fun k => by
      simp only [List.length_append, blkN_len]),
    len_flat c.nstk (W2 + Bc) _ (fun k => by
      simp only [List.length_append, blkN_len])]
  ring

theorem lFlatK (n : ℕ) {g : ℕ → α → List ℕ} (h : ∀ k, L e un (g k)) :
    L e un (fun y => (List.range n).flatMap (fun k => g k y)) := by
  induction n with
  | zero => exact wK []
  | succ n ih =>
    refine wEq (lApp ih (h n)) (fun y => ?_)
    show encList un ((List.range n).flatMap (fun k => g k y) ++ g n y)
      = encList un ((List.range (n + 1)).flatMap (fun k => g k y))
    rw [List.range_succ, List.flatMap_append]
    simp

theorem lBlkN {s0 A B2 I tn jcd n : α → ℕ} (nstk f k : ℕ) (hs0 : N e s0) (hA : N e A)
    (hB2 : N e B2) (hI : N e I) (htn : N e tn) (hjc : N e jcd) (hn : N e n) :
    L e un (fun y => blkN (s0 y) (A y) nstk (B2 y) (I y) f (tn y) k (jcd y) (n y)) := by
  have hs0' : N (extended e) (fun z : ℕ × α => s0 z.2) := wLift hs0
  have hA' : N (extended e) (fun z : ℕ × α => A z.2) := wLift hA
  have hB2' : N (extended e) (fun z : ℕ × α => B2 z.2) := wLift hB2
  have hI' : N (extended e) (fun z : ℕ × α => I z.2) := wLift hI
  have htn' : N (extended e) (fun z : ℕ × α => tn z.2) := wLift htn
  have hjc' : N (extended e) (fun z : ℕ × α => jcd z.2) := wLift hjc
  have hv : N (extended e) (fun z : ℕ × α => idxN (s0 z.2) (A z.2) nstk (B2 z.2) (I z.2) f
      (tn z.2) k (jcd z.2) z.1) :=
    nAdd hs0' (nAdd (nMul (nAdd (nMul (nAdd (nMul (nAdd (nMul (nK f) hA') htn')
      (nK (nstk + 1))) (nK (min k nstk))) hB2') hjc') hI') (wIndex (e := e)))
  exact lRange (v := un) (n := n)
    (f := fun i y => idxN (s0 y) (A y) nstk (B2 y) (I y) f (tn y) k (jcd y) i) hn hv

/-- The variable list of a check is a list of the calculus. -/
theorem lSchkN (c : Code) (Bc nstk : ℕ) {s0 A E2 I W2 tn jn u : α → ℕ} (hs0 : N e s0)
    (hA : N e A) (hE2 : N e E2) (hI : N e I) (hW2 : N e W2) (htn : N e tn) (hjn : N e jn)
    (hu : N e u) :
    L e un (fun y => SchkN c Bc (s0 y) (A y) (E2 y) (I y) (W2 y) nstk (tn y) (jn y) (u y)) := by
  have hB2 := nAdd hE2 (nK 1)
  have bk : ∀ (f k : ℕ) {t' jc' n' : α → ℕ}, N e t' → N e jc' → N e n' →
      L e un (fun y => blkN (s0 y) (A y) nstk (E2 y + 1) (I y) f (t' y) k (jc' y) (n' y)) :=
    fun f k _ _ _ h1 h2 h3 => lBlkN nstk f k hs0 hA hB2 hI h1 h2 h3
  have z : N e (fun _ : α => 0) := nK 0
  have hBc : N e (fun _ : α => Bc) := nK Bc
  have ht := nMod htn hA
  have hsu := nMod (nAdd ht (nK 1)) hA
  have hon := nMod (nSub hA (nK 1)) hA
  have hjj := nAdd (nMod hjn hE2) (nK 1)
  have huu := nAdd (nMod hu hE2) (nK 1)
  have h00 := nAdd (nMod z hE2) (nK 1)
  exact lApp (lApp (lApp (lApp
    (lCons (v := un) (a := fun y => s0 y - 1 - u y) (l := fun _ => [])
      (nSub (nSub hs0 (nK 1)) hu) (wK []))
    (lApp (lApp (lApp (bk 0 0 z z hBc) (bk 1 0 z z hBc))
      (lFlatK c.nstk (fun k => bk 2 k z z hW2))) (bk 3 c.kin z huu hBc)))
    (lFlatK c.nstk (fun k => lApp (lApp (bk 2 k ht z hW2) (bk 3 k ht hjj hBc))
      (bk 4 k ht z hBc))))
    (lApp (lApp (lApp (lApp (bk 0 0 ht z hBc) (bk 1 0 ht z hBc)) (bk 0 0 hsu z hBc))
      (bk 1 0 hsu z hBc)) (lFlatK c.nstk (fun k => lApp (bk 2 k hsu z hW2) (bk 3 k hsu hjj hBc)))))
    (lApp (lApp (bk 0 0 hon z hBc) (bk 2 c.kout hon z hW2)) (bk 3 c.kout hon h00 hBc))

/-! # The multilinear extension of one check, modulo `p`, as a number of the calculus -/

/-- The value at a point of the multilinear extension of the check `(tn, jn, u)`, modulo `p`,
is a number of the calculus. `A` and `E2` are `2^wt` and `2^w2` as given numbers; `cap` is a
number above both. -/
theorem nMleN (c : Code) (Bc : ℕ) {x y1 : α → Word} {r : α → List ℕ}
    {p s0 wt A w2 E2 I cap tn jn u : α → ℕ}
    (hx : W e x) (hy1 : W e y1) (hr : L e un r) (hp : N e p) (hs0 : N e s0) (hWt : N e wt)
    (hA : N e A) (hW2 : N e w2) (hE2 : N e E2) (hI : N e I) (hcap : N e cap) (htn : N e tn)
    (hjn : N e jn) (hu : N e u)
    (hAe : ∀ y, A y = 2 ^ wt y) (hE2e : ∀ y, E2 y = 2 ^ w2 y) (hw2 : ∀ y, 1 ≤ w2 y)
    (hc1 : ∀ y, 2 ^ wt y ≤ cap y) (hc2 : ∀ y, 2 ^ w2 y ≤ cap y) :
    N e (fun y => mleN (p y) (fun v => (r y).getD v 0)
      (Schk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc (tn y, jn y, u y))
      (fchk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc (x y) (y1 y) (tn y, jn y, u y))) := by
  have key : ∀ y, Schk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc (tn y, jn y, u y)
      = SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y) c.nstk (tn y) (jn y) (u y) := by
    intro y
    rw [Schk_eq _ c Bc (hw2 y), hAe, hE2e]
  have hS : L e un (fun y => SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y) c.nstk (tn y) (jn y)
      (u y)) := lSchkN c Bc c.nstk hs0 hA hE2 hI hW2 htn hjn hu
  have hpow : N e (fun y => 2 ^ (SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y) c.nstk (tn y)
      (jn y) (u y)).length) := by
    refine wEq (nMul (nK (2 ^ (1 + 9 * Bc + 3 * c.nstk * Bc))) (nPow hE2 (3 * c.nstk + 1)))
      (fun y => congrArg un ?_)
    dsimp only
    rw [SchkN_len, hE2e, ← pow_mul, ← pow_add]
    congr 1
    ring
  -- one more index: the assignment number
  have hS1 : L (extended e) un (fun z : ℕ × α => SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2)
      (w2 z.2) c.nstk (tn z.2) (jn z.2) (u z.2)) := wLift hS
  have hp1 : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have hs01 : N (extended e) (fun z : ℕ × α => s0 z.2) := wLift hs0
  have hA1 : N (extended e) (fun z : ℕ × α => A z.2) := wLift hA
  have hE21 : N (extended e) (fun z : ℕ × α => E2 z.2) := wLift hE2
  have hI1 : N (extended e) (fun z : ℕ × α => I z.2) := wLift hI
  have hcap1 : N (extended e) (fun z : ℕ × α => cap z.2) := wLift hcap
  have hWt1 : N (extended e) (fun z : ℕ × α => wt z.2) := wLift hWt
  have hW21 : N (extended e) (fun z : ℕ × α => w2 z.2) := wLift hW2
  have htn1 : N (extended e) (fun z : ℕ × α => tn z.2) := wLift htn
  have hjn1 : N (extended e) (fun z : ℕ × α => jn z.2) := wLift hjn
  have hu1 : N (extended e) (fun z : ℕ × α => u z.2) := wLift hu
  have hx1 : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hy11 : W (extended e) (fun z : ℕ × α => y1 z.2) := wLift hy1
  have a1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  -- two more indices: the position in the variable list
  have hS2 : L (extended (extended e)) un (fun w : ℕ × ℕ × α => SchkN c Bc (s0 w.2.2) (A w.2.2)
      (E2 w.2.2) (I w.2.2) (w2 w.2.2) c.nstk (tn w.2.2) (jn w.2.2) (u w.2.2)) := wLift hS1
  have hr2 : L (extended (extended e)) un (fun w : ℕ × ℕ × α => r w.2.2) := wLift (wLift hr)
  have hp2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => p w.2.2) := wLift hp1
  have a2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.2.1) := wLift a1
  have i2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.1) := wIndex
  have tb : B (extended (extended e)) (fun w : ℕ × ℕ × α => (w.2.1).testBit w.1) := by
    refine wEq (nEq (nMod (nDivPow a2 (nK 2) i2) (nK 2)) (nK 1)) (fun w => ?_)
    dsimp only
    rw [Nat.testBit_eq_decide_div_mod_eq]
  have val : N (extended (extended e)) (fun w : ℕ × ℕ × α =>
      (r w.2.2).getD ((SchkN c Bc (s0 w.2.2) (A w.2.2) (E2 w.2.2) (I w.2.2) (w2 w.2.2) c.nstk
        (tn w.2.2) (jn w.2.2) (u w.2.2)).getD w.1 0) 0) :=
    lGet (v := un) hr2 (lGet (v := un) hS2 i2 0) 0
  have hfac : N (extended (extended e)) (fun w : ℕ × ℕ × α => facN (p w.2.2)
      (fun v => (r w.2.2).getD v 0) (SchkN c Bc (s0 w.2.2) (A w.2.2) (E2 w.2.2) (I w.2.2)
        (w2 w.2.2) c.nstk (tn w.2.2) (jn w.2.2) (u w.2.2)) w.2.1 w.1) :=
    wEq (nIf (bTrue tb) val (nMod (nSub (nAdd hp2 (nK 1)) val) hp2)) (fun _ => rfl)
  have hprod : N (extended e) (fun z : ℕ × α => prodMod (p z.2)
      ((List.range (SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2) (w2 z.2) c.nstk (tn z.2)
        (jn z.2) (u z.2)).length).map
        (facN (p z.2) (fun v => (r z.2).getD v 0) (SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2)
          (w2 z.2) c.nstk (tn z.2) (jn z.2) (u z.2)) z.1))) :=
    nProd (lLen hS1) hp1 hfac
  -- the check at the assignment
  have hβ := bC_ok (e := extended e) c.nstk hs01 hA1 (nAdd hE21 (nK 1)) hI1 hcap1 a1 hS1
  have hsig : W (extended e) (fun z : ℕ × α => (List.range (s0 z.2)).map
      (asg (SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2) (w2 z.2) c.nstk (tn z.2) (jn z.2)
        (u z.2)) z.1)) :=
    bMap (n := fun z : ℕ × α => s0 z.2)
      (f := fun v z => asg (SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2) (w2 z.2) c.nstk
        (tn z.2) (jn z.2) (u z.2)) z.1 v) hs01 (bAsg hS2 a2 i2)
  have hG := nchkG_B c Bc hβ (wPair hx1 (wApp hy11 hsig)) hWt1 hW21 (wBin hWt1 htn1)
    (wBin hW21 hjn1) hu1
  have hchk : B (extended e) (fun z : ℕ × α =>
      fchk ⟨s0 z.2, wt z.2, w2 z.2, c.nstk, I z.2⟩ c Bc (x z.2) (y1 z.2) (tn z.2, jn z.2, u z.2)
        (asg (SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2) (w2 z.2) c.nstk (tn z.2) (jn z.2)
          (u z.2)) z.1)) := by
    refine wEq hG (fun z => congrArg (fun b => [b]) ?_)
    unfold fchk
    have hone : 1 ≤ cap z.2 := (Nat.one_le_two_pow).trans (hc1 z.2)
    refine nchkB_congr_dom c _ _ _ _ _ _ (fun f t' k j' i ht' hj' => ?_) _ _ _
      (binW_length _ _) (binW_length _ _)
    have hb := bC_eq ⟨s0 z.2, wt z.2, w2 z.2, c.nstk, I z.2⟩ (cap z.2)
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_27
      (asg (SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2) (w2 z.2) c.nstk (tn z.2) (jn z.2)
        (u z.2)) z.1) f t' k j' i
      (by rw [ht']; exact hc1 z.2)
      (by
        rcases hj' with h | h
        · rw [h]; exact hone
        · rw [h]; exact hc2 z.2)
    rw [← hb]
    show bC (s0 z.2) (A z.2) c.nstk (E2 z.2 + 1) (I z.2) (cap z.2) _ f t' k j' i = _
    rw [hAe, hE2e]
  have hsum := nMod (wLen (wRange (n := fun y => 2 ^ (SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y)
      c.nstk (tn y) (jn y) (u y)).length)
    (f := fun a y => if fchk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc (x y) (y1 y)
        (tn y, jn y, u y) (asg (SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y) c.nstk (tn y) (jn y)
          (u y)) a) = true
      then un (prodMod (p y) ((List.range (SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y) c.nstk
        (tn y) (jn y) (u y)).length).map
        (facN (p y) (fun v => (r y).getD v 0) (SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y)
          c.nstk (tn y) (jn y) (u y)) a))) else [])
    hpow (propIf (bTrue hchk) hprod (wK [])))) hp
  refine wEq hsum (fun y => congrArg un ?_)
  dsimp only
  rw [key y]
  unfold mleN
  rw [sum_as_len]

theorem gN_range (p : ℕ) (r : ℕ → ℕ) (P : Par) (len : ℕ) (S : ℕ × ℕ × ℕ → List ℕ)
    (f : ℕ × ℕ × ℕ → (ℕ → Bool) → Bool) :
    gN p r (instL P len) S f = prodMod p ((List.range (2 ^ P.Wt * 2 ^ P.W2 * (len + 1))).map
      (fun n => mleN p r (S (decI P len n)) (f (decI P len n)))) := by
  unfold gN instL
  rw [List.map_map]
  rfl

/-- The value of the product polynomial at a point, modulo `p`, is a number of the calculus. -/
theorem nGN (c : Code) (Bc : ℕ) {x y1 : α → Word} {r : α → List ℕ}
    {p s0 wt A w2 E2 I cap : α → ℕ}
    (hx : W e x) (hy1 : W e y1) (hr : L e un r) (hp : N e p) (hs0 : N e s0) (hWt : N e wt)
    (hA : N e A) (hW2 : N e w2) (hE2 : N e E2) (hI : N e I) (hcap : N e cap)
    (hAe : ∀ y, A y = 2 ^ wt y) (hE2e : ∀ y, E2 y = 2 ^ w2 y) (hw2 : ∀ y, 1 ≤ w2 y)
    (hc1 : ∀ y, 2 ^ wt y ≤ cap y) (hc2 : ∀ y, 2 ^ w2 y ≤ cap y) :
    N e (fun y => gN (p y) (fun v => (r y).getD v 0)
      (instL ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ (2 * (x y).length + (y1 y).length + s0 y + 1))
      (Schk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc)
      (fchk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc (x y) (y1 y))) := by
  have hlen : N e (fun y => 2 * (x y).length + (y1 y).length + s0 y + 1) :=
    nAdd (nAdd (nAdd (nMul (nK 2) (wLen hx)) (wLen hy1)) hs0) (nK 1)
  have hl1 : N (extended e) (fun z : ℕ × α =>
      2 * (x z.2).length + (y1 z.2).length + s0 z.2 + 1 + 1) := nAdd (wLift hlen) (nK 1)
  have hE21 : N (extended e) (fun z : ℕ × α => E2 z.2) := wLift hE2
  have n1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  have hq := nDiv n1 hl1
  have hf := nMleN (e := extended e) c Bc (x := fun z : ℕ × α => x z.2) (y1 := fun z => y1 z.2)
    (r := fun z => r z.2) (p := fun z => p z.2) (s0 := fun z => s0 z.2) (wt := fun z => wt z.2)
    (A := fun z => A z.2) (w2 := fun z => w2 z.2) (E2 := fun z => E2 z.2) (I := fun z => I z.2)
    (cap := fun z => cap z.2) (wLift hx) (wLift hy1) (wLift hr) (wLift hp) (wLift hs0)
    (wLift hWt) (wLift hA) (wLift hW2) hE21 (wLift hI) (wLift hcap)
    (nDiv hq hE21) (nMod hq hE21) (nMod n1 hl1)
    (fun z => hAe z.2) (fun z => hE2e z.2) (fun z => hw2 z.2) (fun z => hc1 z.2)
    (fun z => hc2 z.2)
  have hprod := nProd (n := fun y => A y * E2 y * (2 * (x y).length + (y1 y).length + s0 y + 1 + 1))
    (f := fun n y => mleN (p y) (fun v => (r y).getD v 0)
      (Schk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc
        (n / (2 * (x y).length + (y1 y).length + s0 y + 1 + 1) / E2 y,
          n / (2 * (x y).length + (y1 y).length + s0 y + 1 + 1) % E2 y,
          n % (2 * (x y).length + (y1 y).length + s0 y + 1 + 1)))
      (fchk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc (x y) (y1 y)
        (n / (2 * (x y).length + (y1 y).length + s0 y + 1 + 1) / E2 y,
          n / (2 * (x y).length + (y1 y).length + s0 y + 1 + 1) % E2 y,
          n % (2 * (x y).length + (y1 y).length + s0 y + 1 + 1))))
    (nMul (nMul hA hE2) (nAdd hlen (nK 1))) hp hf
  refine wEq hprod (fun y => congrArg un ?_)
  dsimp only
  rw [gN_range, hAe, hE2e]
  rfl

/-! # Interpolation modulo `p` in natural numbers -/

section interp

open Polynomial

/-- The inverse of `a` modulo `p`, found by search. -/
def invN (p a : ℕ) : ℕ :=
  ((List.range p).map (fun b => if a * b % p = 1 then b else 0)).sum % p

/-- The value at `t` of the polynomial of degree at most `d` with the values `vals j` at
`j = 0, …, d`, modulo `p`. -/
def lagN (p d : ℕ) (vals : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((List.range (d + 1)).map (fun j => vals j *
    (prodMod p ((List.range (d + 1)).map (fun l => if l = j then 1 else (t + p - l % p) % p)) *
      invN p (prodMod p ((List.range (d + 1)).map
        (fun l => if l = j then 1 else (j + p - l % p) % p)))))).sum % p

theorem invN_cast (p : ℕ) [Fact p.Prime] (a : ℕ) (ha : (a : ZMod p) ≠ 0) :
    ((invN p a : ℕ) : ZMod p) = (a : ZMod p)⁻¹ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold invN
  rw [ZMod.natCast_mod, sum_range_list,
    Finset.sum_eq_single ((a : ZMod p)⁻¹).val]
  · have h1 : a * ((a : ZMod p)⁻¹).val % p = 1 := by
      have : ((a * ((a : ZMod p)⁻¹).val : ℕ) : ZMod p) = 1 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ ha]
      have h2 := congrArg ZMod.val this
      rw [ZMod.val_natCast, ZMod.val_one] at h2
      exact h2
    rw [ifp _ _ h1, ZMod.natCast_zmod_val]
  · intro b hb hne
    by_cases hc : a * b % p = 1
    · exfalso
      apply hne
      have hbl : b < p := Finset.mem_range.mp hb
      have : ((a * b : ℕ) : ZMod p) = 1 := by
        rw [← ZMod.natCast_mod, hc, Nat.cast_one]
      rw [Nat.cast_mul] at this
      have hb' : (b : ZMod p) = (a : ZMod p)⁻¹ := by
        rw [← mul_one (a : ZMod p)⁻¹, ← this, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      rw [← hb', ZMod.val_natCast, Nat.mod_eq_of_lt hbl]
    · rw [ifn _ _ hc]
  · intro h
    exact absurd (Finset.mem_range.mpr (ZMod.val_lt _)) h

theorem sub_cast (p : ℕ) [Fact p.Prime] (t l : ℕ) :
    (((t + p - l % p) % p : ℕ) : ZMod p) = (t : ZMod p) - (l : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hl : l % p ≤ t + p := (Nat.mod_lt l hp).le.trans (Nat.le_add_left _ _)
  rw [ZMod.natCast_mod, Nat.cast_sub hl, Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_mod]

theorem prod_skip {R : Type} [CommMonoid R] (n j : ℕ) (g : ℕ → R) :
    ∏ l ∈ Finset.range n, (if l = j then 1 else g l) = ∏ l ∈ (Finset.range n).erase j, g l := by
  rw [← Finset.prod_erase (Finset.range n) (a := j) (by simp)]
  apply Finset.prod_congr rfl
  intro l hl
  rw [ifn _ _ (Finset.ne_of_mem_erase hl)]

/-- The natural-number interpolation computes the value of Mathlib's interpolation polynomial
over `ZMod p`. -/
theorem lagN_cast (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d < p) (vals : ℕ → ℕ) (t : ℕ) :
    ((lagN p d vals t : ℕ) : ZMod p) =
      (Lagrange.interpolate (Finset.range (d + 1)) (fun l : ℕ => (l : ZMod p))
        (fun j => (vals j : ZMod p))).eval (t : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hne : ∀ j l : ℕ, j ∈ Finset.range (d + 1) → l ∈ (Finset.range (d + 1)).erase j →
      (j : ZMod p) - (l : ZMod p) ≠ 0 := by
    intro j l hj hl
    have h1 := Finset.mem_range.mp hj
    have h2 := Finset.mem_range.mp (Finset.mem_of_mem_erase hl)
    have h3 := Finset.ne_of_mem_erase hl
    intro h0
    have := sub_eq_zero.mp h0
    have hv := congrArg ZMod.val this
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    exact h3 hv.symm
  unfold lagN
  rw [ZMod.natCast_mod, Nat.cast_list_sum, List.map_map, sum_range_list,
    Lagrange.interpolate_apply, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Function.comp]
  rw [Nat.cast_mul, Nat.cast_mul, prodMod_cast p hp, List.map_map, prod_range_list, eval_mul,
    eval_C, Lagrange.basis, eval_prod]
  congr 1
  have hD : ((prodMod p ((List.range (d + 1)).map
      (fun l => if l = j then 1 else (j + p - l % p) % p)) : ℕ) : ZMod p)
      = ∏ l ∈ (Finset.range (d + 1)).erase j, ((j : ZMod p) - (l : ZMod p)) := by
    rw [prodMod_cast p hp, List.map_map, prod_range_list, ← prod_skip]
    apply Finset.prod_congr rfl
    intro l _
    simp only [Function.comp]
    split
    · simp
    · exact sub_cast p j l
  have hD0 : ((prodMod p ((List.range (d + 1)).map
      (fun l => if l = j then 1 else (j + p - l % p) % p)) : ℕ) : ZMod p) ≠ 0 := by
    rw [hD]
    exact Finset.prod_ne_zero_iff.mpr (fun l hl => hne j l hj hl)
  rw [invN_cast p _ hD0, hD]
  have hT : ∏ l ∈ Finset.range (d + 1),
      ((Nat.cast ∘ fun l => if l = j then 1 else (t + p - l % p) % p) l : ZMod p)
      = ∏ l ∈ (Finset.range (d + 1)).erase j, ((t : ZMod p) - (l : ZMod p)) := by
    rw [← prod_skip]
    apply Finset.prod_congr rfl
    intro l _
    simp only [Function.comp]
    split
    · simp
    · exact sub_cast p t l
  rw [hT, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  unfold Lagrange.basisDivisor
  rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, mul_comm]

end interp

/-! # Sums, inverses, interpolation and primality in the calculus -/

theorem flat_un_len (g : ℕ → ℕ) (l : List ℕ) :
    (l.flatMap (fun i => un (g i))).length = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, un_length]; rfl

theorem nSum {n : α → ℕ} {f : ℕ → α → ℕ} (hn : N e n)
    (hf : N (extended e) (fun y => f y.1 y.2)) :
    N e (fun x => ((List.range (n x)).map (fun i => f i x)).sum) := by
  refine wEq (wLen (wRange (f := fun i x => un (f i x)) hn hf)) (fun x => congrArg un ?_)
  exact flat_un_len _ _

theorem nInvN {p a : α → ℕ} (hp : N e p) (ha : N e a) : N e (fun y => invN (p y) (a y)) := by
  have hp' : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have ha' : N (extended e) (fun z : ℕ × α => a z.2) := wLift ha
  have i1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact nMod (nSum (f := fun b y => if a y * b % p y = 1 then b else 0) hp
    (nIf (nEq (nMod (nMul ha' i1) hp') (nK 1)) i1 (nK 0))) hp

/-- The interpolated value, with the values read from a list. -/
theorem nLagN {p d t : α → ℕ} {vals : α → List ℕ} (hp : N e p) (hd : N e d) (hvals : L e un vals)
    (ht : N e t) : N e (fun y => lagN (p y) (d y) (fun j => (vals y).getD j 0) (t y)) := by
  have hd1 := nAdd hd (nK 1)
  have hp1 : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have hd11 : N (extended e) (fun z : ℕ × α => d z.2 + 1) := wLift hd1
  have ht1 : N (extended e) (fun z : ℕ × α => t z.2) := wLift ht
  have hv1 : L (extended e) un (fun z : ℕ × α => vals z.2) := wLift hvals
  have j1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  have hp2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => p w.2.2) := wLift hp1
  have ht2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => t w.2.2) := wLift ht1
  have j2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.2.1) := wLift j1
  have l2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.1) := wIndex
  have fac : ∀ {b : ℕ × ℕ × α → ℕ}, N (extended (extended e)) b →
      N (extended (extended e)) (fun w : ℕ × ℕ × α =>
        if w.1 = w.2.1 then 1 else (b w + p w.2.2 - w.1 % p w.2.2) % p w.2.2) :=
    fun hb => nIf (nEq l2 j2) (nK 1) (nMod (nSub (nAdd hb hp2) (nMod l2 hp2)) hp2)
  have num1 := nProd (e := extended e) (n := fun z => d z.2 + 1) (p := fun z => p z.2)
    (f := fun l z => if l = z.1 then 1 else (t z.2 + p z.2 - l % p z.2) % p z.2) hd11 hp1
    (fac ht2)
  have den1 := nProd (e := extended e) (n := fun z => d z.2 + 1) (p := fun z => p z.2)
    (f := fun l z => if l = z.1 then 1 else (z.1 + p z.2 - l % p z.2) % p z.2) hd11 hp1
    (fac j2)
  have term := nMul (lGet (v := un) hv1 j1 0) (nMul num1 (nInvN hp1 den1))
  exact nMod (nSum (n := fun y => d y + 1)
    (f := fun j y => (vals y).getD j 0 *
      (prodMod (p y) ((List.range (d y + 1)).map
        (fun l => if l = j then 1 else (t y + p y - l % p y) % p y)) *
        invN (p y) (prodMod (p y) ((List.range (d y + 1)).map
          (fun l => if l = j then 1 else (j + p y - l % p y) % p y))))) hd1 term) hp

/-- Primality by trial division. -/
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_28
def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun m => !decide (p % m = 0) || decide (m = 1))

theorem primeB_iff (p : ℕ) : primeB p = true ↔ p.Prime := by
  unfold primeB
  rw [Nat.prime_def_lt, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  refine and_congr Iff.rfl ⟨fun h m hm hd => ?_, fun h m hm => ?_⟩
  · have := h m (List.mem_range.mpr hm)
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff] at this
    rcases this with h1 | h1
    · exact absurd (Nat.mod_eq_zero_of_dvd hd) h1
    · exact h1
  · rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff]
    by_cases hd : p % m = 0
    · exact Or.inr (h m (List.mem_range.mp hm) (Nat.dvd_of_mod_eq_zero hd))
    · exact Or.inl hd

theorem bPrime {p : α → ℕ} (hp : N e p) : B e (fun y => primeB (p y)) := by
  have hp' : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have i1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact bAnd (nLe (nK 2) hp) (wForall (f := fun m y => !decide (p y % m = 0) || decide (m = 1)) hp
    (bOr (bNot (nEq (nMod hp' i1) (nK 0))) (nEq i1 (nK 1))))

/-! # Primes missing a nonzero count; sampling counts -/

theorem prime_misses (n m : ℕ) (hn : n ≠ 0) (hle : n ≤ 2 ^ m) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hcard : m < P.card) : ∃ p ∈ P, ¬ p ∣ n := by
  by_contra hno
  have hall : ∀ p ∈ P, p ∣ n := fun p hp => by
    by_contra h
    exact hno ⟨p, hp, h⟩
  have hdvd : ∏ p ∈ P, p ∣ n :=
    Finset.prod_primes_dvd n (fun p hp => (hP p hp).prime) hall
  have hprod : 2 ^ P.card ≤ ∏ p ∈ P, p := by
    have := Finset.prod_le_prod (s := P) (f := fun _ => 2) (g := fun p => p)
      (fun p hp => (hP p hp).two_le)
    rw [Finset.prod_const] at this
    exact this
  have h1 : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have h2 : 2 ^ (m + 1) ≤ 2 ^ P.card := Nat.pow_le_pow_right (by norm_num) hcard
  have h3 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have h4 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-! ## Enough primes below a polynomial bound -/

theorem sq_le_two_pow (s : ℕ) (hs : 4 ≤ s) : s ^ 2 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    rw [pow_succ 2 s]
    nlinarith

/-- The central binomial coefficient is at most `(2n)` to the number of primes up to `2n`. -/
theorem centralBinom_le (n : ℕ) (hn : 0 < n) :
    (2 * n).choose n ≤ (2 * n) ^ ((Finset.range (2 * n + 1)).filter Nat.Prime).card := by
  have h := Nat.prod_pow_factorization_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  rw [← h, ← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_le_prod
  intro p _
  by_cases hp : p.Prime
  · simp only [hp, ite_true]
    exact Nat.pow_factorization_choose_le (by omega)
  · simp only [hp, ite_false, Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
    exact Nat.le_refl _

/-- There are more than `M` primes up to `2 (M + 2)^2`. -/
theorem many_primes (M : ℕ) :
    M < ((Finset.range (2 * (M + 2) ^ 2 + 1)).filter Nat.Prime).card := by
  by_contra hno
  have hπ : ((Finset.range (2 * (M + 2) ^ 2 + 1)).filter Nat.Prime).card ≤ M := by omega
  have hn : 0 < (M + 2) ^ 2 := by positivity
  have h1 : 4 ^ ((M + 2) ^ 2) ≤ (2 * (M + 2) ^ 2 + 1) * (2 * (M + 2) ^ 2).choose ((M + 2) ^ 2) :=
    Nat.four_pow_le_two_mul_add_one_mul_centralBinom ((M + 2) ^ 2)
  have h2 := centralBinom_le ((M + 2) ^ 2) hn
  have h3 : (2 * (M + 2) ^ 2) ^ ((Finset.range (2 * (M + 2) ^ 2 + 1)).filter Nat.Prime).card
      ≤ (2 * (M + 2) ^ 2) ^ M := Nat.pow_le_pow_right (by omega) hπ
  -- with s = 2M + 4: 4n = s^2 ≤ 2^s
  have hs : (2 * M + 4) ^ 2 ≤ 2 ^ (2 * M + 4) := sq_le_two_pow _ (by omega)
  have e4n : 4 * (M + 2) ^ 2 = (2 * M + 4) ^ 2 := by ring
  have hA : (2 * (M + 2) ^ 2 + 1) * (2 * (M + 2) ^ 2) ^ M ≤ (4 * (M + 2) ^ 2) ^ (M + 1) := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) M) (by nlinarith [hn])
  have hB : (4 * (M + 2) ^ 2) ^ (M + 1) ≤ 2 ^ ((2 * M + 4) * (M + 1)) := by
    rw [e4n, pow_mul]
    exact Nat.pow_le_pow_left hs (M + 1)
  have hC : 4 ^ ((M + 2) ^ 2) = 2 ^ ((2 * M + 4) * (M + 2)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  have hD : 2 ^ ((2 * M + 4) * (M + 1)) < 2 ^ ((2 * M + 4) * (M + 2)) :=
    Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  have hE : 4 ^ ((M + 2) ^ 2) ≤ (2 * (M + 2) ^ 2 + 1) * (2 * (M + 2) ^ 2) ^ M :=
    h1.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  have := hE.trans (hA.trans hB)
  rw [hC] at this
  omega

/-- More than `m` primes in the range from `B0` to `2 (m + B0 + 2)^2`. -/
theorem primes_in_range (m B0 : ℕ) :
    m < ((Finset.range (2 * (m + B0 + 2) ^ 2 + 1)).filter
      (fun p => p.Prime ∧ B0 ≤ p)).card := by
  have h := many_primes (m + B0)
  have hsub : (Finset.range (2 * (m + B0 + 2) ^ 2 + 1)).filter Nat.Prime ⊆
      (Finset.range (2 * (m + B0 + 2) ^ 2 + 1)).filter (fun p => p.Prime ∧ B0 ≤ p)
        ∪ Finset.range B0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    by_cases hb : B0 ≤ p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h2, hb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hc
  omega

/-- Tuples whose coordinatewise images lie in `Acc` are at most `|Acc| F^m`, when every fiber
of `f` has at most `F` elements. -/
theorem pre_card {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B] (f : A → B) (F m : ℕ)
    (hF : ∀ b, (Finset.univ.filter (fun a => f a = b)).card ≤ F) (Acc : Finset (Fin m → B)) :
    (Finset.univ.filter (fun a : Fin m → A => (fun i => f (a i)) ∈ Acc)).card
      ≤ Acc.card * F ^ m := by
  have hsub : Finset.univ.filter (fun a : Fin m → A => (fun i => f (a i)) ∈ Acc) ⊆
      Acc.biUnion (fun v => Fintype.piFinset (fun i => Finset.univ.filter (fun a => f a = v i))) := by
    intro a ha
    have hmem := (Finset.mem_filter.mp ha).2
    refine Finset.mem_biUnion.mpr ⟨_, hmem, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (F ^ m) (fun v _ => ?_)).trans (by rw [smul_eq_mul])
  rw [Fintype.card_piFinset]
  calc ∏ i : Fin m, (Finset.univ.filter (fun a => f a = v i)).card
      ≤ ∏ _i : Fin m, F := Finset.prod_le_prod (fun i _ => hF (v i))
    _ = F ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A residue class modulo `p` has at most `N / p + 1` members below `N`. -/
theorem mod_fiber (N p c : ℕ) :
    ((Finset.range N).filter (fun b => b % p = c)).card ≤ N / p + 1 := by
  have h := Finset.card_le_card_of_injOn (s := (Finset.range N).filter (fun b => b % p = c))
    (t := Finset.range (N / p + 1)) (fun b => b / p)
    (fun b hb => by
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right hb'.le))))
    (fun a ha b hb hab => by
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      have e1 := Nat.div_add_mod a p
      have e2 := Nat.div_add_mod b p
      simp only [] at hab
      rw [hab, ha'] at e1
      rw [hb'] at e2
      omega)
  rw [Finset.card_range] at h
  exact h

/-- Bernoulli's inequality in the form used here. -/
theorem bernoulli_nat (q : ℕ) : ∀ m, m ≤ q + 1 → (q + 1) ^ m * (q + 1 - m) ≤ q ^ m * (q + 1) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    obtain ⟨r, hr⟩ : ∃ r, q + 1 - (m + 1) = r := ⟨_, rfl⟩
    have hr' : q + 1 - m = r + 1 := by omega
    have hq : q = r + m := by omega
    rw [hr] 
    rw [hr'] at h
    have h2 : (q + 1) * r ≤ q * (r + 1) := by
      rw [hq]; nlinarith
    calc (q + 1) ^ (m + 1) * r = (q + 1) ^ m * ((q + 1) * r) := by ring
      _ ≤ (q + 1) ^ m * (q * (r + 1)) := Nat.mul_le_mul_left _ h2
      _ = (q + 1) ^ m * (r + 1) * q := by ring
      _ ≤ q ^ m * (q + 1) * q := Nat.mul_le_mul_right _ h
      _ = q ^ (m + 1) * (q + 1) := by ring

/-- For `q ≥ 2m`: `(q+1)^m ≤ 2 q^m`. -/
theorem succ_pow_le (q m : ℕ) (h : 2 * m ≤ q) : (q + 1) ^ m ≤ 2 * q ^ m := by
  have hb := bernoulli_nat q m (by omega)
  have h1 : q + 1 ≤ 2 * (q + 1 - m) := by omega
  have h2 : (q + 1) ^ m * (q + 1) ≤ 2 * q ^ m * (q + 1) := by
    calc (q + 1) ^ m * (q + 1) ≤ (q + 1) ^ m * (2 * (q + 1 - m)) := Nat.mul_le_mul_left _ h1
      _ = 2 * ((q + 1) ^ m * (q + 1 - m)) := by ring
      _ ≤ 2 * (q ^ m * (q + 1)) := Nat.mul_le_mul_left _ hb
      _ = 2 * q ^ m * (q + 1) := by ring
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

/-! # The cuts -/

section cuts

open PEqualNP.CircuitLowerBounds

/-- Second level in the verifier form of `Defs/TimeAlt`. -/
def Sigma2Form (L : Language Bool) : Prop :=
  ∃ (R : Set (List Bool × List Bool)) (p : Polynomial ℕ), DecidableInPolyTime encodePair R ∧
    ∀ x : List Bool, x ∈ L ↔ Alt 2 (p.eval x.length) (fun w => (x, w) ∈ R)

/-- Merlin-Arthur, in the form of the hub's statement 19f700f5b349. -/
def InMA (L : Language Bool) : Prop :=
  ∃ (V : Set (List Bool × List Bool)) (q : Polynomial ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair V ∧ ∀ x : List Bool, (x ∈ L → ∃ w : Fin (q.eval x.length) → Bool, ∃ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) ∧ 2 * 2 ^ q.eval x.length ≤ 3 * S.card) ∧ (x ∉ L → ∀ w : Fin (q.eval x.length) → Bool, ∀ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) → 3 * S.card ≤ 2 ^ q.eval x.length)

open Classical in
/-- The prover's answers to the `m` queries the verifier asks on input `x` with random string
`r`: query number `i` is `Qf (x, 1^i 0 r)`, answered by membership in `O`. -/
noncomputable def answers (O : Language Bool) (Qf : List Bool × List Bool → List Bool)
    (x r : List Bool) (m : ℕ) : List Bool :=
  (List.range m).map (fun i => decide (Qf (x, List.replicate i true ++ false :: r) ∈ O))

/-- A public-coin proof system with the prover given as a language: polynomial-time queries
`Qf` and decision `V0`, an honest prover `O` in EXP, completeness 2/3 with `O`, soundness 1/3
against every prover `A`. The queries do not depend on earlier answers; a query carries what
the prover may see (the input and a prefix of the random string). -/
def HasProtocol (L : Language Bool) : Prop :=
  ∃ (Qf : List Bool × List Bool → List Bool) (V0 : Set (List Bool × List Bool))
    (q : Polynomial ℕ) (O : Language Bool),
    ComputableInPolyTime encodePair (fun x : List Bool => x) Qf ∧
    DecidableInPolyTime encodePair V0 ∧ O ∈ EXP ∧
    ∀ x : List Bool,
      (x ∈ L → ∃ S : Finset (Fin (q.eval x.length) → Bool),
        (∀ r ∈ S, (x, List.ofFn r ++ answers O Qf x (List.ofFn r) (q.eval x.length)) ∈ V0) ∧
          2 * 2 ^ q.eval x.length ≤ 3 * S.card) ∧
      (x ∉ L → ∀ (A : Language Bool) (S : Finset (Fin (q.eval x.length) → Bool)),
        (∀ r ∈ S, (x, List.ofFn r ++ answers A Qf x (List.ofFn r) (q.eval x.length)) ∈ V0) →
          3 * S.card ≤ 2 ^ q.eval x.length)

/-- Cut 1: deterministic exponential time is inside nondeterministic exponential time. -/
theorem cut1 : EXP ⊆ NEXP := exp_sub_nexp

/-- Cut 2 (Meyer): with polynomial-size circuits, exponential time is in the second level. -/
theorem cut2 : EXP ⊆ PPoly → ∀ L : Language Bool, L ∈ EXP → Sigma2Form L :=
  fun h L hL => meyer h L hL

/-! ## Towards cut 4 -/

theorem dropN_len (s : Word) : (dropN s).length ≤ s.length := by
  unfold dropN
  rw [List.length_tail]
  have : (s.dropWhile id).length ≤ s.length := (List.dropWhile_sublist id).length_le
  omega

/-- EXP is closed under stripping a padding in front. -/
theorem exp_dropN (O : Language Bool) (hO : O ∈ EXP) :
    ({z | dropN z ∈ O} : Language Bool) ∈ EXP := by
  obtain ⟨k, f, hf, hcomp⟩ := hO
  obtain ⟨p, hp⟩ := PEqualNP.Library.Machines.time_of_polyTime cpt_dropN
  obtain ⟨j, hj⟩ := PEqualNP.Library.Helpers.polynomial_le_pow_add p
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_29
  obtain ⟨K, hK⟩ := final_bound (j + k + 6) (j + k + 1)
  have h := PEqualNP.Library.Machines.comp_time (fun x : List Bool => x) (fun x : List Bool => x)
    Computability.encodeBool dropN f (fun n => p.eval n) (fun n => 2 ^ (n ^ k) + k) (fun n => n)
    hp hcomp (fun a b hab => by
      show 2 ^ (a ^ k) + k ≤ 2 ^ (b ^ k) + k
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.pow_le_pow_left hab k)
      omega) dropN_len
  refine ⟨K, fun z => f (dropN z), fun z => hf (dropN z),
    PEqualNP.Library.Machines.time_mono h (fun n => le_trans ?_ (hK n))⟩
  have hP1 : n + 1 ≤ (n + 1) ^ (j + k + 1) := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ (j + k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : n ^ j ≤ (n + 1) ^ (j + k + 1) :=
    (Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : 2 ^ (n ^ k) ≤ 2 ^ ((n + 1) ^ (j + k + 1)) :=
    Nat.pow_le_pow_right (by norm_num)
      ((Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hPE : (n + 1) ^ (j + k + 1) ≤ 2 ^ ((n + 1) ^ (j + k + 1)) := (Nat.lt_two_pow_self).le
  have hpn := hj n
  generalize (n + 1) ^ (j + k + 1) = P at hP1 h1 h2 hPE ⊢
  have hE1 : 1 ≤ 2 ^ P := Nat.one_le_two_pow
  have hs : p.eval n + (2 * n + 2) + (2 ^ (n ^ k) + k) ≤ (j + k + 4) * 2 ^ P := by
    have e : (j + k + 4) * 2 ^ P = j * 2 ^ P + k * 2 ^ P + 4 * 2 ^ P := by ring
    have a1 : j ≤ j * 2 ^ P := Nat.le_mul_of_pos_right _ hE1
    have a2 : k ≤ k * 2 ^ P := Nat.le_mul_of_pos_right _ hE1
    rw [e]
    generalize 2 ^ P = E at *
    generalize j * E = jE at *
    generalize k * E = kE at *
    omega
  show p.eval n + (2 * n + 2) + (2 ^ (n ^ k) + k) ≤ 2 ^ ((j + k + 6) * P)
  calc p.eval n + (2 * n + 2) + (2 ^ (n ^ k) + k) ≤ (j + k + 4) * 2 ^ P := hs
    _ ≤ 2 ^ (j + k + 4) * 2 ^ P := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (j + k + 4 + P) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((j + k + 6) * P) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have e : (j + k + 6) * P = (j + k + 5) * P + P := by ring
        have : j + k + 5 ≤ (j + k + 5) * P := Nat.le_mul_of_pos_right _ (by omega)
        rw [e]
        omega

/-- The first `a` coordinates of a longer random string. -/
def preF {a b : ℕ} (h : a ≤ b) (r : Fin b → Bool) : Fin a → Bool :=
  fun i => r ⟨i.1, lt_of_lt_of_le i.2 h⟩

theorem ofFn_pre {a b : ℕ} (h : a ≤ b) (r : Fin b → Bool) :
    (List.ofFn r).take a = List.ofFn (preF h r) := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp [preF]

/-- A set of long strings is at most `2^(b-a)` times the set of its prefixes. -/
theorem card_pre_le {a b : ℕ} (h : a ≤ b) (S' : Finset (Fin b → Bool)) :
    S'.card ≤ (S'.image (preF h)).card * 2 ^ (b - a) := by
  have hinj := Finset.card_le_card_of_injOn (s := S')
    (t := (S'.image (preF h)) ×ˢ (Finset.univ : Finset (Fin (b - a) → Bool)))
    (fun r => (preF h r, fun i : Fin (b - a) => r ⟨a + i.1, by omega⟩))
    (fun r hr => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hr), Finset.mem_univ _⟩)
    (fun r1 _ r2 _ he => by
      have he1 := congrArg Prod.fst he
      have he2 := congrArg Prod.snd he
      funext i
      by_cases hi : i.1 < a
      · have := congrFun he1 ⟨i.1, hi⟩
        exact this
      · have := congrFun he2 ⟨i.1 - a, by omega⟩
        simp only [] at this
        have e : (⟨a + (i.1 - a), by omega⟩ : Fin b) = i := Fin.ext (by simp; omega)
        rw [e] at this
        exact this)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hinj
  exact hinj

/-- Extend a short string by a tail. -/
def extF {a b : ℕ} (p : (Fin a → Bool) × (Fin (b - a) → Bool)) : Fin b → Bool :=
  fun i => if hi : i.1 < a then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - a, by omega⟩

theorem pre_ext {a b : ℕ} (h : a ≤ b) (p : (Fin a → Bool) × (Fin (b - a) → Bool)) :
    preF h (extF p) = p.1 := by
  funext i
  unfold preF extF
  simp [i.2]

theorem ext_inj {a b : ℕ} (h : a ≤ b) :
    Function.Injective (extF : (Fin a → Bool) × (Fin (b - a) → Bool) → Fin b → Bool) := by
  intro p1 p2 he
  apply Prod.ext
  · rw [← pre_ext h p1, ← pre_ext h p2, he]
  · funext i
    have := congrFun he ⟨a + i.1, by omega⟩
    unfold extF at this
    simp only [Nat.not_lt.mpr (Nat.le_add_right a i.1), dite_false, Nat.add_sub_cancel_left] at this
    exact this

theorem ofFn_getD (l : List Bool) (b : ℕ) (hl : l.length = b) :
    List.ofFn (fun i : Fin b => l.getD i.1 false) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h2

theorem wPadq {n : α → ℕ} {w : α → Word} (hn : N e n) (hw : W e w) :
    W e (fun y => padq (n y) (w y)) :=
  wEq (wApp (nSub (nSub hn (nK 1)) (wLen hw)) (wApp (wK [false]) hw)) (fun _ => rfl)

theorem wQf {Qf : List Bool × List Bool → List Bool}
    (hQ : ComputableInPolyTime encodePair (fun x : List Bool => x) Qf) {f g : α → Word}
    (hf : W e f) (hg : W e g) : W e (fun y => Qf (f y, g y)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨fun s => Qf (u s, v s), cpt_comp (cpt_pair hu hv) hQ, fun x => by
    show Qf (u (e x), v (e x)) = Qf (f x, g x)
    rw [eu, ev]⟩

end cuts

section proto

open PEqualNP.CircuitLowerBounds

/-! # Pass 9: small tools for the proof system -/

theorem ind_sum (s : ℕ) : ∀ M : ℕ,
    ((List.range M).map (fun i => if i < s then 1 else 0)).sum = min s M
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, ind_sum s M]
    by_cases h : M < s
    · simp [h]; omega
    · simp [h]; omega

theorem pow_size_le (n : ℕ) : 2 ^ Nat.size n ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have hs : 0 < Nat.size n := Nat.size_pos.mpr h
    have h1 : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.mp (by omega)
    have h2 : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

theorem nSize {n : α → ℕ} (hn : N e n) : N e (fun y => Nat.size (n y)) := by
  have hn' : N (extended e) (fun z : ℕ × α => n z.2) := wLift hn
  have i1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  have h := nSum (n := fun y => n y + 1)
    (f := fun i y => if min (2 ^ i) (n y + 1) ≤ n y then 1 else 0) (nAdd hn (nK 1))
    (nIf (nLe (nCapPow (nK 2) i1 (nAdd hn' (nK 1))) hn') (nK 1) (nK 0))
  refine wEq h (fun y => congrArg un ?_)
  dsimp only
  have e1 : (fun i => if min (2 ^ i) (n y + 1) ≤ n y then 1 else 0)
      = (fun i => if i < Nat.size (n y) then 1 else 0) := by
    funext i
    have : min (2 ^ i) (n y + 1) ≤ n y ↔ i < Nat.size (n y) := by
      rw [Nat.lt_size]
      omega
    simp only [this]
  rw [e1, ind_sum]
  have : Nat.size (n y) ≤ n y + 1 := Nat.size_le.mpr (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)))
  omega

theorem nPowSize {n : α → ℕ} (hn : N e n) : N e (fun y => 2 ^ Nat.size (n y)) := by
  refine wEq (nCapPow (nK 2) (nSize hn) (nAdd (nMul (nK 2) hn) (nK 1))) (fun y => congrArg un ?_)
  exact min_eq_left (pow_size_le _)

theorem hd_rep (i : ℕ) (r : Word) : hd (List.replicate i true ++ false :: r) = un i := by
  unfold hd
  induction i with
  | zero => simp [un]
  | succ m ih => simp [List.replicate_succ, ih, un]

theorem dropN_rep (i : ℕ) (r : Word) : dropN (List.replicate i true ++ false :: r) = r := by
  unfold dropN
  induction i with
  | zero => simp
  | succ m ih => simp [List.replicate_succ]

theorem block_map {β : Type} (f : ℕ → β) (n off k : ℕ) (h : off + k ≤ n) :
    (((List.range n).map f).drop off).take k = (List.range k).map (fun b => f (off + b)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp

theorem block_flat (kb : ℕ) : ∀ (l : List ℕ) (v : ℕ), v < l.length →
    ((l.flatMap (binW kb)).drop (v * kb)).take kb = binW kb (l.getD v 0)
  | [], v, h => by simp at h
  | a :: l, 0, _ => by
    rw [List.flatMap_cons, Nat.zero_mul, List.drop_zero,
      List.take_left' (binW_length kb a)]
    rfl
  | a :: l, v + 1, h => by
    have h' : v < l.length := by simpa using h
    rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm (v * kb) kb]
    have : List.drop (kb + v * kb) (binW kb a ++ l.flatMap (binW kb))
        = List.drop (v * kb) (l.flatMap (binW kb)) := by
      rw [← List.drop_drop, List.drop_left' (binW_length kb a)]
    rw [this, block_flat kb l v h']
    simp

/-- The low bits of a number, lowest first, as numbers. -/
def rbits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, a => a % 2 :: rbits k (a / 2)

theorem rbits_length : ∀ k a, (rbits k a).length = k
  | 0, _ => rfl
  | k + 1, a => by rw [rbits, List.length_cons, rbits_length k]

theorem rbits_getD : ∀ (k a v : ℕ), v < k → (rbits k a).getD v 0 = a / 2 ^ v % 2
  | 0, _, _, h => by omega
  | k + 1, a, 0, _ => by simp [rbits]
  | k + 1, a, v + 1, h => by
    rw [rbits, List.getD_cons_succ, rbits_getD k (a / 2) v (by omega), Nat.div_div_eq_div_mul,
      pow_succ']

theorem sum_double {R : Type} [AddCommMonoid R] (G : ℕ → R) : ∀ n : ℕ,
    ∑ a ∈ Finset.range (2 * n), G a = ∑ a ∈ Finset.range n, (G (2 * a) + G (2 * a + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_double G n, Finset.sum_range_succ, add_assoc]

theorem sumB_range {F : Type} [Field F] (f : List F → F) : ∀ (k : ℕ) (pre : List F),
    sumB k f pre = ∑ a ∈ Finset.range (2 ^ k), f (pre ++ (rbits k a).map (fun b : ℕ => (b : F)))
  | 0, pre => by simp [sumB, rbits]
  | k + 1, pre => by
    rw [sumB, sumB_range f k, sumB_range f k, pow_succ', sum_double, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have e0 : rbits (k + 1) (2 * a) = 0 :: rbits k a := by
      rw [rbits, show 2 * a % 2 = 0 by omega, show 2 * a / 2 = a by omega]
    have e1 : rbits (k + 1) (2 * a + 1) = 1 :: rbits k a := by
      rw [rbits, show (2 * a + 1) % 2 = 1 by omega, show (2 * a + 1) / 2 = a by omega]
    rw [e0, e1]
    simp [List.append_assoc]

open Polynomial in
theorem acc_of_local {F : Type} [Field F] (S : List F → F) (Φ : List F → F[X] → F) (d : ℕ → ℕ)
    (P : List F → F[X]) (ts : List F) (cl : ℕ → F)
    (hloc : ∀ i (hi : i < ts.length), (P (ts.take i)).natDegree ≤ d i ∧
      Φ (ts.take i) (P (ts.take i)) = cl i ∧ cl (i + 1) = (P (ts.take i)).eval ts[i])
    (hfin : cl ts.length = S ts) : acc S Φ d P [] (cl 0) ts := by
  have key : ∀ (rest pre : List F), pre ++ rest = ts → acc S Φ d P pre (cl pre.length) rest := by
    intro rest
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_30
    induction rest with
    | nil =>
      intro pre h
      rw [List.append_nil] at h
      subst h
      exact hfin
    | cons t rest ih =>
      intro pre h
      have hi : pre.length < ts.length := by rw [← h]; simp
      have ht : ts.take pre.length = pre := by rw [← h]; simp
      have hg : ts[pre.length] = t := by subst h; simp
      obtain ⟨h1, h2, h3⟩ := hloc pre.length hi
      rw [ht] at h1 h2 h3
      refine ⟨h1, h2, ?_⟩
      have := ih (pre ++ [t]) (by rw [List.append_assoc]; exact h)
      rw [List.length_append, List.length_singleton, h3, hg] at this
      exact this
  exact key ts [] rfl

/-! # Random bits to field elements: the count -/

theorem blk_fiber (kb p : ℕ) [NeZero p] (b : ZMod p) :
    (Finset.univ.filter (fun a : Fin kb → Bool => ((num (List.ofFn a) : ℕ) : ZMod p) = b)).card
      ≤ 2 ^ kb / p + 1 := by
  refine (Finset.card_le_card_of_injOn
    (t := (Finset.range (2 ^ kb)).filter (fun n => n % p = b.val))
    (fun a => num (List.ofFn a)) ?_ ?_).trans (mod_fiber _ _ _)
  · intro a ha
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
    · have := num_lt (List.ofFn a)
      rwa [List.length_ofFn] at this
    · rw [← ha', ZMod.val_natCast]
  · intro a _ a' _ h
    exact List.ofFn_injective (num_inj (List.ofFn a) (List.ofFn a') (by simp) h)

/-- Strings of `q` random bits whose first `m` blocks of `kb` bits, read as numbers modulo
`p`, land in `Acc`. -/
theorem sample_bound (q m kb p : ℕ) [NeZero p] (hfit : m * kb ≤ q)
    (Acc : Finset (Fin m → ZMod p)) (S : Finset (Fin q → Bool))
    (hS : ∀ r ∈ S, (fun i : Fin m =>
      ((num (((List.ofFn r).drop (i.1 * kb)).take kb) : ℕ) : ZMod p)) ∈ Acc) :
    S.card ≤ Acc.card * (2 ^ kb / p + 1) ^ m * 2 ^ (q - m * kb) := by
  classical
  have hidx : ∀ (i : Fin m) (b : Fin kb), i.1 * kb + b.1 < m * kb := by
    intro i b
    calc i.1 * kb + b.1 < i.1 * kb + kb := by omega
      _ = (i.1 + 1) * kb := by ring
      _ ≤ m * kb := Nat.mul_le_mul_right _ i.2
  let blk : (Fin (m * kb) → Bool) → (Fin m → Fin kb → Bool) :=
    fun r i b => r ⟨i.1 * kb + b.1, hidx i b⟩
  let f : (Fin kb → Bool) → ZMod p := fun a => ((num (List.ofFn a) : ℕ) : ZMod p)
  have hb : ∀ (r : Fin q → Bool) (i : Fin m),
      List.ofFn (blk (preF hfit r) i) = ((List.ofFn r).drop (i.1 * kb)).take kb := by
    intro r i
    have hle : i.1 * kb + kb ≤ q := by
      calc i.1 * kb + kb = (i.1 + 1) * kb := by ring
        _ ≤ m * kb := Nat.mul_le_mul_right _ i.2
        _ ≤ q := hfit
    apply List.ext_getElem
    · simp; omega
    · intro j h1 h2
      simp [blk, preF]
  have h1 := card_pre_le hfit S
  have h2 : (S.image (preF hfit)).card ≤ (Finset.univ.filter
      (fun t : Fin m → Fin kb → Bool => (fun i => f (t i)) ∈ Acc)).card := by
    refine Finset.card_le_card_of_injOn blk ?_ ?_
    · intro r' hr'
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr')
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have e : (fun i => f (blk (preF hfit r) i)) = (fun i : Fin m =>
          ((num (((List.ofFn r).drop (i.1 * kb)).take kb) : ℕ) : ZMod p)) :=
        funext (fun i => by
          show ((num (List.ofFn (blk (preF hfit r) i)) : ℕ) : ZMod p) = _
          rw [hb r i])
      rw [e]
      exact hS r hr
    · intro r1 _ r2 _ he
      funext l
      have hkb : 0 < kb := by
        rcases Nat.eq_zero_or_pos kb with h | h
        · exfalso
          have h0 : m * kb = 0 := by rw [h, Nat.mul_zero]
          have := lt_of_lt_of_eq l.2 h0
          omega
        · exact h
      have hdiv : l.1 / kb < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq l.2 (Nat.mul_comm m kb))
      have h3 := congrFun (congrFun he ⟨l.1 / kb, hdiv⟩) ⟨l.1 % kb, Nat.mod_lt _ hkb⟩
      have el : (⟨l.1 / kb * kb + l.1 % kb, hidx ⟨_, hdiv⟩ ⟨_, Nat.mod_lt _ hkb⟩⟩ :
          Fin (m * kb)) = l := Fin.ext (Nat.div_add_mod' l.1 kb)
      simp only [blk] at h3
      rw [el] at h3
      exact h3
  have h3 := pre_card f (2 ^ kb / p + 1) m (fun b => blk_fiber kb p b) Acc
  calc S.card ≤ (S.image (preF hfit)).card * 2 ^ (q - m * kb) := h1
    _ ≤ (Acc.card * (2 ^ kb / p + 1) ^ m) * 2 ^ (q - m * kb) :=
      Nat.mul_le_mul_right _ (h2.trans h3)

/-! # The parameters of the proof system -/

/-- The data of a second-level language: the length polynomial, a time polynomial, and the
code of a machine for the complement of the relation. -/
structure Sys where
  pR : Polynomial ℕ
  tT : Polynomial ℕ
  c : Code

/-- The length of each of the two quantified blocks. -/
def s1 (Y : Sys) (x : Word) : ℕ := Y.pR.eval x.length
/-- The width of the clock. -/
def wtP (Y : Sys) (x : Word) : ℕ := Nat.size (Y.tT.eval x.length + 1)
/-- The width of a stack position. -/
def w2P (Y : Sys) (x : Word) : ℕ :=
  Nat.size (2 * x.length + 2 * s1 Y x + 2 ^ wtP Y x + 3)
def parP (Y : Sys) (x : Word) : Par :=
  ⟨s1 Y x, wtP Y x, w2P Y x, Y.c.nstk, bnd Y.c + 1 + w2P Y x⟩
/-- The number of variables, which is the number of rounds. -/
def mP (Y : Sys) (x : Word) : ℕ :=
  s1 Y x + 5 * 2 ^ wtP Y x * (Y.c.nstk + 1) * (2 ^ w2P Y x + 1) * (bnd Y.c + 1 + w2P Y x)
/-- The degree bound. -/
def dP (Y : Sys) (x : Word) : ℕ :=
  2 ^ wtP Y x * 2 ^ w2P Y x * (2 * x.length + 2 * s1 Y x + 2) *
    (1 + 9 * (bnd Y.c + 1) + 3 * Y.c.nstk * (bnd Y.c + 1) + (3 * Y.c.nstk + 1) * w2P Y x)
/-- The least prime used. -/
def b0P (Y : Sys) (x : Word) : ℕ := 6 * mP Y x * dP Y x + 1
/-- The primes used are below this. -/
def uP (Y : Sys) (x : Word) : ℕ := 2 * (mP Y x + b0P Y x + 2) ^ 2 + 1
/-- The number of bits of a challenge and of a value. -/
def kbP (Y : Sys) (x : Word) : ℕ := Nat.size (2 * mP Y x * uP Y x)

theorem mP_eq (Y : Sys) (x : Word) : mP Y x = mTot (parP Y x) := rfl

theorem qS1 (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => s1 Y (x y)) := nPoly Y.pR hx
theorem qWt (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => wtP Y (x y)) :=
  nSize (nAdd (nPoly Y.tT hx) (nK 1))
theorem qA (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => 2 ^ wtP Y (x y)) :=
  nPowSize (nAdd (nPoly Y.tT hx) (nK 1))
theorem qW2a (Y : Sys) {x : α → Word} (hx : W e x) :
    N e (fun y => 2 * (x y).length + 2 * s1 Y (x y) + 2 ^ wtP Y (x y) + 3) :=
  nAdd (nAdd (nAdd (nMul (nK 2) (wLen hx)) (nMul (nK 2) (qS1 Y hx))) (qA Y hx)) (nK 3)
theorem qW2 (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => w2P Y (x y)) :=
  nSize (qW2a Y hx)
theorem qE2 (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => 2 ^ w2P Y (x y)) :=
  nPowSize (qW2a Y hx)
theorem qI (Y : Sys) {x : α → Word} (hx : W e x) :
    N e (fun y => bnd Y.c + 1 + w2P Y (x y)) := nAdd (nK (bnd Y.c + 1)) (qW2 Y hx)
theorem qM (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => mP Y (x y)) :=
  nAdd (qS1 Y hx) (nMul (nMul (nMul (nMul (nK 5) (qA Y hx)) (nK (Y.c.nstk + 1)))
    (nAdd (qE2 Y hx) (nK 1))) (qI Y hx))
theorem qD (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => dP Y (x y)) :=
  nMul (nMul (nMul (qA Y hx) (qE2 Y hx))
    (nAdd (nAdd (nMul (nK 2) (wLen hx)) (nMul (nK 2) (qS1 Y hx))) (nK 2)))
    (nAdd (nK (1 + 9 * (bnd Y.c + 1) + 3 * Y.c.nstk * (bnd Y.c + 1)))
      (nMul (nK (3 * Y.c.nstk + 1)) (qW2 Y hx)))
theorem qB0 (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => b0P Y (x y)) :=
  nAdd (nMul (nMul (nK 6) (qM Y hx)) (qD Y hx)) (nK 1)
theorem qU (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => uP Y (x y)) :=
  nAdd (nMul (nK 2) (nPow (nAdd (nAdd (qM Y hx) (qB0 Y hx)) (nK 2)) 2)) (nK 1)
theorem qKb (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => kbP Y (x y)) :=
  nSize (nMul (nMul (nK 2) (qM Y hx)) (qU Y hx))
theorem qK2 (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => 2 ^ kbP Y (x y)) :=
  nPowSize (nMul (nMul (nK 2) (qM Y hx)) (qU Y hx))

/-! # The verifier -/

/-- Challenge number `i`: block `i` of the random string, as a number. -/
def rhoN (kb : ℕ) (r : Word) (i : ℕ) : ℕ := num ((r.drop (i * kb)).take kb)

theorem nNumK {kb : α → ℕ} {w : α → Word} (hkb : N e kb) (hK2 : N e (fun y => 2 ^ kb y))
    (hw : W e w) : N e (fun y => num ((w y).take (kb y))) := by
  refine wEq (nNumU hK2 (wTake hkb hw)) (fun y => congrArg un ?_)
  exact numU_eq _ _ (Nat.pow_le_pow_right (by norm_num) (List.length_take_le _ _))

theorem nRho {kb i : α → ℕ} {r : α → Word} (hkb : N e kb) (hK2 : N e (fun y => 2 ^ kb y))
    (hr : W e r) (hi : N e i) : N e (fun y => rhoN (kb y) (r y) (i y)) :=
  nNumK hkb hK2 (wDrop (nMul hi hkb) hr)

/-- Where the answers for prime `p` and round `rd` begin. -/
def offP (Y : Sys) (x : Word) (p rd : ℕ) : ℕ :=
  s1 Y x + (p * mP Y x + rd) * (dP Y x + 1) * kbP Y x

/-- The prover's values at `0, …, d` for prime `p` and round `rd`. -/
def valsP (Y : Sys) (x ans : Word) (p rd : ℕ) : List ℕ :=
  (List.range (dP Y x + 1)).map
    (fun j => num ((ans.drop (offP Y x p rd + j * kbP Y x)).take (kbP Y x)))

/-- The claim entering round `rd`. -/
def claimP (Y : Sys) (x r ans : Word) (p rd : ℕ) : ℕ :=
  if rd = 0 then 0
  else lagN p (dP Y x) (fun j => (valsP Y x ans p (rd - 1)).getD j 0)
    (rhoN (kbP Y x) r (rd - 1) % p)

def roundP (Y : Sys) (x r ans : Word) (p rd : ℕ) : Bool :=
  decide ((lagN p (dP Y x) (fun j => (valsP Y x ans p rd).getD j 0) 0
    + lagN p (dP Y x) (fun j => (valsP Y x ans p rd).getD j 0) 1) % p
      = claimP Y x r ans p rd % p)

/-- The challenge point modulo `p`. -/
def ptQ (Y : Sys) (x r : Word) (p : ℕ) : List ℕ :=
  (List.range (mP Y x)).map (fun v => rhoN (kbP Y x) r v % p)

/-- The value of the product polynomial for `x` and `y1`, modulo `p`, at a point. -/
noncomputable def gNP (Y : Sys) (x y1 : Word) (p : ℕ) (pt : List ℕ) : ℕ :=
  gN p (fun v => pt.getD v 0) (instL (parP Y x) (2 * x.length + y1.length + s1 Y x + 1))
    (Schk (parP Y x) Y.c (bnd Y.c + 1)) (fchk (parP Y x) Y.c (bnd Y.c + 1) x y1)

noncomputable def finalP (Y : Sys) (x r ans : Word) (p : ℕ) : Bool :=
  decide (claimP Y x r ans p (mP Y x) % p
    = gNP Y x (ans.take (s1 Y x)) p (ptQ Y x r p) % p)

/-- The verifier: for every prime in the range, the sum check for the claim that the count is
zero modulo that prime. -/
noncomputable def Vf (Y : Sys) (x r ans : Word) : Bool :=
  (List.range (uP Y x)).all (fun p => !(primeB p && decide (b0P Y x ≤ p)) ||
    ((List.range (mP Y x)).all (fun rd => roundP Y x r ans p rd) && finalP Y x r ans p))

theorem w2P_pos (Y : Sys) (x : Word) : 1 ≤ w2P Y x :=
  Nat.size_pos.mpr (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 3 _))

theorem nGNP (Y : Sys) {x y1 : α → Word} {p : α → ℕ} {pt : α → List ℕ} (hx : W e x)
    (hy1 : W e y1) (hp : N e p) (hpt : L e un pt) :
    N e (fun y => gNP Y (x y) (y1 y) (p y) (pt y)) :=
  nGN Y.c (bnd Y.c + 1) hx hy1 hpt hp (qS1 Y hx) (qWt Y hx) (qA Y hx) (qW2 Y hx) (qE2 Y hx)
    (qI Y hx) (nAdd (qA Y hx) (qE2 Y hx)) (fun _ => rfl) (fun _ => rfl)
    (fun y => w2P_pos Y (x y)) (fun _ => Nat.le_add_right _ _) (fun _ => Nat.le_add_left _ _)

theorem qOff (Y : Sys) {x : α → Word} {p rd : α → ℕ} (hx : W e x) (hp : N e p) (hrd : N e rd) :
    N e (fun y => offP Y (x y) (p y) (rd y)) :=
  nAdd (qS1 Y hx) (nMul (nMul (nAdd (nMul hp (qM Y hx)) hrd) (nAdd (qD Y hx) (nK 1))) (qKb Y hx))

theorem lValsP (Y : Sys) {x ans : α → Word} {p rd : α → ℕ} (hx : W e x) (hans : W e ans)
    (hp : N e p) (hrd : N e rd) : L e un (fun y => valsP Y (x y) (ans y) (p y) (rd y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hans' : W (extended e) (fun z : ℕ × α => ans z.2) := wLift hans
  have hp' : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have hrd' : N (extended e) (fun z : ℕ × α => rd z.2) := wLift hrd
  have i1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact lRange (v := un) (n := fun y => dP Y (x y) + 1)
    (f := fun j y => num (((ans y).drop (offP Y (x y) (p y) (rd y) + j * kbP Y (x y))).take
      (kbP Y (x y)))) (nAdd (qD Y hx) (nK 1))
    (nNumK (qKb Y hx') (qK2 Y hx')
      (wDrop (nAdd (qOff Y hx' hp' hrd') (nMul i1 (qKb Y hx'))) hans'))

theorem nClaim (Y : Sys) {x r ans : α → Word} {p rd : α → ℕ} (hx : W e x) (hr : W e r)
    (hans : W e ans) (hp : N e p) (hrd : N e rd) :
    N e (fun y => claimP Y (x y) (r y) (ans y) (p y) (rd y)) :=
  nIf (nEq hrd (nK 0)) (nK 0)
    (nLagN hp (qD Y hx) (lValsP Y hx hans hp (nSub hrd (nK 1)))
      (nMod (nRho (qKb Y hx) (qK2 Y hx) hr (nSub hrd (nK 1))) hp))

-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_31
theorem bRound (Y : Sys) {x r ans : α → Word} {p rd : α → ℕ} (hx : W e x) (hr : W e r)
    (hans : W e ans) (hp : N e p) (hrd : N e rd) :
    B e (fun y => roundP Y (x y) (r y) (ans y) (p y) (rd y)) :=
  nEq (nMod (nAdd (nLagN hp (qD Y hx) (lValsP Y hx hans hp hrd) (nK 0))
    (nLagN hp (qD Y hx) (lValsP Y hx hans hp hrd) (nK 1))) hp)
    (nMod (nClaim Y hx hr hans hp hrd) hp)

theorem lPtP (Y : Sys) {x r : α → Word} {p : α → ℕ} (hx : W e x) (hr : W e r) (hp : N e p) :
    L e un (fun y => ptQ Y (x y) (r y) (p y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hr' : W (extended e) (fun z : ℕ × α => r z.2) := wLift hr
  have hp' : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have i1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact lRange (v := un) (n := fun y => mP Y (x y))
    (f := fun v y => rhoN (kbP Y (x y)) (r y) v % p y) (qM Y hx)
    (nMod (nRho (qKb Y hx') (qK2 Y hx') hr' i1) hp')

theorem bFinal (Y : Sys) {x r ans : α → Word} {p : α → ℕ} (hx : W e x) (hr : W e r)
    (hans : W e ans) (hp : N e p) : B e (fun y => finalP Y (x y) (r y) (ans y) (p y)) :=
  nEq (nMod (nClaim Y hx hr hans hp (qM Y hx)) hp)
    (nMod (nGNP Y hx (wTake (qS1 Y hx) hans) hp (lPtP Y hx hr hp)) hp)

theorem bVf (Y : Sys) {x r ans : α → Word} (hx : W e x) (hr : W e r) (hans : W e ans) :
    B e (fun y => Vf Y (x y) (r y) (ans y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hr' : W (extended e) (fun z : ℕ × α => r z.2) := wLift hr
  have hans' : W (extended e) (fun z : ℕ × α => ans z.2) := wLift hans
  have p1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  have hx2 : W (extended (extended e)) (fun w : ℕ × ℕ × α => x w.2.2) := wLift hx'
  have hr2 : W (extended (extended e)) (fun w : ℕ × ℕ × α => r w.2.2) := wLift hr'
  have hans2 : W (extended (extended e)) (fun w : ℕ × ℕ × α => ans w.2.2) := wLift hans'
  have p2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.2.1) := wLift p1
  have rd2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.1) := wIndex
  exact wForall (n := fun y => uP Y (x y))
    (f := fun p y => !(primeB p && decide (b0P Y (x y) ≤ p)) ||
      ((List.range (mP Y (x y))).all (fun rd => roundP Y (x y) (r y) (ans y) p rd) &&
        finalP Y (x y) (r y) (ans y) p)) (qU Y hx)
    (bOr (bNot (bAnd (bPrime p1) (nLe (qB0 Y hx') p1)))
      (bAnd (wForall (n := fun z : ℕ × α => mP Y (x z.2))
        (f := fun rd z => roundP Y (x z.2) (r z.2) (ans z.2) z.1 rd) (qM Y hx')
        (bRound Y hx2 hr2 hans2 p2 rd2)) (bFinal Y hx' hr' hans' p1)))

/-! # The queries -/

def qBP (Y : Sys) (x : Word) (i : ℕ) : ℕ := (i - s1 Y x) % kbP Y x
def qJP (Y : Sys) (x : Word) (i : ℕ) : ℕ := (i - s1 Y x) / kbP Y x % (dP Y x + 1)
def qRdP (Y : Sys) (x : Word) (i : ℕ) : ℕ := (i - s1 Y x) / kbP Y x / (dP Y x + 1) % mP Y x
def qPrP (Y : Sys) (x : Word) (i : ℕ) : ℕ := (i - s1 Y x) / kbP Y x / (dP Y x + 1) / mP Y x

/-- What a query shows of the random string: the challenges before its round, modulo its
prime, each in `kb` bits. -/
def preQ (Y : Sys) (x r : Word) (i : ℕ) : Word :=
  if i < s1 Y x then []
  else (List.range (qRdP Y x i)).flatMap
    (fun l => binW (kbP Y x) (rhoN (kbP Y x) r l % qPrP Y x i))

/-- A query: the input, the index, a padding, the challenges. -/
noncomputable def encQ (Y : Sys) (x : Word) (i : ℕ) (pre : Word) : Word :=
  pairB x (pairB (un i) (pairB (un (mP Y x + kbP Y x)) pre))

noncomputable def Qfun (Y : Sys) (q : Word × Word) : Word :=
  encQ Y q.1 (hd q.2).length (preQ Y q.1 (dropN q.2) (hd q.2).length)

theorem nQB (Y : Sys) {x : α → Word} {i : α → ℕ} (hx : W e x) (hi : N e i) :
    N e (fun y => qBP Y (x y) (i y)) := nMod (nSub hi (qS1 Y hx)) (qKb Y hx)
theorem nQJ (Y : Sys) {x : α → Word} {i : α → ℕ} (hx : W e x) (hi : N e i) :
    N e (fun y => qJP Y (x y) (i y)) :=
  nMod (nDiv (nSub hi (qS1 Y hx)) (qKb Y hx)) (nAdd (qD Y hx) (nK 1))
theorem nQRd (Y : Sys) {x : α → Word} {i : α → ℕ} (hx : W e x) (hi : N e i) :
    N e (fun y => qRdP Y (x y) (i y)) :=
  nMod (nDiv (nDiv (nSub hi (qS1 Y hx)) (qKb Y hx)) (nAdd (qD Y hx) (nK 1))) (qM Y hx)
theorem nQPr (Y : Sys) {x : α → Word} {i : α → ℕ} (hx : W e x) (hi : N e i) :
    N e (fun y => qPrP Y (x y) (i y)) :=
  nDiv (nDiv (nDiv (nSub hi (qS1 Y hx)) (qKb Y hx)) (nAdd (qD Y hx) (nK 1))) (qM Y hx)

theorem wPreQ (Y : Sys) {x r : α → Word} {i : α → ℕ} (hx : W e x) (hr : W e r) (hi : N e i) :
    W e (fun y => preQ Y (x y) (r y) (i y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hr' : W (extended e) (fun z : ℕ × α => r z.2) := wLift hr
  have hi' : N (extended e) (fun z : ℕ × α => i z.2) := wLift hi
  have l1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact propIf (nLt hi (qS1 Y hx)) (wK [])
    (wRange (n := fun y => qRdP Y (x y) (i y))
      (f := fun l y => binW (kbP Y (x y)) (rhoN (kbP Y (x y)) (r y) l % qPrP Y (x y) (i y)))
      (nQRd Y hx hi)
      (wBin (qKb Y hx') (nMod (nRho (qKb Y hx') (qK2 Y hx') hr' l1) (nQPr Y hx' hi'))))

theorem wQfun (Y : Sys) {x w : α → Word} (hx : W e x) (hw : W e w) :
    W e (fun y => Qfun Y (x y, w y)) := by
  have hi : N e (fun y => (hd (w y)).length) := wLen (wOne hw cpt_hd)
  have hr : W e (fun y => dropN (w y)) := wOne hw cpt_dropN
  exact wPair hx (wPair hi (wPair (nAdd (qM Y hx) (qKb Y hx)) (wPreQ Y hx hr hi)))

/-! # The honest prover -/

/-- The block number `a` is good: with it, every second block is accepted. -/
def goodH (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word) (a : ℕ) : Bool :=
  (List.range (min (2 ^ s1 Y x) cap)).all
    (fun b => rf (x, binW (s1 Y x) a ++ binW (s1 Y x) b))

/-- Bit `i` of the first good block. -/
def y1bitH (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word) (i : ℕ) : Bool :=
  (List.range (min (2 ^ s1 Y x) cap)).any (fun a => (goodH Y rf cap x a &&
    (List.range a).all (fun a' => !goodH Y rf cap x a')) && (binW (s1 Y x) a).getD i false)

def y1H (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word) : Word :=
  (List.range (s1 Y x)).map (fun i => y1bitH Y rf cap x i)

/-- The point of a partial sum: the challenges so far, the value index, then bits. -/
def ptH (Y : Sys) (x pre : Word) (rd j a : ℕ) : List ℕ :=
  (List.range (mP Y x)).map (fun v =>
    if v < rd then num ((pre.drop (v * kbP Y x)).take (kbP Y x))
    else if v = rd then j else a / 2 ^ (v - rd - 1) % 2)

/-- The honest value: the partial sum by brute force. -/
noncomputable def valH (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x pre : Word)
    (p rd j : ℕ) : ℕ :=
  ((List.range (min (2 ^ (mP Y x - rd - 1)) cap)).map
    (fun a => gNP Y x (y1H Y rf cap x) p (ptH Y x pre rd j a))).sum % p

noncomputable def honH (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x pre : Word) (i : ℕ) :
    Bool :=
  if i < s1 Y x then y1bitH Y rf cap x i
  else (binW (kbP Y x) (valH Y rf cap x pre (qPrP Y x i) (qRdP Y x i) (qJP Y x i))).getD
    (qBP Y x i) false

/-- The honest prover on a query word. -/
noncomputable def HonQ (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (q : Word) : Bool :=
  honH Y rf cap (unpairB q).1 (unpairB (unpairB (unpairB q).2).2).2
    (unpairB (unpairB q).2).1.length

section honest

variable (Y : Sys) {rf : Word × Word → Bool}
  (hR : ComputableInPolyTime encodePair Computability.encodeBool rf)

include hR

theorem bGoodH {x : α → Word} {cap a : α → ℕ} (hx : W e x) (hcap : N e cap) (ha : N e a) :
    B e (fun y => goodH Y rf (cap y) (x y) (a y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have ha' : N (extended e) (fun z : ℕ × α => a z.2) := wLift ha
  have b1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact wForall (n := fun y => min (2 ^ s1 Y (x y)) (cap y))
    (f := fun b y => rf (x y, binW (s1 Y (x y)) (a y) ++ binW (s1 Y (x y)) b))
    (nCapPow (nK 2) (qS1 Y hx) hcap)
    (bRel hR hx' (wApp (wBin (qS1 Y hx') ha') (wBin (qS1 Y hx') b1)))

theorem bY1bit {x : α → Word} {cap i : α → ℕ} (hx : W e x) (hcap : N e cap) (hi : N e i) :
    B e (fun y => y1bitH Y rf (cap y) (x y) (i y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hcap' : N (extended e) (fun z : ℕ × α => cap z.2) := wLift hcap
  have hi' : N (extended e) (fun z : ℕ × α => i z.2) := wLift hi
  have a1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  have hx2 : W (extended (extended e)) (fun w : ℕ × ℕ × α => x w.2.2) := wLift hx'
  have hcap2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => cap w.2.2) := wLift hcap'
  have a2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.1) := wIndex
  exact wExists (n := fun y => min (2 ^ s1 Y (x y)) (cap y))
    (f := fun a y => (goodH Y rf (cap y) (x y) a &&
      (List.range a).all (fun a' => !goodH Y rf (cap y) (x y) a')) &&
      (binW (s1 Y (x y)) a).getD (i y) false)
    (nCapPow (nK 2) (qS1 Y hx) hcap)
    (bAnd (bAnd (bGoodH Y hR hx' hcap' a1)
      (wForall (n := fun z : ℕ × α => z.1)
        (f := fun a' z => !goodH Y rf (cap z.2) (x z.2) a') a1
        (bNot (bGoodH Y hR hx2 hcap2 a2))))
      (bGet (wBin (qS1 Y hx') a1) hi'))

theorem wY1H {x : α → Word} {cap : α → ℕ} (hx : W e x) (hcap : N e cap) :
    W e (fun y => y1H Y rf (cap y) (x y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hcap' : N (extended e) (fun z : ℕ × α => cap z.2) := wLift hcap
  have i1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact bMap (n := fun y => s1 Y (x y)) (f := fun i y => y1bitH Y rf (cap y) (x y) i)
    (qS1 Y hx) (bY1bit Y hR hx' hcap' i1)

omit hR in
theorem lPtH {x pre : α → Word} {rd j a : α → ℕ} (hx : W e x) (hpre : W e pre)
    (hrd : N e rd) (hj : N e j) (ha : N e a) :
    L e un (fun y => ptH Y (x y) (pre y) (rd y) (j y) (a y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hpre' : W (extended e) (fun z : ℕ × α => pre z.2) := wLift hpre
  have hrd' : N (extended e) (fun z : ℕ × α => rd z.2) := wLift hrd
  have hj' : N (extended e) (fun z : ℕ × α => j z.2) := wLift hj
  have ha' : N (extended e) (fun z : ℕ × α => a z.2) := wLift ha
  have v1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact lRange (v := un) (n := fun y => mP Y (x y))
    (f := fun v y => if v < rd y then num (((pre y).drop (v * kbP Y (x y))).take (kbP Y (x y)))
      else if v = rd y then j y else a y / 2 ^ (v - rd y - 1) % 2) (qM Y hx)
    (nIf (nLt v1 hrd') (nNumK (qKb Y hx') (qK2 Y hx') (wDrop (nMul v1 (qKb Y hx')) hpre'))
      (nIf (nEq v1 hrd') hj' (nMod (nDivPow ha' (nK 2) (nSub (nSub v1 hrd') (nK 1))) (nK 2))))

theorem nValH {x pre : α → Word} {cap p rd j : α → ℕ} (hx : W e x) (hpre : W e pre)
    (hcap : N e cap) (hp : N e p) (hrd : N e rd) (hj : N e j) :
    N e (fun y => valH Y rf (cap y) (x y) (pre y) (p y) (rd y) (j y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hpre' : W (extended e) (fun z : ℕ × α => pre z.2) := wLift hpre
  have hcap' : N (extended e) (fun z : ℕ × α => cap z.2) := wLift hcap
  have hp' : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have hrd' : N (extended e) (fun z : ℕ × α => rd z.2) := wLift hrd
  have hj' : N (extended e) (fun z : ℕ × α => j z.2) := wLift hj
  have a1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact nMod (nSum (n := fun y => min (2 ^ (mP Y (x y) - rd y - 1)) (cap y))
    (f := fun a y => gNP Y (x y) (y1H Y rf (cap y) (x y)) (p y)
      (ptH Y (x y) (pre y) (rd y) (j y) a))
    (nCapPow (nK 2) (nSub (nSub (qM Y hx) hrd) (nK 1)) hcap)
    (nGNP Y hx' (wY1H Y hR hx' hcap') hp' (lPtH Y hx' hpre' hrd' hj' a1))) hp

theorem bHonH {x pre : α → Word} {cap i : α → ℕ} (hx : W e x) (hpre : W e pre)
    (hcap : N e cap) (hi : N e i) :
    B e (fun y => honH Y rf (cap y) (x y) (pre y) (i y)) :=
  bIf (nLt hi (qS1 Y hx)) (bY1bit Y hR hx hcap hi)
    (bGet (wBin (qKb Y hx) (nValH Y hR hx hpre hcap (nQPr Y hx hi) (nQRd Y hx hi)
      (nQJ Y hx hi))) (nQB Y hx hi))

theorem bHonQ {q : α → Word} {cap : α → ℕ} (hq : W e q) (hcap : N e cap) :
    B e (fun y => HonQ Y rf (cap y) (q y)) :=
  bHonH Y hR (wFst hq) (wSnd (wSnd (wSnd hq))) hcap (wLen (wFst (wSnd hq)))

/-- The honest prover's language is in EXP. -/
theorem hon_exp : ({q | HonQ Y rf (2 ^ q.length) q = true} : Language Bool) ∈ EXP := by
  have hB : B (id : Word → Word) (fun z => HonQ Y rf (hd z).length (dropN z)) :=
    bHonQ Y hR (wOne wId cpt_dropN) (wLen (wOne wId cpt_hd))
  have hpoly : ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun z : Word => HonQ Y rf (hd z).length (dropN z)) := by
    obtain ⟨g, ⟨m⟩, hm⟩ := hB
    have e (x : Word) : g x = [HonQ Y rf (hd x).length (dropN x)] := hm x
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    have := m.outputsFun x
    rw [e x] at this
    exact this
  obtain ⟨p, hp⟩ := PEqualNP.Library.Machines.time_of_polyTime hpoly
  obtain ⟨k, hk⟩ := PEqualNP.Library.Universal.expTime_bound p
  have h := PEqualNP.Library.Machines.comp_time (fun x : List Bool => x) (fun x : List Bool => x)
    Computability.encodeBool PEqualNP.Library.Machines.ExpPad.expPad
    (fun z : Word => HonQ Y rf (hd z).length (dropN z))
    (fun n : ℕ => 8 * 2 ^ n + 8 * n + 8) (fun n => p.eval n) (fun n => 2 ^ n + n + 1)
    PEqualNP.Library.Machines.ExpPad.expPad_time hp (fun _ _ hxy => eval_mono p hxy)
    (fun a => by
      show (PEqualNP.Library.Machines.ExpPad.expPad a).length ≤ _
      unfold PEqualNP.Library.Machines.ExpPad.expPad
      simp
      omega)
  refine ⟨k, fun q => HonQ Y rf (hd (PEqualNP.Library.Machines.ExpPad.expPad q)).length
    (dropN (PEqualNP.Library.Machines.ExpPad.expPad q)), fun q => ?_,
    PEqualNP.Library.Machines.time_mono h hk⟩
  dsimp only
  rw [hd_expPad', dropN_expPad', un_length]
  exact Iff.rfl

-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_32
end honest

/-! # The polynomial of an input and a first block; the count -/

theorem sum_const_map {ι : Type} (l : List ι) (f : ι → ℕ) (k : ℕ) (h : ∀ a ∈ l, f a = k) :
    (l.map f).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      h a List.mem_cons_self, List.length_cons]
    ring

noncomputable def gY (Y : Sys) (x y1 : Word) (p : ℕ) [Fact p.Prime] : MvPolynomial ℕ (ZMod p) :=
  gPoly (ZMod p) (parP Y x) Y.c (bnd Y.c + 1) x y1

theorem gY_deg (Y : Sys) (x y1 : Word) (p : ℕ) [Fact p.Prime] (hy : y1.length = s1 Y x)
    (v : ℕ) : (gY Y x y1 p).degreeOf v ≤ dP Y x := by
  refine (gPoly_deg _ _ _ _ _ _ v).trans (le_of_eq ?_)
  rw [sum_const_map _ _
    (1 + 9 * (bnd Y.c + 1) + 3 * Y.c.nstk * (bnd Y.c + 1) + (3 * Y.c.nstk + 1) * w2P Y x)]
  · simp only [instL, List.length_map, List.length_range, hy, parP, dP]
    ring
  · rintro ⟨tn, jn, u⟩ _
    rw [Schk_eq _ _ _ (w2P_pos Y x), SchkN_len]
    rfl

/-- The number of assignments that pass every check: zero exactly when no second block is
rejected. -/
noncomputable def NcP (Y : Sys) (x y1 : Word) : ℕ :=
  cnt (mP Y x) (fun l => Good (parP Y x) Y.c (bnd Y.c + 1) x y1 (sigOf l)) []

theorem NcP_iff (Y : Sys) (x y1 : Word) (hy : y1.length = s1 Y x) :
    NcP Y x y1 ≠ 0 ↔ ∃ y2 : Word, y2.length = s1 Y x ∧
      Y.c.outputsWithin (xsOf (pairB x (y1 ++ y2))) (2 ^ wtP Y x - 1) [1] := by
  refine count_iff (parP Y x) Y.c (bnd Y.c + 1) x y1 rfl (le_refl _) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) (w2P_pos Y x) ?_
  have h := Nat.lt_size_self (2 * x.length + 2 * s1 Y x + 2 ^ wtP Y x + 3)
  show 2 * x.length + y1.length + s1 Y x + 1 + 2 ^ wtP Y x + 1
    < 2 ^ Nat.size (2 * x.length + 2 * s1 Y x + 2 ^ wtP Y x + 3)
  refine lt_of_le_of_lt ?_ h
  rw [hy]
  generalize 2 ^ wtP Y x = A
  omega

theorem NcP_sum (Y : Sys) (x y1 : Word) (p : ℕ) [Fact p.Prime] :
    Sg (gY Y x y1 p) (mP Y x) [] = ((NcP Y x y1 : ℕ) : ZMod p) := gPoly_sum _ _ _ _ _ _

theorem NcP_le (Y : Sys) (x y1 : Word) : NcP Y x y1 ≤ 2 ^ mP Y x := cnt_le _ _ _

theorem cast_of_mod {p a b : ℕ} (h : a % p = b % p) : ((a : ℕ) : ZMod p) = (b : ZMod p) := by
  rw [← ZMod.natCast_mod a, h, ZMod.natCast_mod]

theorem mod_of_cast {p a b : ℕ} (h : ((a : ℕ) : ZMod p) = (b : ZMod p)) : a % p = b % p := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast] at this

/-- The challenges in the field. -/
def rhoC (Y : Sys) (x r : Word) (p : ℕ) : Fin (mP Y x) → ZMod p :=
  fun i => ((rhoN (kbP Y x) r i.1 : ℕ) : ZMod p)

theorem ptQ_cast (Y : Sys) (x r : Word) (p : ℕ) [Fact p.Prime] :
    (fun v => (((ptQ Y x r p).getD v 0 : ℕ) : ZMod p)) = ptF (List.ofFn (rhoC Y x r p)) := by
  funext v
  unfold ptQ ptF
  by_cases hv : v < mP Y x
  · rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getD_eq_getElem _ _ (by simp [hv])]
    simp [rhoC]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp

theorem ptQ_le (Y : Sys) (x r : Word) (p : ℕ) (hp : 0 < p) (v : ℕ) :
    (ptQ Y x r p).getD v 0 ≤ p := by
  unfold ptQ
  by_cases hv : v < mP Y x
  · rw [List.getD_eq_getElem _ _ (by simp [hv])]
    simp only [List.getElem_map, List.getElem_range]
    exact (Nat.mod_lt _ hp).le
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    exact Nat.zero_le _

theorem final_cast (Y : Sys) (x y1 r : Word) (p : ℕ) [Fact p.Prime] :
    ((gNP Y x y1 p (ptQ Y x r p) : ℕ) : ZMod p)
      = Sg (gY Y x y1 p) (mP Y x) (List.ofFn (rhoC Y x r p)) := by
  rw [Sg_full _ _ _ (List.length_ofFn), ← ptQ_cast]
  exact gN_cast p _ (ptQ_le Y x r p (Fact.out : p.Prime).pos) _ _ _

theorem final_count (m d p kb C : ℕ) (hm : 1 ≤ m) (h6 : 6 * m * d ≤ p)
    (hQ : 2 * m ≤ 2 ^ kb / p) (hC : C ≤ m * d * p ^ (m - 1)) :
    3 * (C * (2 ^ kb / p + 1) ^ m) ≤ 2 ^ (m * kb) := by
  have h1 := succ_pow_le (2 ^ kb / p) m hQ
  have h2 : p * (2 ^ kb / p) ≤ 2 ^ kb := Nat.mul_div_le _ _
  have h3 : p ^ m = p ^ (m - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  calc 3 * (C * (2 ^ kb / p + 1) ^ m)
      ≤ 3 * ((m * d * p ^ (m - 1)) * (2 * (2 ^ kb / p) ^ m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hC h1)
    _ = (6 * m * d) * (p ^ (m - 1) * (2 ^ kb / p) ^ m) := by ring
    _ ≤ p * (p ^ (m - 1) * (2 ^ kb / p) ^ m) := Nat.mul_le_mul_right _ h6
    _ = (p * (2 ^ kb / p)) ^ m := by rw [mul_pow, h3]; ring
    _ ≤ (2 ^ kb) ^ m := Nat.pow_le_pow_left h2 m
    _ = 2 ^ (m * kb) := by rw [← pow_mul, Nat.mul_comm]

/-! # Reading the index of a query, and the queries on a random string -/

theorem div_mod_radix (a b M : ℕ) (hb : b < M) : (a * M + b) / M = a ∧ (a * M + b) % M = b := by
  have hM : 0 < M := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem dec_idx (Y : Sys) (x : Word) (p rd j b i : ℕ) (hrd : rd < mP Y x)
    (hj : j < dP Y x + 1) (hb : b < kbP Y x) (hi : i = offP Y x p rd + j * kbP Y x + b) :
    qBP Y x i = b ∧ qJP Y x i = j ∧ qRdP Y x i = rd ∧ qPrP Y x i = p ∧ ¬ i < s1 Y x := by
  have e : i - s1 Y x = ((p * mP Y x + rd) * (dP Y x + 1) + j) * kbP Y x + b := by
    have : offP Y x p rd + j * kbP Y x + b
        = s1 Y x + (((p * mP Y x + rd) * (dP Y x + 1) + j) * kbP Y x + b) := by
      unfold offP; ring
    rw [hi, this, Nat.add_sub_cancel_left]
  have r1 := div_mod_radix ((p * mP Y x + rd) * (dP Y x + 1) + j) b (kbP Y x) hb
  have r2 := div_mod_radix (p * mP Y x + rd) j (dP Y x + 1) hj
  have r3 := div_mod_radix p rd (mP Y x) hrd
  unfold qBP qJP qRdP qPrP
  rw [e, r1.1, r1.2, r2.1, r2.2, r3.1, r3.2]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [hi]
  unfold offP
  omega

theorem Qfun_rep (Y : Sys) (x r : Word) (i : ℕ) :
    Qfun Y (x, List.replicate i true ++ false :: r) = encQ Y x i (preQ Y x r i) := by
  unfold Qfun
  simp only [hd_rep, dropN_rep, un_length]

theorem preQ_big (Y : Sys) (x r : Word) (p rd j b i : ℕ) (hrd : rd < mP Y x)
    (hj : j < dP Y x + 1) (hb : b < kbP Y x) (hi : i = offP Y x p rd + j * kbP Y x + b) :
    preQ Y x r i
      = ((List.range rd).map (fun l => rhoN (kbP Y x) r l % p)).flatMap (binW (kbP Y x)) := by
  obtain ⟨_, _, h3, h4, h5⟩ := dec_idx Y x p rd j b i hrd hj hb hi
  unfold preQ
  rw [ifn _ _ h5, h3, h4, List.flatMap_map]

/-! # Soundness -/

theorem mP_pos (Y : Sys) (x : Word) : 0 < mP Y x := by
  unfold mP
  positivity

theorem off_le (Y : Sys) (x : Word) (p rd j : ℕ) (hrd : rd < mP Y x) (hj : j < dP Y x + 1)
    (hp : p < uP Y x) :
    offP Y x p rd + j * kbP Y x + kbP Y x
      ≤ s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x := by
  have h : (p * mP Y x + rd) * (dP Y x + 1) + (j + 1) ≤ uP Y x * mP Y x * (dP Y x + 1) :=
    calc (p * mP Y x + rd) * (dP Y x + 1) + (j + 1)
        ≤ (p * mP Y x + rd) * (dP Y x + 1) + (dP Y x + 1) := Nat.add_le_add_left hj _
      _ = (p * mP Y x + (rd + 1)) * (dP Y x + 1) := by ring
      _ ≤ (p * mP Y x + mP Y x) * (dP Y x + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left hrd _)
      _ = ((p + 1) * mP Y x) * (dP Y x + 1) := by ring
      _ ≤ (uP Y x * mP Y x) * (dP Y x + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
  calc offP Y x p rd + j * kbP Y x + kbP Y x
      = s1 Y x + ((p * mP Y x + rd) * (dP Y x + 1) + (j + 1)) * kbP Y x := by
        unfold offP; ring
    _ ≤ s1 Y x + (uP Y x * mP Y x * (dP Y x + 1)) * kbP Y x :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

open Classical in
/-- The value a prover gives at index `j` of round `rd` for the prime `p`, as a function of
the challenges it is shown. -/
noncomputable def valA (Y : Sys) (A : Language Bool) (x : Word) (p rd : ℕ) (prl : List ℕ)
    (j : ℕ) : ℕ :=
  num ((List.range (kbP Y x)).map (fun b => decide
    (encQ Y x (offP Y x p rd + j * kbP Y x + b) (prl.flatMap (binW (kbP Y x))) ∈ A)))

open Classical in
/-- The first block a prover gives. -/
noncomputable def y1A (Y : Sys) (A : Language Bool) (x : Word) : Word :=
  (List.range (s1 Y x)).map (fun i => decide (encQ Y x i [] ∈ A))

theorem y1A_len (Y : Sys) (A : Language Bool) (x : Word) : (y1A Y A x).length = s1 Y x := by
  unfold y1A; simp

theorem vals_ans (Y : Sys) (A : Language Bool) (x r : Word) (qq p rd j : ℕ)
    (hrd : rd < mP Y x) (hj : j < dP Y x + 1) (hp : p < uP Y x)
    (hqq : s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x ≤ qq) :
    (valsP Y x (answers A (Qfun Y) x r qq) p rd).getD j 0
      = valA Y A x p rd ((List.range rd).map (fun l => rhoN (kbP Y x) r l % p)) j := by
  unfold valsP
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  unfold answers valA
  rw [block_map _ qq _ _ ((off_le Y x p rd j hrd hj hp).trans hqq)]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [Qfun_rep, preQ_big Y x r p rd j b _ hrd hj (List.mem_range.mp hb) rfl]

open Classical in
theorem take_ans (Y : Sys) (A : Language Bool) (x r : Word) (qq : ℕ) (hqq : s1 Y x ≤ qq) :
    (answers A (Qfun Y) x r qq).take (s1 Y x) = y1A Y A x := by
  unfold answers y1A
  have h := block_map (fun i => decide
    (Qfun Y (x, List.replicate i true ++ false :: r) ∈ A)) qq 0 (s1 Y x) (by omega)
  rw [List.drop_zero] at h
  rw [h]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [Nat.zero_add, Qfun_rep]
  unfold preQ
  rw [ifp _ _ hi']

theorem cast_injOn (p d : ℕ) (hd : d < p) :
    Set.InjOn (fun l : ℕ => (l : ZMod p)) (Finset.range (d + 1) : Finset ℕ) := by
  intro a ha b hb h
  have ha' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
  have := mod_of_cast h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

open Polynomial in
theorem interp_deg (p d : ℕ) [Fact p.Prime] (hd : d < p) (vals : ℕ → ZMod p) :
    (Lagrange.interpolate (Finset.range (d + 1)) (fun l : ℕ => (l : ZMod p)) vals).natDegree
      ≤ d := by
  have h := Lagrange.degree_interpolate_lt (r := vals) (cast_injOn p d hd)
  rw [Finset.card_range] at h
  by_cases h0 : Lagrange.interpolate (Finset.range (d + 1)) (fun l : ℕ => (l : ZMod p)) vals = 0
  · rw [h0]; simp
  · exact Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr h)

/-- The strategy of a prover for the prime `p`. -/
noncomputable def stratA (Y : Sys) (A : Language Bool) (x : Word) (p : ℕ) [Fact p.Prime]
    (pre : List (ZMod p)) : Polynomial (ZMod p) :=
  Lagrange.interpolate (Finset.range (dP Y x + 1)) (fun l : ℕ => (l : ZMod p))
    (fun j => ((valA Y A x p pre.length (pre.map ZMod.val) j : ℕ) : ZMod p))

theorem take_rho (Y : Sys) (x r : Word) (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i ≤ mP Y x) :
    ((List.ofFn (rhoC Y x r p)).take i).map ZMod.val
      = (List.range i).map (fun l => rhoN (kbP Y x) r l % p) := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp [rhoC, ZMod.val_natCast]

/-- From an accepting run of the verifier: the transcript for the prime `p` is accepted in
the sense of the sum-check soundness theorem. -/
theorem acc_of_Vf (Y : Sys) (A : Language Bool) (x r : Word) (qq p : ℕ) [Fact p.Prime]
    (hpU : p < uP Y x) (hb0 : b0P Y x ≤ p)
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_33
    (hqq : s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x ≤ qq)
    (hV : Vf Y x r (answers A (Qfun Y) x r qq) = true) :
    acc (Sg (gY Y x (y1A Y A x) p) (mP Y x)) (Φg (mP Y x)) (fun _ => dP Y x)
      (stratA Y A x p) [] 0 (List.ofFn (rhoC Y x r p)) := by
  have hpr : p.Prime := Fact.out
  have hdp : dP Y x < p := by
    have h1 : dP Y x ≤ mP Y x * dP Y x := Nat.le_mul_of_pos_left _ (mP_pos Y x)
    unfold b0P at hb0
    have h2 : 6 * mP Y x * dP Y x = 6 * (mP Y x * dP Y x) := by ring
    omega
  unfold Vf at hV
  have hp1 := (List.all_eq_true.mp hV) p (List.mem_range.mpr hpU)
  rw [(primeB_iff p).mpr hpr, decide_eq_true hb0] at hp1
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hp1
  obtain ⟨hrounds, hfinal⟩ := hp1
  have hs1 : s1 Y x ≤ qq := (Nat.le_add_right _ _).trans hqq
  have hlen : (List.ofFn (rhoC Y x r p)).length = mP Y x := List.length_ofFn
  -- the interpolation the verifier computes is the strategy
  have lag : ∀ (i : ℕ), i < mP Y x → ∀ t : ℕ,
      ((lagN p (dP Y x) (fun j => (valsP Y x (answers A (Qfun Y) x r qq) p i).getD j 0) t : ℕ)
        : ZMod p) = (stratA Y A x p ((List.ofFn (rhoC Y x r p)).take i)).eval (t : ZMod p) := by
    intro i hi t
    have hint : Lagrange.interpolate (Finset.range (dP Y x + 1)) (fun l : ℕ => (l : ZMod p))
        (fun j => (((valsP Y x (answers A (Qfun Y) x r qq) p i).getD j 0 : ℕ) : ZMod p))
        = stratA Y A x p ((List.ofFn (rhoC Y x r p)).take i) := by
      unfold stratA
      apply Lagrange.interpolate_eq_of_values_eq_on
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [vals_ans Y A x r qq p i j hi hj' hpU hqq, take_rho Y x r p i hi.le, List.length_take,
        hlen, min_eq_left hi.le]
    rw [lagN_cast p (dP Y x) hdp, hint]
  have key := acc_of_local (Sg (gY Y x (y1A Y A x) p) (mP Y x)) (Φg (mP Y x)) (fun _ => dP Y x)
    (stratA Y A x p) (List.ofFn (rhoC Y x r p))
    (fun i => ((claimP Y x r (answers A (Qfun Y) x r qq) p i : ℕ) : ZMod p))
    (fun i hi => by
      rw [hlen] at hi
      refine ⟨interp_deg p (dP Y x) hdp _, ?_, ?_⟩
      · have hr := of_decide_eq_true (List.all_eq_true.mp hrounds i (List.mem_range.mpr hi))
        have hc := cast_of_mod hr
        rw [Nat.cast_add, lag i hi 0, lag i hi 1, Nat.cast_zero, Nat.cast_one] at hc
        unfold Φg
        rw [ifp _ _ (by rw [List.length_take, hlen]; omega)]
        exact hc
      · unfold claimP
        rw [ifn _ _ (Nat.succ_ne_zero i), Nat.add_sub_cancel, lag i hi, ZMod.natCast_mod,
          List.getElem_ofFn]
        rfl)
    (by
      rw [hlen]
      have hf := cast_of_mod (of_decide_eq_true hfinal)
      rw [hf, take_ans Y A x r qq hs1]
      exact final_cast Y x _ r p)
  have h0 : ((claimP Y x r (answers A (Qfun Y) x r qq) p 0 : ℕ) : ZMod p) = 0 := by
    unfold claimP
    simp
  rw [h0] at key
  exact key

open Classical in
/-- Soundness as a count: if the prover's first block leaves a rejected second block, at
most a third of the random strings are accepted. -/
theorem sound_count (Y : Sys) (A : Language Bool) (x : Word) (qq : ℕ)
    (hfit : mP Y x * kbP Y x ≤ qq)
    (hqq : s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x ≤ qq)
    (hbad : NcP Y x (y1A Y A x) ≠ 0) (S : Finset (Fin qq → Bool))
    (hS : ∀ r ∈ S, Vf Y x (List.ofFn r) (answers A (Qfun Y) x (List.ofFn r) qq) = true) :
    3 * S.card ≤ 2 ^ qq := by
  obtain ⟨p, hpP, hmiss⟩ := prime_misses (NcP Y x (y1A Y A x)) (mP Y x) hbad (NcP_le _ _ _)
    ((Finset.range (2 * (mP Y x + b0P Y x + 2) ^ 2 + 1)).filter
      (fun p => p.Prime ∧ b0P Y x ≤ p))
    (fun p hp => (Finset.mem_filter.mp hp).2.1) (primes_in_range (mP Y x) (b0P Y x))
  obtain ⟨hpU, hpr, hb0⟩ := Finset.mem_filter.mp hpP
  have hpU' : p < uP Y x := Finset.mem_range.mp hpU
  have : Fact p.Prime := ⟨hpr⟩
  have : NeZero p := ⟨hpr.ne_zero⟩
  have hc : (0 : ZMod p) ≠ Sg (gY Y x (y1A Y A x) p) (mP Y x) [] := by
    rw [NcP_sum]
    intro h
    apply hmiss
    have := mod_of_cast (p := p) (a := NcP Y x (y1A Y A x)) (b := 0)
      (by rw [Nat.cast_zero]; exact h.symm)
    rw [Nat.zero_mod] at this
    exact Nat.dvd_of_mod_eq_zero this
  have hcard := sumcheck_sound (gY Y x (y1A Y A x) p) (mP Y x) (dP Y x)
    (fun i _ => gY_deg Y x _ p (y1A_len Y A x) i) (stratA Y A x p) 0 hc
  rw [ZMod.card] at hcard
  have hsamp := sample_bound qq (mP Y x) (kbP Y x) p hfit
    (Finset.univ.filter (fun ρ : Fin (mP Y x) → ZMod p =>
      acc (Sg (gY Y x (y1A Y A x) p) (mP Y x)) (Φg (mP Y x)) (fun _ => dP Y x)
        (stratA Y A x p) [] 0 (List.ofFn ρ))) S
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      acc_of_Vf Y A x (List.ofFn r) qq p hpU' hb0 hqq (hS r hr)⟩)
  have h6 : 6 * mP Y x * dP Y x ≤ p := by unfold b0P at hb0; omega
  have hQ : 2 * mP Y x ≤ 2 ^ kbP Y x / p := by
    rw [Nat.le_div_iff_mul_le hpr.pos]
    have h1 : 2 * mP Y x * uP Y x < 2 ^ kbP Y x := Nat.lt_size_self _
    have h2 : 2 * mP Y x * p ≤ 2 * mP Y x * uP Y x := Nat.mul_le_mul_left _ hpU'.le
    omega
  have hfin := final_count (mP Y x) (dP Y x) p (kbP Y x) _ (mP_pos Y x) h6 hQ hcard
  calc 3 * S.card ≤ 3 * (_ * (2 ^ kbP Y x / p + 1) ^ mP Y x * 2 ^ (qq - mP Y x * kbP Y x)) :=
        Nat.mul_le_mul_left _ hsamp
    _ = 3 * (_ * (2 ^ kbP Y x / p + 1) ^ mP Y x) * 2 ^ (qq - mP Y x * kbP Y x) := by ring
    _ ≤ 2 ^ (mP Y x * kbP Y x) * 2 ^ (qq - mP Y x * kbP Y x) := Nat.mul_le_mul_right _ hfin
    _ = 2 ^ qq := by rw [← pow_add]; congr 1; omega

/-! # Completeness -/

theorem dec_bool (b : Bool) [Decidable (b = true)] : decide (b = true) = b := by
  cases b <;> simp

theorem goodH_cap (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word) (a : ℕ)
    (h : 2 ^ s1 Y x ≤ cap) : goodH Y rf cap x a = goodH Y rf (2 ^ s1 Y x) x a := by
  unfold goodH
  rw [min_eq_left h, min_self]

theorem y1bitH_cap (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word) (i : ℕ)
    (h : 2 ^ s1 Y x ≤ cap) : y1bitH Y rf cap x i = y1bitH Y rf (2 ^ s1 Y x) x i := by
  unfold y1bitH
  rw [min_eq_left h, min_self]
  simp only [goodH_cap Y rf cap x _ h]

theorem y1H_cap (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word)
    (h : 2 ^ s1 Y x ≤ cap) : y1H Y rf cap x = y1H Y rf (2 ^ s1 Y x) x := by
  unfold y1H
  simp only [y1bitH_cap Y rf cap x _ h]

/-- The honest first block is a good one, when there is one. -/
theorem y1c_spec (Y : Sys) (rf : Word × Word → Bool) (x : Word)
    (hgood : ∃ y1 : Word, y1.length = s1 Y x ∧
      ∀ y2 : Word, y2.length = s1 Y x → rf (x, y1 ++ y2) = true) :
    (y1H Y rf (2 ^ s1 Y x) x).length = s1 Y x ∧
      ∀ y2 : Word, y2.length = s1 Y x → rf (x, y1H Y rf (2 ^ s1 Y x) x ++ y2) = true := by
  classical
  have hG : ∀ a, goodH Y rf (2 ^ s1 Y x) x a = true ↔
      ∀ y2 : Word, y2.length = s1 Y x → rf (x, binW (s1 Y x) a ++ y2) = true := by
    intro a
    unfold goodH
    rw [min_self, List.all_eq_true]
    constructor
    · intro h y2 hy2
      have h1 := h (num y2) (List.mem_range.mpr (by rw [← hy2]; exact num_lt y2))
      have e : binW (s1 Y x) (num y2) = y2 := by rw [← hy2]; exact binW_num y2
      rw [e] at h1
      exact h1
    · intro h b _
      exact h _ (binW_length _ _)
  obtain ⟨y1, hy1, hall⟩ := hgood
  have hex : ∃ a, a < 2 ^ s1 Y x ∧ goodH Y rf (2 ^ s1 Y x) x a = true :=
    ⟨num y1, by rw [← hy1]; exact num_lt y1, (hG _).mpr (by
      have e : binW (s1 Y x) (num y1) = y1 := by rw [← hy1]; exact binW_num y1
      rw [e]
      exact hall)⟩
  obtain ⟨a0, ha0, hmin⟩ : ∃ a0, (a0 < 2 ^ s1 Y x ∧ goodH Y rf (2 ^ s1 Y x) x a0 = true) ∧
      ∀ a, a < 2 ^ s1 Y x → goodH Y rf (2 ^ s1 Y x) x a = true → a0 ≤ a :=
    ⟨Nat.find hex, Nat.find_spec hex, fun a h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
  have hbit : ∀ i, y1bitH Y rf (2 ^ s1 Y x) x i = (binW (s1 Y x) a0).getD i false := by
    intro i
    unfold y1bitH
    rw [min_self, Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨a, ha, hP⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hP
      obtain ⟨⟨hg, hsm⟩, hb⟩ := hP
      have hle := hmin a (List.mem_range.mp ha) hg
      have hae : a = a0 := by
        by_contra hne
        have hlt : a0 < a := lt_of_le_of_ne hle (Ne.symm hne)
        have h2 := hsm a0 (List.mem_range.mpr hlt)
        rw [ha0.2] at h2
        simp at h2
      rw [← hae]
      exact hb
    · intro hb
      refine ⟨a0, List.mem_range.mpr ha0.1, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨ha0.2, fun a' ha' => ?_⟩, hb⟩
      have hlt := List.mem_range.mp ha'
      cases hc : goodH Y rf (2 ^ s1 Y x) x a' with
      | false => rfl
      | true => exact absurd (hmin a' (hlt.trans ha0.1) hc) (by omega)
  have hy : y1H Y rf (2 ^ s1 Y x) x = binW (s1 Y x) a0 := by
    unfold y1H
    apply List.ext_getElem
    · simp [binW_length]
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, hbit, List.getD_eq_getElem _ _ h2]
  rw [hy]
  exact ⟨binW_length _ _, (hG a0).mp ha0.2⟩

theorem HonQ_enc (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word) (i : ℕ) (pre : Word) :
    HonQ Y rf cap (encQ Y x i pre) = honH Y rf cap x pre i := by
  unfold HonQ encQ
  simp only [unpairB_pairB, un_length]

theorem encQ_len (Y : Sys) (x : Word) (i : ℕ) (pre : Word) :
    mP Y x + kbP Y x ≤ (encQ Y x i pre).length := by
  unfold encQ
  simp only [pairB_length, un_length]
  omega

/-- The honest prover as a language. -/
def honO (Y : Sys) (rf : Word × Word → Bool) : Language Bool :=
  {q | HonQ Y rf (2 ^ q.length) q = true}

open Classical in
theorem honO_dec (Y : Sys) (rf : Word × Word → Bool) (x : Word) (i : ℕ) (pre : Word) :
    decide (encQ Y x i pre ∈ honO Y rf)
      = honH Y rf (2 ^ (encQ Y x i pre).length) x pre i := by
  rw [← HonQ_enc]
  cases hb : HonQ Y rf (2 ^ (encQ Y x i pre).length) (encQ Y x i pre) with
  | true => exact decide_eq_true (show encQ Y x i pre ∈ honO Y rf from hb)
  | false =>
    exact decide_eq_false (show ¬ (encQ Y x i pre ∈ honO Y rf) from fun h => by
      have h' : HonQ Y rf (2 ^ (encQ Y x i pre).length) (encQ Y x i pre) = true := h
      rw [hb] at h'
      cases h')

theorem s1_le_m (Y : Sys) (x : Word) : s1 Y x ≤ mP Y x := Nat.le_add_right _ _

theorem cap_ok (Y : Sys) (x : Word) (i : ℕ) (pre : Word) :
    2 ^ mP Y x ≤ 2 ^ (encQ Y x i pre).length :=
  Nat.pow_le_pow_right (by norm_num) ((Nat.le_add_right _ _).trans (encQ_len Y x i pre))

theorem y1A_hon (Y : Sys) (rf : Word × Word → Bool) (x : Word) :
    y1A Y (honO Y rf) x = y1H Y rf (2 ^ s1 Y x) x := by
  unfold y1A y1H
  apply List.map_congr_left
  intro i hi
  rw [honO_dec]
  unfold honH
  rw [ifp _ _ (List.mem_range.mp hi), y1bitH_cap _ _ _ _ _
    ((Nat.pow_le_pow_right (by norm_num) (s1_le_m Y x)).trans (cap_ok Y x i []))]

/-- The honest value without the cap. -/
noncomputable def vHon (Y : Sys) (rf : Word × Word → Bool) (x pre : Word) (p rd j : ℕ) : ℕ :=
  ((List.range (2 ^ (mP Y x - rd - 1))).map
    (fun a => gNP Y x (y1H Y rf (2 ^ s1 Y x) x) p (ptH Y x pre rd j a))).sum % p

theorem valH_cap (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x pre : Word) (p rd j : ℕ)
    (h : 2 ^ mP Y x ≤ cap) : valH Y rf cap x pre p rd j = vHon Y rf x pre p rd j := by
  unfold valH vHon
  rw [min_eq_left ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans h),
    y1H_cap Y rf cap x ((Nat.pow_le_pow_right (by norm_num) (s1_le_m Y x)).trans h)]

open Classical in
theorem valA_hon (Y : Sys) (rf : Word × Word → Bool) (x : Word) (p rd j : ℕ) (prl : List ℕ)
    (hrd : rd < mP Y x) (hj : j < dP Y x + 1) (hp : 0 < p) (hpk : p ≤ 2 ^ kbP Y x) :
    valA Y (honO Y rf) x p rd prl j
      = vHon Y rf x (prl.flatMap (binW (kbP Y x))) p rd j := by
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_34
  unfold valA
  have hb : (List.range (kbP Y x)).map (fun b => decide
      (encQ Y x (offP Y x p rd + j * kbP Y x + b) (prl.flatMap (binW (kbP Y x))) ∈ honO Y rf))
      = binW (kbP Y x) (vHon Y rf x (prl.flatMap (binW (kbP Y x))) p rd j) := by
    apply List.ext_getElem
    · simp [binW_length]
    · intro b h1 h2
      have hb' : b < kbP Y x := by simpa using h1
      obtain ⟨e1, e2, e3, e4, e5⟩ := dec_idx Y x p rd j b _ hrd hj hb' rfl
      rw [List.getElem_map, List.getElem_range, honO_dec]
      unfold honH
      rw [ifn _ _ e5, e1, e2, e3, e4, valH_cap _ _ _ _ _ _ _ _ (cap_ok _ _ _ _),
        List.getD_eq_getElem _ _ h2]
  have hlt : vHon Y rf x (prl.flatMap (binW (kbP Y x))) p rd j < 2 ^ kbP Y x := by
    unfold vHon
    exact lt_of_lt_of_le (Nat.mod_lt _ hp) hpk
  rw [hb, num_binW _ _ hlt]

theorem ptH_hon (Y : Sys) (x : Word) (prl : List ℕ) (rd j a v : ℕ) (hlen : prl.length = rd)
    (hrd : rd < mP Y x) (hlt : ∀ u ∈ prl, u < 2 ^ kbP Y x) :
    (ptH Y x (prl.flatMap (binW (kbP Y x))) rd j a).getD v 0
      = if v < rd then prl.getD v 0 else if v = rd then j
        else if v < mP Y x then a / 2 ^ (v - rd - 1) % 2 else 0 := by
  unfold ptH
  by_cases hv : v < mP Y x
  · rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
    by_cases h1 : v < rd
    · have hm : prl.getD v 0 ∈ prl := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      rw [ifp _ _ h1, ifp _ _ h1, block_flat _ _ _ (by omega), num_binW _ _ (hlt _ hm)]
    · rw [ifn _ _ h1, ifn _ _ h1]
      by_cases h2 : v = rd
      · rw [ifp _ _ h2, ifp _ _ h2]
      · rw [ifn _ _ h2, ifn _ _ h2, ifp _ _ hv]
  · rw [List.getD_eq_default _ _ (by simp; omega), ifn _ _ (by omega), ifn _ _ (by omega),
      ifn _ _ hv]

/-- The honest value is the partial sum. -/
theorem vHon_cast (Y : Sys) (rf : Word × Word → Bool) (x r : Word) (p rd j : ℕ) [Fact p.Prime]
    (hrd : rd < mP Y x) (hj : j ≤ p) (hpk : p ≤ 2 ^ kbP Y x) :
    ((vHon Y rf x (((List.range rd).map (fun l => rhoN (kbP Y x) r l % p)).flatMap
        (binW (kbP Y x))) p rd j : ℕ) : ZMod p)
      = Sg (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
        ((List.ofFn (rhoC Y x r p)).take rd ++ [(j : ZMod p)]) := by
  have hpp : 0 < p := (Fact.out : p.Prime).pos
  have hlen : (List.ofFn (rhoC Y x r p)).length = mP Y x := List.length_ofFn
  have htl : ((List.ofFn (rhoC Y x r p)).take rd).length = rd := by
    rw [List.length_take, hlen, min_eq_left hrd.le]
  have hprl : ((List.range rd).map (fun l => rhoN (kbP Y x) r l % p)).length = rd := by simp
  have hprv : ∀ v, v < rd →
      ((List.range rd).map (fun l => rhoN (kbP Y x) r l % p)).getD v 0
        = rhoN (kbP Y x) r v % p := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
  have hpl : ∀ u ∈ (List.range rd).map (fun l => rhoN (kbP Y x) r l % p), u < 2 ^ kbP Y x := by
    intro u hu
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hu
    exact lt_of_lt_of_le (Nat.mod_lt _ hpp) hpk
  unfold vHon Sg
  rw [ZMod.natCast_mod, Nat.cast_list_sum, List.map_map, sum_range_list]
  have hk : mP Y x - ((List.ofFn (rhoC Y x r p)).take rd ++ [(j : ZMod p)]).length
      = mP Y x - rd - 1 := by
    rw [List.length_append, htl, List.length_singleton, Nat.sub_sub]
  rw [hk, sumB_range]
  apply Finset.sum_congr rfl
  intro a _
  rw [Function.comp_apply]
  unfold gval
  have hpt := fun v => ptH_hon Y x _ rd j a v hprl hrd hpl
  have hle : ∀ v, (ptH Y x (((List.range rd).map (fun l => rhoN (kbP Y x) r l % p)).flatMap
      (binW (kbP Y x))) rd j a).getD v 0 ≤ p := by
    intro v
    rw [hpt v]
    by_cases h1 : v < rd
    · rw [ifp _ _ h1, hprv v h1]
      exact (Nat.mod_lt _ hpp).le
    · rw [ifn _ _ h1]
      by_cases h2 : v = rd
      · rw [ifp _ _ h2]; exact hj
      · rw [ifn _ _ h2]
        by_cases h3 : v < mP Y x
        · rw [ifp _ _ h3]
          have := Nat.mod_lt (a / 2 ^ (v - rd - 1)) (by norm_num : 0 < 2)
          omega
        · rw [ifn _ _ h3]; exact Nat.zero_le _
  have hfun : (fun v => (((ptH Y x (((List.range rd).map
        (fun l => rhoN (kbP Y x) r l % p)).flatMap (binW (kbP Y x))) rd j a).getD v 0 : ℕ)
        : ZMod p))
      = ptF (((List.ofFn (rhoC Y x r p)).take rd ++ [(j : ZMod p)]
        ++ (rbits (mP Y x - rd - 1) a).map (fun b : ℕ => (b : ZMod p))).take (mP Y x)) := by
    funext v
    rw [hpt v, List.take_of_length_le (by
      rw [List.length_append, List.length_append, htl, List.length_singleton, List.length_map,
        rbits_length]
      omega)]
    unfold ptF
    rw [List.append_assoc]
    by_cases h1 : v < rd
    · rw [ifp _ _ h1, hprv v h1, List.getD_append _ _ _ _ (by rw [htl]; exact h1),
        List.getD_eq_getElem _ _ (by rw [htl]; exact h1), List.getElem_take, List.getElem_ofFn,
        ZMod.natCast_mod]
      rfl
    · rw [ifn _ _ h1, List.getD_append_right _ _ _ _ (by rw [htl]; omega), htl]
      by_cases h2 : v = rd
      · rw [ifp _ _ h2, h2, Nat.sub_self]
        rfl
      · rw [ifn _ _ h2]
        obtain ⟨w, hw⟩ : ∃ w, v - rd = w + 1 := ⟨v - rd - 1, by omega⟩
        rw [hw]
        show _ = ((rbits (mP Y x - rd - 1) a).map (fun b : ℕ => (b : ZMod p))).getD w 0
        have hw' : w = v - rd - 1 := by omega
        by_cases h3 : v < mP Y x
        · rw [ifp _ _ h3, List.getD_eq_getElem _ _ (by
            rw [List.length_map, rbits_length]; omega), List.getElem_map,
            ← List.getD_eq_getElem _ 0, rbits_getD _ _ _ (by omega), hw', Nat.add_sub_cancel]
        · rw [ifn _ _ h3, List.getD_eq_default _ _ (by
            rw [List.length_map, rbits_length]; omega), Nat.cast_zero]
  rw [← hfun]
  exact gN_cast p _ hle _ _ _

open Polynomial in
/-- Completeness: against the honest prover, the verifier accepts on every random string. -/
theorem complete_Vf (Y : Sys) (rf : Word × Word → Bool) (x r : Word) (qq : ℕ)
    (hqq : s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x ≤ qq)
    (hlen1 : (y1H Y rf (2 ^ s1 Y x) x).length = s1 Y x)
    (hN : NcP Y x (y1H Y rf (2 ^ s1 Y x) x) = 0) :
    Vf Y x r (answers (honO Y rf) (Qfun Y) x r qq) = true := by
  unfold Vf
  rw [List.all_eq_true]
  intro p hp
  have hpU := List.mem_range.mp hp
  by_cases hpb : (primeB p && decide (b0P Y x ≤ p)) = true
  swap
  · rw [Bool.not_eq_true] at hpb
    rw [hpb]
    rfl
  rw [hpb]
  simp only [Bool.not_true, Bool.false_or]
  rw [Bool.and_eq_true] at hpb
  have hpr : p.Prime := (primeB_iff p).mp hpb.1
  have hb0 : b0P Y x ≤ p := of_decide_eq_true hpb.2
  have : Fact p.Prime := ⟨hpr⟩
  have hdp : dP Y x < p := by
    have h1 : dP Y x ≤ mP Y x * dP Y x := Nat.le_mul_of_pos_left _ (mP_pos Y x)
    unfold b0P at hb0
    have h2 : 6 * mP Y x * dP Y x = 6 * (mP Y x * dP Y x) := by ring
    omega
  have hpk : p ≤ 2 ^ kbP Y x := by
    have h1 : 2 * mP Y x * uP Y x < 2 ^ kbP Y x := Nat.lt_size_self _
    have h2 : uP Y x ≤ 2 * mP Y x * uP Y x :=
      Nat.le_mul_of_pos_left _ (by have := mP_pos Y x; omega)
    omega
  have hs1 : s1 Y x ≤ qq := (Nat.le_add_right _ _).trans hqq
  have hlen : (List.ofFn (rhoC Y x r p)).length = mP Y x := List.length_ofFn
  have hy : (answers (honO Y rf) (Qfun Y) x r qq).take (s1 Y x) = y1H Y rf (2 ^ s1 Y x) x := by
    rw [take_ans Y _ x r qq hs1, y1A_hon]
  have hdeg : ∀ i, i < mP Y x → (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p).degreeOf i ≤ dP Y x :=
    fun i _ => gY_deg Y x _ p hlen1 i
  have hval : ∀ rd, rd < mP Y x → ∀ j, j < dP Y x + 1 →
      (((valsP Y x (answers (honO Y rf) (Qfun Y) x r qq) p rd).getD j 0 : ℕ) : ZMod p)
        = (hg (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
          ((List.ofFn (rhoC Y x r p)).take rd)).eval (j : ZMod p) := by
    intro rd hrd j hj
    rw [vals_ans Y _ x r qq p rd j hrd hj hpU hqq, valA_hon Y rf x p rd j _ hrd hj hpr.pos hpk,
      vHon_cast Y rf x r p rd j hrd (by omega) hpk, hg_eval]
  have lag : ∀ rd, rd < mP Y x → ∀ t : ℕ,
      ((lagN p (dP Y x) (fun j => (valsP Y x (answers (honO Y rf) (Qfun Y) x r qq) p rd).getD
        j 0) t : ℕ) : ZMod p)
        = (hg (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
          ((List.ofFn (rhoC Y x r p)).take rd)).eval (t : ZMod p) := by
    intro rd hrd t
    have hdl : (hg (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
        ((List.ofFn (rhoC Y x r p)).take rd)).degree
        < ((Finset.range (dP Y x + 1)).card : WithBot ℕ) := by
      rw [Finset.card_range]
      exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le (hg_deg _ _ _ hdeg _))
        (by exact_mod_cast Nat.lt_succ_self _)
    have hint : Lagrange.interpolate (Finset.range (dP Y x + 1)) (fun l : ℕ => (l : ZMod p))
        (fun j => (((valsP Y x (answers (honO Y rf) (Qfun Y) x r qq) p rd).getD j 0 : ℕ)
          : ZMod p))
        = hg (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
          ((List.ofFn (rhoC Y x r p)).take rd) := by
      rw [Lagrange.interpolate_eq_of_values_eq_on _ _
        (fun j hj => hval rd hrd j (Finset.mem_range.mp hj))]
      exact (Lagrange.eq_interpolate (cast_injOn p (dP Y x) hdp) hdl).symm
    rw [lagN_cast p (dP Y x) hdp, hint]
  have hcl : ∀ rd, rd ≤ mP Y x →
      ((claimP Y x r (answers (honO Y rf) (Qfun Y) x r qq) p rd : ℕ) : ZMod p)
        = Sg (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
          ((List.ofFn (rhoC Y x r p)).take rd) := by
    intro rd hrd
    rcases rd with _ | k
    · unfold claimP
      rw [ifp _ _ rfl, Nat.cast_zero, List.take_zero, NcP_sum, hN, Nat.cast_zero]
    · unfold claimP
      rw [ifn _ _ (Nat.succ_ne_zero k), Nat.add_sub_cancel, lag k (by omega), ZMod.natCast_mod,
        hg_eval, List.take_succ_eq_append_getElem (by rw [hlen]; omega), List.getElem_ofFn]
      rfl
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun rd hrd' => ?_, ?_⟩
  · have hrd := List.mem_range.mp hrd'
    unfold roundP
    apply decide_eq_true
    apply mod_of_cast
    rw [Nat.cast_add, lag rd hrd 0, lag rd hrd 1, Nat.cast_zero, Nat.cast_one, hcl rd hrd.le,
      ← hg_check (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
        ((List.ofFn (rhoC Y x r p)).take rd)]
    unfold Φg
    rw [ifp _ _ (by rw [List.length_take, hlen]; omega)]
  · unfold finalP
    apply decide_eq_true
    apply mod_of_cast
    rw [hcl _ le_rfl, hy, final_cast, List.take_of_length_le (by rw [hlen])]

/-! # Cut 3 -/

/-- Cut 3 (Shamir; Lund, Fortnow, Karloff, Nisan): a second-level language has a public-coin
proof system whose honest prover is in EXP. -/
theorem cut3 : ∀ L : Language Bool, Sigma2Form L → HasProtocol L := by
  rintro L ⟨R, pR, ⟨rf, hrf, hRc⟩, hL⟩
  -- a machine for the complement of the relation, on the words of pairs
  have hBc : B (id : Word → Word) (fun z => !rf ((unpairB z).1, (unpairB z).2)) :=
    bNot (bRel hRc (wFst wId) (wSnd wId))
  have hpoly : ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun z : Word => !rf ((unpairB z).1, (unpairB z).2)) := by
    obtain ⟨g, ⟨m⟩, hm⟩ := hBc
    have e (x : Word) : g x = [!rf ((unpairB x).1, (unpairB x).2)] := hm x
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    have := m.outputsFun x
    rw [e x] at this
    exact this
  obtain ⟨cM⟩ := hpoly
  obtain ⟨c, d, hc⟩ :=
    PEqualNP.Library.Universal.compileBool cM.tm cM.inputAlphabet cM.outputAlphabet
  have hrun : ∀ z : List Bool, ∃ n, n ≤ cM.time.eval z.length ∧
      c.outputsWithin (xsOf z) (d * n + d)
        [PEqualNP.Library.Universal.bitCode (!rf ((unpairB z).1, (unpairB z).2))] := by
    intro z
    obtain ⟨n, hn, hev⟩ : ∃ n, n ≤ cM.time.eval z.length ∧
        (flip bind (Turing.TM2.step cM.tm.m))^[n]
          (some (Turing.initList cM.tm (z.map cM.inputAlphabet.invFun))) =
        some (Turing.haltList cM.tm
          [cM.outputAlphabet.invFun (!rf ((unpairB z).1, (unpairB z).2))]) :=
      ⟨(cM.outputsFun z).steps, (cM.outputsFun z).steps_le_m, (cM.outputsFun z).evals_in_steps⟩
    exact ⟨n, hn, hc z _ n hev⟩
  let tT : Polynomial ℕ := Polynomial.C d * cM.time.comp
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * pR + Polynomial.C 1) + Polynomial.C d
  have htT (n : ℕ) : tT.eval n = d * cM.time.eval (2 * n + 2 * pR.eval n + 1) + d := by
    simp only [tT, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_35
      Polynomial.eval_comp, Polynomial.eval_X]
  let Y : Sys := ⟨pR, tT, c⟩
  -- the machine decides the complement within the clock
  have hcm : ∀ (x y1 y2 : Word), y1.length = s1 Y x → y2.length = s1 Y x →
      (c.outputsWithin (xsOf (pairB x (y1 ++ y2))) (2 ^ wtP Y x - 1) [1]
        ↔ rf (x, y1 ++ y2) = false) := by
    intro x y1 y2 h1 h2
    obtain ⟨n0, hn0, ho⟩ := hrun (pairB x (y1 ++ y2))
    rw [unpairB_pairB] at ho
    have hle : d * n0 + d ≤ 2 ^ wtP Y x - 1 := by
      have hlen : (pairB x (y1 ++ y2)).length = 2 * x.length + 2 * pR.eval x.length + 1 := by
        rw [pairB_length, List.length_append, h1, h2]
        show 2 * x.length + (pR.eval x.length + pR.eval x.length) + 1 = _
        omega
      rw [hlen] at hn0
      have h3 : d * n0 + d ≤ tT.eval x.length := by
        rw [htT]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left d hn0) d
      have h4 : tT.eval x.length + 1 < 2 ^ wtP Y x := Nat.lt_size_self _
      omega
    constructor
    · intro hw
      have h3 := PEqualNP.Library.Universal.Code.outputsWithin_mono c _
        (le_max_left (2 ^ wtP Y x - 1) (d * n0 + d)) _ hw
      have h4 := PEqualNP.Library.Universal.Code.outputsWithin_mono c _
        (le_max_right (2 ^ wtP Y x - 1) (d * n0 + d)) _ ho
      have heq : [1] = [PEqualNP.Library.Universal.bitCode (!rf (x, y1 ++ y2))] :=
        h3.2.symm.trans h4.2
      cases hb : rf (x, y1 ++ y2) with
      | false => rfl
      | true => rw [hb] at heq; simp [PEqualNP.Library.Universal.bitCode] at heq
    · intro hf
      rw [hf] at ho
      have := PEqualNP.Library.Universal.Code.outputsWithin_mono c _ hle _ ho
      simpa [PEqualNP.Library.Universal.bitCode] using this
  -- the number of random bits and of queries
  have hNQ : N (id : Word → Word) (fun x => s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x
      + mP Y x * kbP Y x) :=
    nAdd (nAdd (qS1 Y wId) (nMul (nMul (nMul (qU Y wId) (qM Y wId)) (nAdd (qD Y wId) (nK 1)))
      (qKb Y wId))) (nMul (qM Y wId) (qKb Y wId))
  obtain ⟨gq, hgq, egq⟩ := hNQ
  obtain ⟨qp, hqp⟩ := output_length_poly gq hgq
  have hq : ∀ x : Word, s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x
      + mP Y x * kbP Y x ≤ qp.eval x.length := by
    intro x
    have h1 := hqp x
    have h2 : gq x = un (s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x
      + mP Y x * kbP Y x) := egq x
    rw [h2, un_length] at h1
    exact h1
  have hQ : ComputableInPolyTime encodePair (fun x : List Bool => x) (Qfun Y) := by
    obtain ⟨g, hg, hcg⟩ := wQfun Y pFst pSnd
    have h := cpt_comp pairTime hg
    have e : (fun q : Word × Word => g (pairB q.1 q.2)) = Qfun Y := funext hcg
    rw [← e]
    exact h
  let χ : Word × Word → Bool := fun q =>
    Vf Y q.1 (q.2.take (qp.eval q.1.length)) (q.2.drop (qp.eval q.1.length))
  have hχ : B ePair χ :=
    bVf Y pFst (wTake (nPoly qp pFst) pSnd) (wDrop (nPoly qp pFst) pSnd)
  have hV0 : ∀ (x : Word) (A : Language Bool) (r : Fin (qp.eval x.length) → Bool),
      ((x, List.ofFn r ++ answers A (Qfun Y) x (List.ofFn r) (qp.eval x.length))
        ∈ ({q | χ q = true} : Set (Word × Word)))
      ↔ Vf Y x (List.ofFn r) (answers A (Qfun Y) x (List.ofFn r) (qp.eval x.length)) = true := by
    intro x A r
    show Vf Y x (List.take (qp.eval x.length) (List.ofFn r ++ _))
      (List.drop (qp.eval x.length) (List.ofFn r ++ _)) = true ↔ _
    rw [List.take_left' (by simp), List.drop_left' (by simp)]
  have hLx : ∀ x : Word, x ∈ L ↔ ∃ y1 : Word, y1.length = s1 Y x ∧
      ∀ y2 : Word, y2.length = s1 Y x → rf (x, y1 ++ y2) = true := by
    intro x
    rw [hL x, alt2]
    constructor
    · rintro ⟨y1, h1, h2⟩
      exact ⟨y1, h1, fun y2 hy2 => (hrf _).mp (h2 y2 hy2)⟩
    · rintro ⟨y1, h1, h2⟩
      exact ⟨y1, h1, fun y2 hy2 => (hrf _).mpr (h2 y2 hy2)⟩
  refine ⟨Qfun Y, {q | χ q = true}, qp, honO Y rf, hQ,
    relOfB _ χ (fun _ => Iff.rfl) hχ, hon_exp Y hRc, fun x => ⟨fun hx => ?_, fun hx A S hS => ?_⟩⟩
  · -- completeness
    obtain ⟨hlen1, hall⟩ := y1c_spec Y rf x ((hLx x).mp hx)
    have hN : NcP Y x (y1H Y rf (2 ^ s1 Y x) x) = 0 := by
      by_contra hne
      obtain ⟨y2, hy2, hout⟩ := (NcP_iff Y x _ hlen1).mp hne
      have h1 := (hcm x _ y2 hlen1 hy2).mp hout
      rw [hall y2 hy2] at h1
      cases h1
    refine ⟨Finset.univ, fun r _ => (hV0 x _ r).mpr
      (complete_Vf Y rf x (List.ofFn r) _ ((Nat.le_add_right _ _).trans (hq x)) hlen1 hN), ?_⟩
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  · -- soundness
    have hbad : NcP Y x (y1A Y A x) ≠ 0 := by
      rw [NcP_iff Y x _ (y1A_len Y A x)]
      by_contra hno
      apply hx
      rw [hLx x]
      refine ⟨y1A Y A x, y1A_len Y A x, fun y2 hy2 => ?_⟩
      cases hb : rf (x, y1A Y A x ++ y2) with
      | true => rfl
      | false =>
        exact absurd ⟨y2, hy2, (hcm x _ y2 (y1A_len Y A x) hy2).mpr hb⟩ hno
    exact sound_count Y A x _ ((Nat.le_add_left _ _).trans (hq x))
      ((Nat.le_add_right _ _).trans (hq x)) hbad S (fun r hr => (hV0 x A r).mp (hS r hr))

end proto

section cuts4

open PEqualNP.CircuitLowerBounds

/-- Cut 4 (the Merlin guess): with polynomial-size circuits for EXP, Merlin sends a circuit
code for the honest prover (padded to one query length) and Arthur runs the proof system
against it. -/
theorem cut4 : EXP ⊆ PPoly → ∀ L : Language Bool, HasProtocol L → InMA L := by
  rintro hE L ⟨Qf, V0, q, O, hQ, ⟨v0, hv0, hcv0⟩, hO, hprot⟩
  obtain ⟨sp, hsp⟩ := hE (exp_dropN O hO)
  have hQw : WordTime (fun s => Qf ((unpairB s).1, (unpairB s).2)) :=
    cpt_comp (cpt_pair cpt_unpairB1 cpt_unpairB2) hQ
  obtain ⟨qo, hqo⟩ := output_length_poly _ hQw
  have hql : ∀ u v : Word, (Qf (u, v)).length ≤ qo.eval (2 * u.length + v.length + 1) := by
    intro u v
    have := hqo (pairB u v)
    rw [unpairB_pairB, pairB_length] at this
    exact this
  let pNq : Polynomial ℕ := qo.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * q
    + Polynomial.C 2) + Polynomial.C 1
  let sp1 : Polynomial ℕ := sp.comp pNq
  let cp : Polynomial ℕ := sp1 * (Polynomial.C 4 * (pNq + sp1) + Polynomial.C 8)
    + Polynomial.C 2 * (pNq + sp1) + Polynomial.C 3
  let q' : Polynomial ℕ := Polynomial.C 2 * cp + Polynomial.C 1 + q
  have hpNq (n : ℕ) : pNq.eval n = qo.eval (2 * n + 2 * q.eval n + 2) + 1 := by
    simp only [pNq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp]
  have hcp (n : ℕ) : cp.eval n = cb (pNq.eval n) (sp.eval (pNq.eval n)) := by
    simp only [cp, sp1, cb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp]
  have hq' (n : ℕ) : q'.eval n = 2 * cp.eval n + 1 + q.eval n := by
    simp only [q', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  let chi : Word × Word → Bool := fun p =>
    v0 (p.1, (p.2.drop (q'.eval p.1.length)).take (q.eval p.1.length) ++
      (List.range (q.eval p.1.length)).map (fun i =>
        evq ((unpairB (p.2.take (q'.eval p.1.length))).1, padq (pNq.eval p.1.length)
          (Qf (p.1, un i ++ false :: (p.2.drop (q'.eval p.1.length)).take (q.eval p.1.length))))))
  have hchi : B ePair chi := by
    have hx : W ePair (fun p : Word × Word => p.1) := pFst
    have hb := nPoly q' hx
    have ha := nPoly q hx
    have hN := nPoly pNq hx
    have hcode := wFst (wTake hb pSnd)
    have hr := wTake ha (wDrop hb pSnd)
    have hq1 := wQf hQ (wLift hx) (wApp (wIndex (e := ePair))
      (wApp (wK (e := extended ePair) [false]) (wLift hr)))
    have hN' : N (extended ePair) (fun z : ℕ × (Word × Word) => pNq.eval z.2.1.length) :=
      wLift hN
    have hpad := wPadq hN' hq1
    have hans := bMap (n := fun p : Word × Word => q.eval p.1.length)
      (f := fun i p => evq ((unpairB (p.2.take (q'.eval p.1.length))).1, padq (pNq.eval p.1.length)
        (Qf (p.1, un i ++ false :: (p.2.drop (q'.eval p.1.length)).take (q.eval p.1.length)))))
      ha (wEq (bRel cpt_evq (wLift hcode) hpad) (fun _ => rfl))
    exact bRel hcv0 hx (wApp hr hans)
  refine ⟨{p | chi p = true}, q', relOfB _ chi (fun _ => Iff.rfl) hchi, fun x => ?_⟩
  have hab : q.eval x.length ≤ q'.eval x.length := by rw [hq']; omega
  -- what the verifier computes on a pair of blocks
  have key : ∀ (w r' : Fin (q'.eval x.length) → Bool),
      chi (x, List.ofFn w ++ List.ofFn r') = v0 (x, List.ofFn (preF hab r') ++
        answers ({z | evq ((unpairB (List.ofFn w)).1, padq (pNq.eval x.length) z) = true} :
          Language Bool) Qf x (List.ofFn (preF hab r')) (q.eval x.length)) := by
    intro w r'
    classical
    show v0 (x, ((List.ofFn w ++ List.ofFn r').drop (q'.eval x.length)).take (q.eval x.length) ++
      (List.range (q.eval x.length)).map (fun i =>
        evq ((unpairB ((List.ofFn w ++ List.ofFn r').take (q'.eval x.length))).1,
          padq (pNq.eval x.length) (Qf (x, un i ++ false ::
            ((List.ofFn w ++ List.ofFn r').drop (q'.eval x.length)).take (q.eval x.length)))))) = _
    rw [List.take_left' (List.length_ofFn), List.drop_left' (List.length_ofFn), ofFn_pre hab]
    unfold answers
    refine congrArg (fun l => v0 (x, List.ofFn (preF hab r') ++ l)) ?_
    apply List.map_congr_left
    intro i _
    cases hb : evq ((unpairB (List.ofFn w)).1, padq (pNq.eval x.length)
      (Qf (x, un i ++ false :: List.ofFn (preF hab r')))) with
    | false =>
      symm
      rw [decide_eq_false_iff_not]
      intro hm
      have hm' : evq ((unpairB (List.ofFn w)).1, padq (pNq.eval x.length)
          (Qf (x, List.replicate i true ++ false :: List.ofFn (preF hab r')))) = true := hm
      rw [hb] at hm'
      exact absurd hm' (by decide)
    | true =>
      symm
      rw [decide_eq_true_eq]
      exact hb
  obtain ⟨hcomp, hsound⟩ := hprot x
  constructor
  · intro hx
    obtain ⟨S, hS, hcard⟩ := hcomp hx
    obtain ⟨C, hfan, hsize, hdec⟩ := hsp (pNq.eval x.length)
    obtain ⟨c0, hc0, hev⟩ := code_exists C hfan (pNq.eval x.length) (sp.eval (pNq.eval x.length)) hsize
    have hc2 : 2 * c0.length + 1 ≤ q'.eval x.length := by rw [hq', hcp]; omega
    have hwl : (pairB c0 (List.replicate (q'.eval x.length - (2 * c0.length + 1)) false)).length
        = q'.eval x.length := by rw [pairB_length, List.length_replicate]; omega
    have how := ofFn_getD _ _ hwl
    refine ⟨fun i => (pairB c0 (List.replicate (q'.eval x.length - (2 * c0.length + 1)) false)).getD
      i.1 false, (S ×ˢ (Finset.univ : Finset (Fin (q'.eval x.length - q.eval x.length) → Bool))).image
        extF, ?_, ?_⟩
    · intro r' hr'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr'
      show chi (x, _ ++ List.ofFn (extF p)) = true
      rw [key, pre_ext, how, unpairB_pairB]
      have hacc := (hv0 _).mp (hS p.1 (Finset.mem_product.mp hp).1)
      have hans : answers ({z | evq (c0, padq (pNq.eval x.length) z) = true} : Language Bool) Qf x
          (List.ofFn p.1) (q.eval x.length)
          = answers O Qf x (List.ofFn p.1) (q.eval x.length) := by
        unfold answers
        apply List.map_congr_left
        intro i hi
        have hi' := List.mem_range.mp hi
        apply decide_eq_decide.mpr
        have hzl : (Qf (x, List.replicate i true ++ false :: List.ofFn p.1)).length + 1
            ≤ pNq.eval x.length := by
          have := hql x (List.replicate i true ++ false :: List.ofFn p.1)
          rw [List.length_append, List.length_replicate, List.length_cons, List.length_ofFn] at this
          have h2 := eval_mono qo (show 2 * x.length + (i + (q.eval x.length + 1)) + 1
            ≤ 2 * x.length + 2 * q.eval x.length + 2 by omega)
          rw [hpNq]
          omega
        have hlen := padq_length (pNq.eval x.length) _ hzl
        show evq (c0, padq (pNq.eval x.length) _) = true ↔ _
        rw [hev _ hlen, hdec _ hlen]
        show dropN (padq (pNq.eval x.length) _) ∈ O ↔ _
        rw [dropN_padq]
      rw [hans]
      exact hacc
    · rw [Finset.card_image_of_injective _ (ext_inj hab), Finset.card_product, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have e : 2 ^ q'.eval x.length
          = 2 ^ q.eval x.length * 2 ^ (q'.eval x.length - q.eval x.length) := by
        rw [← pow_add]; congr 1; omega
      rw [e]
      calc 2 * (2 ^ q.eval x.length * 2 ^ (q'.eval x.length - q.eval x.length))
          = 2 * 2 ^ q.eval x.length * 2 ^ (q'.eval x.length - q.eval x.length) := by ring
        _ ≤ 3 * S.card * 2 ^ (q'.eval x.length - q.eval x.length) := Nat.mul_le_mul_right _ hcard
        _ = 3 * (S.card * 2 ^ (q'.eval x.length - q.eval x.length)) := by ring
  · intro hx w S' hS'
    have h1 := hsound hx
      ({z | evq ((unpairB (List.ofFn w)).1, padq (pNq.eval x.length) z) = true} : Language Bool)
      (S'.image (preF hab)) (by
        intro r hr
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/CUT.lean · wm__gh_jkivilin_699c34d3_36
        obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
        have h2 : chi (x, List.ofFn w ++ List.ofFn r') = true := hS' r' hr'
        rw [key] at h2
        exact (hv0 _).mpr h2)
    have hc := card_pre_le hab S'
    have e : 2 ^ q'.eval x.length
        = 2 ^ q.eval x.length * 2 ^ (q'.eval x.length - q.eval x.length) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    calc 3 * S'.card ≤ 3 * ((S'.image (preF hab)).card * 2 ^ (q'.eval x.length - q.eval x.length)) :=
          Nat.mul_le_mul_left 3 hc
      _ = 3 * (S'.image (preF hab)).card * 2 ^ (q'.eval x.length - q.eval x.length) := by ring
      _ ≤ 2 ^ q.eval x.length * 2 ^ (q'.eval x.length - q.eval x.length) :=
          Nat.mul_le_mul_right _ h1

/-- The hub's statement 19f700f5b349, from the four cuts. -/
theorem target : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ (R : Set (List Bool × List Bool)) (k : ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R → ∀ L : Language Bool, L ∈ PEqualNP.Library.EXP → (∃ (V : Set (List Bool × List Bool)) (q : Polynomial ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair V ∧ ∀ x : List Bool, (x ∈ L → ∃ w : Fin (q.eval x.length) → Bool, ∃ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) ∧ 2 * 2 ^ q.eval x.length ≤ 3 * S.card) ∧ (x ∉ L → ∀ w : Fin (q.eval x.length) → Bool, ∀ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) → 3 * S.card ≤ 2 ^ q.eval x.length)) := by
  intro h _ _ _ L hL
  have hE : EXP ⊆ PPoly := cut1.trans h
  exact cut4 hE L (cut3 L (cut2 hE L hL))

end cuts4

end SP83

theorem hub_check_19f700f5b349 : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ (R : Set (List Bool × List Bool)) (k : ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R → ∀ L : Language Bool, L ∈ PEqualNP.Library.EXP → (∃ (V : Set (List Bool × List Bool)) (q : Polynomial ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair V ∧ ∀ x : List Bool, (x ∈ L → ∃ w : Fin (q.eval x.length) → Bool, ∃ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) ∧ 2 * 2 ^ q.eval x.length ≤ 3 * S.card) ∧ (x ∉ L → ∀ w : Fin (q.eval x.length) → Bool, ∀ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) → 3 * S.card ≤ 2 ^ q.eval x.length)) := SP83.target

#print axioms hub_check_19f700f5b349

-- End of exp-in-ma/CUT.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_699c34d3
