import Mathlib
import PEqualNP.Defs.Classes
import PEqualNP.Library.Machines.ExpPad
import PEqualNP.Library.Machines.ComposeTime
import PEqualNP.Outside.L_lib_25639

/-
  upward-padding/Pad.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_39e4b694.
-/

/-!
# Upward padding: if P = NP then NEXP ⊆ EXP

On the house classes (`Defs/Classes`): `NEXP` by verifiers with witnesses of length at most
`2^(n^k) + k`, `EXP` as `DTIME (2^(n^k) + k)`. The padded language is built with the Words
calculus of the merged `PEqualNP.Outside.L_lib_25639` (its membership in NP needs a capped
power of two, `nCapPow`); the decider pads with the merged exponential padding machine and
its explicit time bound, composed by `comp_time`.
-/

namespace SP75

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

/-! ## A capped power of two -/

/-- One doubling, cut at the length of the cap: on `pairB c u` it gives
`pairB c ((u ++ u).take c.length)`. -/
noncomputable def dstp (y : Word) : Word :=
  pairB (unpairB y).1 (((unpairB y).2 ++ (unpairB y).2).take (unpairB y).1.length)

theorem dstp_time : WordTime dstp := by
  have h : W (id : Word → Word) dstp :=
    wPair (wFst wId) (wTake (wLen (wFst wId)) (wApp (wSnd wId) (wSnd wId)))
  obtain ⟨g, hg, e⟩ := h
  exact cptE hg e

theorem dstp_pair (c : Word) (a : ℕ) :
    dstp (pairB c (un a)) = pairB c (un (min (2 * a) c.length)) := by
  unfold dstp
  rw [unpairB_pairB]
  congr 1
  simp only [un]
  rw [List.replicate_append_replicate, List.take_replicate]
  congr 1
  omega

theorem dstp_iter (c : Word) : ∀ (i a : ℕ), a ≤ c.length →
    dstp^[i] (pairB c (un a)) = pairB c (un (min (2 ^ i * a) c.length)) := by
  intro i
  induction i with
  | zero => intro a ha; simp [Nat.min_eq_left ha]
  | succ i ih =>
    intro a ha
    rw [Function.iterate_succ_apply, dstp_pair, ih _ (Nat.min_le_right _ _)]
    congr 2
    rcases Nat.le_total (2 * a) c.length with h | h
    · rw [Nat.min_eq_left h, pow_succ]
      congr 1
      ring
    · rw [Nat.min_eq_right h]
      have h1 : c.length ≤ 2 ^ i * c.length := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))
      have h2 : c.length ≤ 2 ^ (i + 1) * a := by
        rw [pow_succ]
        calc c.length ≤ 2 * a := h
          _ ≤ 2 ^ i * (2 * a) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))
          _ = 2 ^ i * 2 * a := by ring
      rw [Nat.min_eq_right h1, Nat.min_eq_right h2]

theorem capIter_time :
    WordTime (fun s => dstp^[((unpairB s).1).length] ((unpairB s).2)) := by
  refine cpt_iterMeasure dstp_time (fun y => (unpairB y).1.length + 1) 1 ?_ ?_ ?_
    cpt_unpairB1 cpt_unpairB2
  · intro y
    show (unpairB (dstp y)).1.length + 1 ≤ _
    unfold dstp
    rw [unpairB_pairB]
  · intro y
    have h := unpairB_length y
    unfold dstp
    rw [pairB_length, List.length_take, List.length_append]
    omega
  · intro y
    have h := unpairB_length y
    show (unpairB y).1.length + 1 ≤ _
    omega

variable {α : Type} {e : α → Word}

/-- `min (2^e) cap` for a positive cap, as a number of the calculus. -/
theorem nCapPow {ef cf : α → ℕ} (he : N e ef) (hc : N e cf) :
    N e (fun x => min (2 ^ ef x * min 1 (cf x)) (cf x)) := by
  have h := wSnd (wOne (wPair he (wPair hc (nMin (nK 1) hc))) capIter_time)
  refine wEq h (fun x => ?_)
  show (unpair (dstp^[((unpairB (pairB (un (ef x)) (pairB (un (cf x)) (un (min 1 (cf x)))))).1).length]
    ((unpairB (pairB (un (ef x)) (pairB (un (cf x)) (un (min 1 (cf x)))))).2))).2 = _
  rw [unpairB_pairB]
  simp only [un_length]
  have := dstp_iter (un (cf x)) (ef x) (min 1 (cf x)) (by simp)
  rw [this]
  show (unpairB (pairB _ _)).2 = _
  rw [unpairB_pairB]
  simp

/-! ## The padded language -/

open PEqualNP.Library.Machines.ExpPad in
theorem dropN_expPad (v : Word) : dropN (expPad v) = v := by
  unfold dropN expPad
  induction (2 ^ v.length) with
  | zero => simp
  | succ m ih => simp [List.replicate_succ]

/-- The input inside a padded word. -/
noncomputable def xz (z : Word) : Word := (unpairB (dropN z)).1

/-- The verifier of the padded language: the relation of `L` on the input inside, and the
witness no longer than `2^(n^k) + k`. -/
noncomputable def chiPad (r : Word × Word → Bool) (k : ℕ) (q : Word × Word) : Bool :=
  r (xz q.1, q.2) &&
    decide (q.2.length ≤ min (2 ^ ((xz q.1).length ^ k) * min 1 (q.2.length + 1))
      (q.2.length + 1) + k)

theorem chiPad_B {r : Word × Word → Bool}
    (hc : ComputableInPolyTime encodePair Computability.encodeBool r) (k : ℕ) :
    B ePair (chiPad r k) := by
  have hx : W ePair (fun q : Word × Word => xz q.1) := wFst (wOne pFst cpt_dropN)
  exact bAnd (bRel hc hx pSnd)
    (nLe (wLen pSnd) (nAdd (nCapPow (nPow (wLen hx) k) (nAdd (wLen pSnd) (nK 1))) (nK k)))

/-- The padding map: `2^m` ones, a separator, then the pair of the input and `n^k` ones, where
`m` is the length of that pair. -/
noncomputable def gpad (k : ℕ) (x : Word) : Word :=
  PEqualNP.Library.Machines.ExpPad.expPad (pairB x (un (x.length ^ k)))

theorem xz_gpad (k : ℕ) (x : Word) : xz (gpad k x) = x := by
  unfold xz gpad
  rw [dropN_expPad, unpairB_pairB]

theorem gpad_length (k : ℕ) (x : Word) :
    (gpad k x).length = 2 ^ (2 * x.length + x.length ^ k + 1) + 1 + (2 * x.length + x.length ^ k + 1) := by
  unfold gpad PEqualNP.Library.Machines.ExpPad.expPad
  simp [pairB_length]
  ring

theorem chiPad_gpad (r : Word × Word → Bool) (k : ℕ) (x w : Word) :
    chiPad r k (gpad k x, w) = true ↔ (r (x, w) = true ∧ w.length ≤ 2 ^ (x.length ^ k) + k) := by
-- github.com/jkivilin/pequalnp-related-findings · upward-padding/Pad.lean · wm__gh_jkivilin_39e4b694_1
  unfold chiPad
  simp only [xz_gpad, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right (fun _ => ?_)
  have h1 : min 1 (w.length + 1) = 1 := by omega
  rw [h1, mul_one]
  generalize 2 ^ (x.length ^ k) = P
  omega

/-- The padded language of a NEXP relation is in NP, and the padding map reduces to it. -/
theorem padded (L : Language Bool) (R : Set (List Bool × List Bool)) (k : ℕ)
    (hR : DecidableInPolyTime encodePair R)
    (hL : ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ (x, w) ∈ R) :
    ∃ L' : Language Bool, L' ∈ NP ∧ ∀ x, x ∈ L ↔ gpad k x ∈ L' := by
  obtain ⟨r, hr, hc⟩ := hR
  refine ⟨_, inNP (chiPad_B hc k) (Polynomial.X + Polynomial.C k), fun x => ?_⟩
  rw [hL x]
  show _ ↔ ∃ w : Word, w.length ≤ (Polynomial.X + Polynomial.C k).eval (gpad k x).length ∧
    chiPad r k (gpad k x, w) = true
  constructor
  · rintro ⟨w, hw, hm⟩
    refine ⟨w, ?_, (chiPad_gpad r k x w).mpr ⟨(hr _).mp hm, hw⟩⟩
    rw [gpad_length]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have : 2 ^ (x.length ^ k) ≤ 2 ^ (2 * x.length + x.length ^ k + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rintro ⟨w, _, hm⟩
    obtain ⟨h1, h2⟩ := (chiPad_gpad r k x w).mp hm
    exact ⟨w, h2, (hr _).mpr h1⟩

/-! ## Time bounds -/

theorem pre_time (k : ℕ) : WordTime (fun x : Word => pairB x (un (x.length ^ k))) := by
  have h : W (id : Word → Word) (fun x => pairB x (un (x.length ^ k))) :=
    wPair wId (nPow (wLen wId) k)
  obtain ⟨g, hg, e⟩ := h
  exact cptE hg e

theorem poly_bound (p : Polynomial ℕ) : ∃ A, ∀ m, p.eval m ≤ A * (m + 1) ^ A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, hA⟩ := hp
    obtain ⟨B, hB⟩ := hq
    refine ⟨A + B, fun m => ?_⟩
    have h1 : (m + 1) ^ A ≤ (m + 1) ^ (A + B) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (m + 1) ^ B ≤ (m + 1) ^ (A + B) := Nat.pow_le_pow_right (by omega) (by omega)
    have a1 := (hA m).trans (Nat.mul_le_mul_left A h1)
    have a2 := (hB m).trans (Nat.mul_le_mul_left B h2)
    rw [Polynomial.eval_add, Nat.add_mul]
    omega
  | monomial n a =>
    refine ⟨a + n, fun m => ?_⟩
    rw [Polynomial.eval_monomial]
    have h1 : m ^ n ≤ (m + 1) ^ n := Nat.pow_le_pow_left (by omega) n
    have h2 : (m + 1) ^ n ≤ (m + 1) ^ (a + n) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul (by omega) (h1.trans h2)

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

/-- The running time of the padded decider is below `2^(n^K) + K` for some `K`. -/
theorem total_bound (p1 q : Polynomial ℕ) (k : ℕ) : ∃ K, ∀ n : ℕ,
    (p1.eval n + (2 * (2 * n + n ^ k + 1) + 2)
        + (8 * 2 ^ (2 * n + n ^ k + 1) + 8 * (2 * n + n ^ k + 1) + 8))
      + (2 * (2 ^ (2 * n + n ^ k + 1) + 1 + (2 * n + n ^ k + 1)) + 2)
      + q.eval (2 ^ (2 * n + n ^ k + 1) + 1 + (2 * n + n ^ k + 1)) ≤ 2 ^ (n ^ K) + K := by
  obtain ⟨A1, hA1⟩ := poly_bound p1
  obtain ⟨A2, hA2⟩ := poly_bound q
  obtain ⟨K, hK⟩ := final_bound ((A1 + 36 + A2 * 4 ^ A2) + 3 * (A1 + A2 + 1)) (k + 1)
  refine ⟨K, fun n => le_trans ?_ (hK n)⟩
  generalize hl : 2 * n + n ^ k + 1 = l
  have hlE : l ≤ 2 ^ l := (Nat.lt_two_pow_self).le
  have hE1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hEP : 2 ^ l ≤ (2 ^ l) ^ (A1 + A2 + 1) := by
    calc 2 ^ l = (2 ^ l) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ l) ^ (A1 + A2 + 1) := Nat.pow_le_pow_right hE1 (by omega)
  have ha : p1.eval n ≤ A1 * (2 ^ l) ^ (A1 + A2 + 1) := by
    refine (hA1 n).trans (Nat.mul_le_mul_left A1 ?_)
    calc (n + 1) ^ A1 ≤ (2 ^ l) ^ A1 := Nat.pow_le_pow_left (by omega) A1
      _ ≤ (2 ^ l) ^ (A1 + A2 + 1) := Nat.pow_le_pow_right hE1 (by omega)
  have hb : q.eval (2 ^ l + 1 + l) ≤ A2 * 4 ^ A2 * (2 ^ l) ^ (A1 + A2 + 1) := by
    refine (hA2 _).trans ?_
    rw [mul_assoc]
    refine Nat.mul_le_mul_left A2 ?_
    calc (2 ^ l + 1 + l + 1) ^ A2 ≤ (4 * 2 ^ l) ^ A2 := Nat.pow_le_pow_left (by omega) A2
      _ = 4 ^ A2 * (2 ^ l) ^ A2 := mul_pow _ _ _
      _ ≤ 4 ^ A2 * (2 ^ l) ^ (A1 + A2 + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hE1 (by omega))
  have hsum : (p1.eval n + (2 * l + 2) + (8 * 2 ^ l + 8 * l + 8)) + (2 * (2 ^ l + 1 + l) + 2)
      + q.eval (2 ^ l + 1 + l) ≤ (A1 + 36 + A2 * 4 ^ A2) * (2 ^ l) ^ (A1 + A2 + 1) := by
    rw [Nat.add_mul, Nat.add_mul]
    generalize (2 ^ l) ^ (A1 + A2 + 1) = P at hEP ha hb ⊢
    generalize q.eval (2 ^ l + 1 + l) = Q at hb ⊢
    generalize A2 * 4 ^ A2 * P = cP at hb ⊢
    generalize A1 * P = aP at ha ⊢
    generalize 2 ^ l = E at hlE hE1 hEP ⊢
    omega
  refine hsum.trans ?_
  have hC : (A1 + 36 + A2 * 4 ^ A2) ≤ 2 ^ (A1 + 36 + A2 * 4 ^ A2) := (Nat.lt_two_pow_self).le
  have hl3 : l ≤ 3 * (n + 1) ^ (k + 1) := by
    have h1 : n + 1 ≤ (n + 1) ^ (k + 1) := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : n ^ k ≤ (n + 1) ^ (k + 1) :=
      le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have h1 : (A1 + 36 + A2 * 4 ^ A2) * (2 ^ l) ^ (A1 + A2 + 1)
      ≤ 2 ^ ((A1 + 36 + A2 * 4 ^ A2) + l * (A1 + A2 + 1)) := by
    have e : 2 ^ ((A1 + 36 + A2 * 4 ^ A2) + l * (A1 + A2 + 1))
        = 2 ^ (A1 + 36 + A2 * 4 ^ A2) * (2 ^ l) ^ (A1 + A2 + 1) := by
      rw [pow_add, pow_mul]
    rw [e]
    exact Nat.mul_le_mul_right _ hC
  refine h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hpos : 1 ≤ (n + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  calc (A1 + 36 + A2 * 4 ^ A2) + l * (A1 + A2 + 1)
      ≤ (A1 + 36 + A2 * 4 ^ A2) * (n + 1) ^ (k + 1)
        + 3 * (n + 1) ^ (k + 1) * (A1 + A2 + 1) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hpos) (Nat.mul_le_mul_right _ hl3)
    _ = ((A1 + 36 + A2 * 4 ^ A2) + 3 * (A1 + A2 + 1)) * (n + 1) ^ (k + 1) := by ring

/-- Upward padding: if P = NP then NEXP ⊆ EXP. -/
theorem nexp_sub_exp (hPNP : P = NP) : NEXP ⊆ EXP := by
  rintro L ⟨R, k, hR, hL⟩
  obtain ⟨L', hL'NP, hred⟩ := padded L R k hR hL
  rw [← hPNP] at hL'NP
  obtain ⟨h, hh, hc⟩ := hL'NP
  obtain ⟨q, hq⟩ := PEqualNP.Library.Machines.time_of_polyTime hc
  obtain ⟨p1, hp1⟩ := PEqualNP.Library.Machines.time_of_polyTime (pre_time k)
  have mono1 : Monotone (fun n : ℕ => 8 * 2 ^ n + 8 * n + 8) := by
    intro a b hab
    have : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
    show 8 * 2 ^ a + 8 * a + 8 ≤ 8 * 2 ^ b + 8 * b + 8
    omega
  have c1 := PEqualNP.Library.Machines.comp_time (fun x : List Bool => x) (fun x : List Bool => x)
    (fun x : List Bool => x) (fun x : Word => pairB x (un (x.length ^ k)))
    PEqualNP.Library.Machines.ExpPad.expPad (fun n => p1.eval n)
    (fun n : ℕ => 8 * 2 ^ n + 8 * n + 8) (fun n => 2 * n + n ^ k + 1) hp1
    PEqualNP.Library.Machines.ExpPad.expPad_time mono1
    (fun a => by
      show (pairB a (un (a.length ^ k))).length ≤ 2 * a.length + a.length ^ k + 1
      rw [pairB_length, un_length])
  have mono2 : Monotone (fun n : ℕ => q.eval n) := fun a b hab => by
    show q.eval a ≤ q.eval b
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i))
  have c2 := PEqualNP.Library.Machines.comp_time (fun x : List Bool => x) (fun x : List Bool => x)
    Computability.encodeBool (gpad k) h _ (fun n => q.eval n)
    (fun n => 2 ^ (2 * n + n ^ k + 1) + 1 + (2 * n + n ^ k + 1)) c1 hq mono2
    (fun a => by
      show (gpad k a).length ≤ _
      rw [gpad_length])
  obtain ⟨K, hK⟩ := total_bound p1 q k
  exact ⟨K, fun x => h (gpad k x), fun x => (hred x).trans (hh _),
    PEqualNP.Library.Machines.time_mono c2 (fun n => hK n)⟩

end SP75

#print axioms SP75.nexp_sub_exp

#print axioms SP75.nexp_sub_exp

-- End of upward-padding/Pad.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_39e4b694
