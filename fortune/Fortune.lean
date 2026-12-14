import Mathlib
import PEqualNP.Defs.Base
import PEqualNP.Outside.L_lib_25639
import PEqualNP.Outside.L_lib_896

/-
  fortune/Fortune.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_b670e97c.
-/

/-!
# Fortune 1979: a sparse coNP-hard set gives P = NP

On the house classes `P`, `NP` and Karp reductions of `Defs/Base`. For a language in NP the
prefixes of its witnesses form a tree; the complement of the prefix language reduces to the
sparse set, so the nodes that do not extend to a witness have few distinct images. Level by
level, one node is kept per image and at most `K` nodes in all; a node that extends to a
witness survives. The first part is a recipe for polynomial-time relations (as in ../ph-collapse/PolyRel.lean); the search is then written
in the Words calculus of the merged `PEqualNP.Outside.L_lib_25639`.
-/

namespace SP77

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

/-! ## The combinatorial core -/

/-- The two one-bit extensions of every node. -/
def children (l : List Word) : List Word := l.flatMap (fun u => [u ++ [false], u ++ [true]])

/-- No earlier position has the same image. -/
def firstB (im : List Word) (j : ℕ) : Bool :=
  (List.range j).all (fun i => !decide (im.getD i [] = im.getD j []))

/-- The nodes whose image occurs for the first time. -/
def dedup (im ch : List Word) : List Word :=
  (List.range ch.length).flatMap (fun j => if firstB im j then [ch.getD j []] else [])

theorem flat_ite (P : ℕ → Bool) (g : ℕ → Word) (l : List ℕ) :
    l.flatMap (fun j => if P j then [g j] else []) = (l.filter P).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases h : P a <;> simp

theorem dedup_eq (im ch : List Word) :
    dedup im ch = ((List.range ch.length).filter (firstB im)).map (fun j => ch.getD j []) :=
  flat_ite _ _ _

theorem dedup_mem (im ch : List Word) (u : Word) (h : u ∈ dedup im ch) : u ∈ ch := by
  rw [dedup_eq] at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have hj' : j < ch.length := List.mem_range.mp (List.mem_filter.mp hj).1
  rw [List.getD_eq_getElem _ _ hj']
  exact List.getElem_mem hj'

theorem first_ne (im : List Word) (a b : ℕ) (h : firstB im b = true) (hlt : a < b) :
    im.getD a [] ≠ im.getD b [] := by
  intro heq
  have := List.all_eq_true.mp h a (List.mem_range.mpr hlt)
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact this heq

theorem exists_first (im : List Word) (j : ℕ) :
    ∃ i, i ≤ j ∧ firstB im i = true ∧ im.getD i [] = im.getD j [] := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : firstB im j = true
    · exact ⟨j, Nat.le_refl j, h, rfl⟩
    · have hex : ∃ i, i < j ∧ im.getD i [] = im.getD j [] := by
        by_contra hc
        apply h
        unfold firstB
        rw [List.all_eq_true]
        intro i hi
        have hne : ¬ im.getD i [] = im.getD j [] := fun he => hc ⟨i, List.mem_range.mp hi, he⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact hne
      obtain ⟨i, hi, he⟩ := hex
      obtain ⟨i', hi', hf, he'⟩ := ih i hi
      exact ⟨i', by omega, hf, he'.trans he⟩

theorem img_get (img : Word → Word) (ch : List Word) (j : ℕ) (hj : j < ch.length) :
    img (ch.getD j []) = (ch.map img).getD j [] := by
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj),
    List.getElem_map]

theorem dedup_nodup (img : Word → Word) (ch : List Word) :
    ((dedup (ch.map img) ch).map img).Nodup := by
  rw [dedup_eq, List.map_map]
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro a ha b hb hab
  obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
  obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
  have ea := img_get img ch a (List.mem_range.mp ha1)
  have eb := img_get img ch b (List.mem_range.mp hb1)
  have hab' : (ch.map img).getD a [] = (ch.map img).getD b [] := by
    rw [← ea, ← eb]; exact hab
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd hab' (first_ne _ a b hb2 h)
  · exact h
  · exact absurd hab'.symm (first_ne _ b a ha2 h)

/-- Pruning keeps a node that extends to a witness: nodes that do not extend have their images
in a set of fewer than `K` words, and equal images mean equal answers. -/
theorem prune_keeps (img : Word → Word) (S : Set Word) (E : Word → Prop) (F : Finset Word)
    (K : ℕ) (hK : F.card < K) (ch : List Word)
    (hred : ∀ u ∈ ch, (img u ∈ S ↔ ¬ E u)) (hF : ∀ u ∈ ch, img u ∈ S → img u ∈ F)
    (hex : ∃ u ∈ ch, E u) : ∃ u ∈ (dedup (ch.map img) ch).take K, E u := by
  by_cases hlen : (dedup (ch.map img) ch).length ≤ K
  · rw [List.take_of_length_le hlen]
    obtain ⟨u, hu, hE⟩ := hex
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨i, hi, hf, he⟩ := exists_first (ch.map img) j
    have hi' : i < ch.length := by omega
    have hmem : ch.getD i [] ∈ dedup (ch.map img) ch := by
      rw [dedup_eq]
      exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi', hf⟩, rfl⟩
    refine ⟨_, hmem, ?_⟩
    have hch := dedup_mem _ _ _ hmem
    by_contra hn
    have h1 : img (ch.getD i []) ∈ S := (hred _ hch).mpr hn
    have h2 : img (ch.getD i []) = img ch[j] := by
      rw [img_get img ch i hi', he, ← img_get img ch j hj, List.getD_eq_getElem _ _ hj]
    rw [h2] at h1
    exact (hred _ hu).mp h1 hE
  · by_contra hno
    have hnd : (((dedup (ch.map img) ch).take K).map img).Nodup :=
      (dedup_nodup img ch).sublist ((List.take_sublist K _).map img)
    have hsub : (((dedup (ch.map img) ch).take K).map img).toFinset ⊆ F := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have hch := dedup_mem _ _ _ (List.mem_of_mem_take hu)
      exact hF u hch ((hred u hch).mpr (fun hE => hno ⟨u, hu, hE⟩))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_take] at hcard
    omega

/-- One level of the search: extend, keep one node per image, keep at most `K` nodes. -/
def stepL (img : Word → Word) (K : ℕ) (l : List Word) : List Word :=
  (dedup ((children l).map img) (children l)).take K

/-- The nodes kept at depth `i`. -/
def lev (img : Word → Word) (K : ℕ) (i : ℕ) : List Word := (stepL img K)^[i] [[]]

theorem lev_succ (img : Word → Word) (K i : ℕ) : lev img K (i + 1) = stepL img K (lev img K i) :=
  Function.iterate_succ_apply' _ _ _
-- github.com/jkivilin/pequalnp-related-findings · fortune/Fortune.lean · wm__gh_jkivilin_b670e97c_1

theorem children_mem (l : List Word) (c : Word) (h : c ∈ children l) :
    ∃ v ∈ l, c.length = v.length + 1 := by
  obtain ⟨v, hv, hc⟩ := List.mem_flatMap.mp h
  refine ⟨v, hv, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp

theorem step_mem (img : Word → Word) (K : ℕ) (l : List Word) (u : Word) (h : u ∈ stepL img K l) :
    u ∈ children l := dedup_mem _ _ _ (List.mem_of_mem_take h)

theorem lev_len (img : Word → Word) (K : ℕ) : ∀ i, ∀ u ∈ lev img K i, u.length = i := by
  intro i
  induction i with
  | zero =>
    intro u hu
    have : u = [] := List.mem_singleton.mp hu
    rw [this]; rfl
  | succ i ih =>
    intro u hu
    rw [lev_succ] at hu
    obtain ⟨v, hv, hl⟩ := children_mem _ _ (step_mem _ _ _ _ hu)
    rw [hl, ih v hv]

theorem lev_count (img : Word → Word) (K : ℕ) (hK : 1 ≤ K) (i : ℕ) : (lev img K i).length ≤ K := by
  cases i with
  | zero => exact hK
  | succ i => rw [lev_succ]; exact List.length_take_le _ _

/-- The pruned search finds a witness when there is one. -/
theorem core (r : Word × Word → Bool) (x : Word) (s : ℕ) (img : Word → Word) (S : Set Word)
    (F : Finset Word) (K : ℕ) (hK : F.card < K)
    (hred : ∀ u : Word, u.length ≤ s →
      (img u ∈ S ↔ ¬ ∃ z : Word, u.length + z.length ≤ s ∧ r (x, u ++ z) = true))
    (hF : ∀ u : Word, u.length ≤ s → img u ∈ S → img u ∈ F)
    (hw : ∃ w : Word, w.length ≤ s ∧ r (x, w) = true) :
    ∃ i, i ≤ s ∧ ∃ u ∈ lev img K i, r (x, u) = true := by
  by_contra hno
  have key : ∀ i, i ≤ s → ∃ u ∈ lev img K i,
      ∃ z : Word, u.length + z.length ≤ s ∧ r (x, u ++ z) = true := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨w, hw1, hw2⟩ := hw
      exact ⟨[], List.mem_singleton.mpr rfl, w, by simpa using hw1, by simpa using hw2⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, hu, z, hz, hr⟩ := ih (by omega)
      have hul := lev_len img K i u hu
      cases z with
      | nil =>
        rw [List.append_nil] at hr
        exact absurd ⟨i, by omega, u, hu, hr⟩ hno
      | cons b z' =>
        rw [List.length_cons] at hz
        have hc : u ++ [b] ∈ children (lev img K i) :=
          List.mem_flatMap.mpr ⟨u, hu, by cases b <;> simp⟩
        rw [lev_succ]
        refine prune_keeps img S _ F K hK (children (lev img K i)) ?_ ?_
          ⟨u ++ [b], hc, z', by rw [List.length_append]; simp; omega, by
            rw [List.append_assoc]; exact hr⟩
        · intro c hc'
          obtain ⟨v, hv, hl⟩ := children_mem _ _ hc'
          exact hred c (by rw [hl, lev_len img K i v hv]; omega)
        · intro c hc'
          obtain ⟨v, hv, hl⟩ := children_mem _ _ hc'
          exact hF c (by rw [hl, lev_len img K i v hv]; omega)
  obtain ⟨u, hu, z, hz, hr⟩ := key s (Nat.le_refl s)
  have hul := lev_len img K s u hu
  have : z = [] := List.length_eq_zero_iff.mp (by omega)
  rw [this, List.append_nil] at hr
  exact hno ⟨s, Nat.le_refl s, u, hu, hr⟩

/-! ## Lists in the calculus: removing repeated images, decoding, searching -/

theorem lDedup {im ch : α → List Word} (him : L e id im) (hch : L e id ch) :
    L e id (fun x => dedup (im x) (ch x)) := by
  have hi : W (extended (extended e)) (fun z : ℕ × ℕ × α => (im z.2.2).getD z.1 []) :=
    lGet (v := id) (l := fun z : ℕ × ℕ × α => im z.2.2) (wLift (wLift him)) wIndex []
  have hj : W (extended (extended e)) (fun z : ℕ × ℕ × α => (im z.2.2).getD z.2.1 []) :=
    lGet (v := id) (l := fun z : ℕ × ℕ × α => im z.2.2) (wLift (wLift him)) (wLift wIndex) []
  have hfirst : B (extended e) (fun y : ℕ × α => firstB (im y.2) y.1) :=
    wForall (n := fun y : ℕ × α => y.1)
      (f := fun i y => !decide ((im y.2).getD i [] = (im y.2).getD y.1 [])) wIndex
      (bNot (wSame hi hj))
  have hg : W (extended e) (fun y : ℕ × α => (ch y.2).getD y.1 []) :=
    lGet (v := id) (l := fun y : ℕ × α => ch y.2) (wLift hch) wIndex []
  have hitem : L (extended e) id
      (fun y : ℕ × α => if firstB (im y.2) y.1 then [(ch y.2).getD y.1 []] else []) := by
    refine wEq (wIf hfirst (lCons (v := id) (a := fun y : ℕ × α => (ch y.2).getD y.1 [])
      (l := fun _ => []) hg (wK [])) (wK [])) (fun y => ?_)
    show (if firstB (im y.2) y.1 = true then encList id [(ch y.2).getD y.1 []] else [])
      = encList id (if firstB (im y.2) y.1 = true then [(ch y.2).getD y.1 []] else [])
    cases firstB (im y.2) y.1 <;> rfl
  exact lJoinRange (v := id) (n := fun x => (ch x).length)
    (f := fun j x => if firstB (im x) j then [(ch x).getD j []] else []) (lLen hch) hitem

/-- The `i`-th tail of an encoded list. -/
noncomputable def tlI (i : ℕ) (w : Word) : Word := (fun t : Word => (unpairB t).2)^[i] w

/-- The list of the first `cnt.length` entries of an encoded list. -/
noncomputable def dec (cnt lv : Word) : List Word :=
  (List.range cnt.length).map (fun i => (unpairB (tlI i lv)).1)

theorem dec_enc (l : List Word) : dec (un l.length) (encList id l) = l := by
  unfold dec
  rw [un_length]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    unfold tlI
    rw [encDrop, List.drop_eq_getElem_cons h2, encCons, unpairB_pairB]
    rfl

theorem lDec {c w : α → Word} (hc : W e c) (hw : W e w) : L e id (fun x => dec (c x) (w x)) := by
  have htl : W (extended e) (fun y : ℕ × α => tlI y.1 (w y.2)) := by
    refine wEq (wTwo wIndex (wLift hw)
      (fun n s => (fun t : Word => (unpairB t).2)^[n.length] s)
      (fun hu hv => cpt_iter cpt_unpairB2 0
        (fun y => by have := unpairB_length y; omega) hu hv)) (fun y => ?_)
    simp only [un_length]
    rfl
  exact lRange (v := id) (n := fun x => (c x).length)
    (f := fun i x => (unpairB (tlI i (w x))).1) (wLen hc) (wFst htl)

theorem lAny {l : α → List Word} (hl : L e id l) {t : α → Word → Bool}
    (ht : ∀ i : ℕ × α → Word, W (extended e) i → B (extended e) (fun y => t y.2 (i y))) :
    B e (fun x => (l x).any (t x)) := by
  refine wEq (wExists (n := fun x => (l x).length) (f := fun j x => t x ((l x).getD j []))
    (lLen hl) (ht _ (lGet (v := id) (l := fun y : ℕ × α => l y.2) (wLift hl) wIndex []))) (fun x => ?_)
  show [(List.range (l x).length).any (fun j => t x ((l x).getD j []))] = [(l x).any (t x)]
  have h : (l x).any (t x)
      = ((List.range (l x).length).map (fun i => (l x).getD i [])).any (t x) := by
    rw [rangeGet]
  rw [h, List.any_map]
  rfl

theorem enc_len_le (c : ℕ) (l : List Word) (h : ∀ u ∈ l, u.length ≤ c) :
    (encList id l).length ≤ l.length * (2 * c + 1) := by
  induction l with
  | nil => simp [encList]
  | cons a l ih =>
    rw [encCons, pairB_length, List.length_cons, Nat.add_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    show 2 * a.length + (encList id l).length + 1 ≤ _
    omega

/-! ## The search as a polynomial-time function -/

/-- The state of the search: a budget in unary, the input, the number of nodes in unary, the
encoded list of nodes. -/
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

/-- The next level, read off a state. -/
noncomputable def nxt (f : Word → Word) (Kp : Polynomial ℕ) (y : Word) : List Word :=
  stepL (fun u => f (pairB (pn y) u)) (Kp.eval (pn y).length) (dec (pa y) (pu y))

/-- One level of the search on states; the output is cut at the budget. -/
noncomputable def gF (f : Word → Word) (Kp : Polynomial ℕ) (y : Word) : Word :=
  mk (pc y) (pn y) (un (min (nxt f Kp y).length (pc y).length))
    ((encList id (nxt f Kp y)).take (pc y).length)

theorem gF_time {f : Word → Word} (hf : WordTime f) (Kp : Polynomial ℕ) : WordTime (gF f Kp) := by
  have hc : W (id : Word → Word) pc := wFst wId
  have hn : W (id : Word → Word) pn := wFst (wSnd wId)
  have ha : W (id : Word → Word) pa := wFst (wSnd (wSnd wId))
  have hu : W (id : Word → Word) pu := wSnd (wSnd (wSnd wId))
  have hdec : L (id : Word → Word) id (fun y => dec (pa y) (pu y)) := lDec ha hu
  have hch : L (id : Word → Word) id (fun y => children (dec (pa y) (pu y))) :=
    lFlat (v := id) (z := id) (f := fun _ u => [u ++ [false], u ++ [true]]) hdec []
      (fun i hi => lCons (v := id) (a := fun y => i y ++ [false])
        (wApp hi (wK [false]))
        (lCons (v := id) (a := fun y => i y ++ [true]) (l := fun _ => [])
          (wApp hi (wK [true])) (wK [])))
  have him : L (id : Word → Word) id
      (fun y => (children (dec (pa y) (pu y))).map (fun u => f (pairB (pn y) u))) :=
    lMap (v := id) (z := id) (f := fun y u => f (pairB (pn y) u)) hch []
      (fun i hi => wOne (f := fun y : ℕ × Word => pairB (pn y.2) (i y)) (g := f)
        (wPair (wLift hn) hi) hf)
  have hnew : L (id : Word → Word) id (nxt f Kp) :=
    lTake (lDedup him hch) (nPoly Kp hn) []
  exact realize (wEq (wPair hc (wPair hn (wPair (nMin (lLen hnew) (wLen hc))
    (wTake (wLen hc) hnew)))) (fun _ => rfl))

theorem gF_len (f : Word → Word) (Kp : Polynomial ℕ) (y : Word) :
    (gF f Kp y).length ≤ y.length + (3 * (pc y).length + 3) := by
  have h1 := unpairB_length y
  have h2 := unpairB_length (unpairB y).2
  unfold gF mk
  rw [pairB_length, pairB_length, pairB_length, un_length, List.length_take]
  unfold pc pn at *
  omega

theorem gF_mk (f : Word → Word) (Kp : Polynomial ℕ) (bud x : Word) (l : List Word)
    (h : (encList id (stepL (fun u => f (pairB x u)) (Kp.eval x.length) l)).length ≤ bud.length) :
    gF f Kp (mk bud x (un l.length) (encList id l)) =
      mk bud x (un (stepL (fun u => f (pairB x u)) (Kp.eval x.length) l).length)
        (encList id (stepL (fun u => f (pairB x u)) (Kp.eval x.length) l)) := by
  unfold gF nxt
  rw [pc_mk, pn_mk, pa_mk, pu_mk, dec_enc, List.take_of_length_le h,
    Nat.min_eq_left ((encLen id _).trans h)]

theorem gF_iter (f : Word → Word) (Kp : Polynomial ℕ) (bud x : Word) : ∀ i : ℕ,
    (∀ j, j ≤ i → (encList id (lev (fun u => f (pairB x u)) (Kp.eval x.length) j)).length
      ≤ bud.length) →
    (gF f Kp)^[i] (mk bud x (un 1) (encList id [[]])) =
      mk bud x (un (lev (fun u => f (pairB x u)) (Kp.eval x.length) i).length)
        (encList id (lev (fun u => f (pairB x u)) (Kp.eval x.length) i)) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    rw [Function.iterate_succ_apply', ih (fun j hj => h j (by omega)), lev_succ]
    exact gF_mk f Kp bud x _ (by rw [← lev_succ]; exact h (i + 1) (Nat.le_refl _))

theorem wIterG {f : Word → Word} (hf : WordTime f) (Kp : Polynomial ℕ)
    {cnt : α → ℕ} {arg : α → Word} (hc : N e cnt) (ha : W e arg) :
    W e (fun x => (gF f Kp)^[cnt x] (arg x)) := by
  have hi : WordTime (fun s => (gF f Kp)^[((unpairB s).1).length] ((unpairB s).2)) := by
    refine cpt_iterMeasure (gF_time hf Kp) (fun y => 3 * (pc y).length + 3) 3 ?_
      (gF_len f Kp) ?_ cpt_unpairB1 cpt_unpairB2
    · intro y
      show 3 * (pc (gF f Kp y)).length + 3 ≤ _
      unfold gF
      rw [pc_mk]
    · intro y
      have h := unpairB_length y
      show 3 * (pc y).length + 3 ≤ _
      unfold pc
      omega
  refine wEq (wOne (wPair hc ha) hi) (fun x => ?_)
  show (gF f Kp)^[((unpairB (pairB (un (cnt x)) (arg x))).1).length]
    ((unpairB (pairB (un (cnt x)) (arg x))).2) = _
-- github.com/jkivilin/pequalnp-related-findings · fortune/Fortune.lean · wm__gh_jkivilin_b670e97c_2
  rw [unpairB_pairB]
  simp only [un_length]

/-- The state after `i` levels on input `x`. -/
noncomputable def stI (f : Word → Word) (Kp Bp : Polynomial ℕ) (i : ℕ) (x : Word) : Word :=
  (gF f Kp)^[i] (mk (un (Bp.eval x.length)) x (un 1) (encList id [[]]))

/-- The decider: some node of some level up to the witness bound is a witness. -/
noncomputable def ans (r : Word × Word → Bool) (f : Word → Word) (p Kp Bp : Polynomial ℕ)
    (x : Word) : Bool :=
  (List.range (p.eval x.length + 1)).any (fun i =>
    (dec (pa (stI f Kp Bp i x)) (pu (stI f Kp Bp i x))).any
      (fun u => decide (u.length ≤ p.eval x.length) && r (x, u)))

theorem ans_B {r : Word × Word → Bool}
    (hc : ComputableInPolyTime encodePair Computability.encodeBool r)
    {f : Word → Word} (hf : WordTime f) (p Kp Bp : Polynomial ℕ) :
    B (id : Word → Word) (ans r f p Kp Bp) := by
  have hinit : W (id : Word → Word)
      (fun x => mk (un (Bp.eval x.length)) x (un 1) (encList id [[]])) :=
    wEq (wPair (nPoly Bp wId) (wPair wId (wPair (nK 1) (wK (encList id [[]])))))
      (fun _ => rfl)
  have hst : W (extended (id : Word → Word)) (fun y : ℕ × Word => stI f Kp Bp y.1 y.2) :=
    wIterG hf Kp wIndex (wLift hinit)
  have hl : L (extended (id : Word → Word)) id
      (fun y : ℕ × Word => dec (pa (stI f Kp Bp y.1 y.2)) (pu (stI f Kp Bp y.1 y.2))) :=
    lDec (wFst (wSnd (wSnd hst))) (wSnd (wSnd (wSnd hst)))
  have hs : N (id : Word → Word) (fun x => p.eval x.length) := nPoly p wId
  have hacc := lAny hl (t := fun y u => decide (u.length ≤ p.eval y.2.length) && r (y.2, u))
    (fun i hi => bAnd (nLe (wLen hi) (wLift (wLift hs))) (bRel hc (wLift (wLift wId)) hi))
  exact wExists (n := fun x => p.eval x.length + 1)
    (f := fun i x => (dec (pa (stI f Kp Bp i x)) (pu (stI f Kp Bp i x))).any
      (fun u => decide (u.length ≤ p.eval x.length) && r (x, u)))
    (nAdd hs (nK 1)) hacc

/-! ## The theorem -/

/-- A sparse set: for some polynomial `q`, a set of at most `q n` words holds all the members
of length `n`, for every `n`. -/
def Sparse (S : Language Bool) : Prop :=
  ∃ q : Polynomial ℕ, ∀ n : ℕ, ∃ F : Finset (List Bool), F.card ≤ q.eval n ∧
    ∀ w : List Bool, w ∈ S → w.length = n → w ∈ F

theorem poly_mono (q : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : q.eval a ≤ q.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i))

theorem sparse_upto (S : Language Bool) (q : Polynomial ℕ)
    (hq : ∀ n : ℕ, ∃ F : Finset (List Bool), F.card ≤ q.eval n ∧
      ∀ w : List Bool, w ∈ S → w.length = n → w ∈ F) (m : ℕ) :
    ∃ F : Finset (List Bool), F.card ≤ (m + 1) * q.eval m ∧
      ∀ w : List Bool, w ∈ S → w.length ≤ m → w ∈ F := by
  choose Fn hcard hmem using hq
  refine ⟨(Finset.range (m + 1)).biUnion Fn, ?_, fun w hw hl =>
    Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (by omega), hmem _ w hw rfl⟩⟩
  refine Finset.card_biUnion_le.trans ?_
  have h := Finset.sum_le_card_nsmul (Finset.range (m + 1)) (fun j => (Fn j).card) (q.eval m)
    (fun j hj => (hcard j).trans (poly_mono q (by have := Finset.mem_range.mp hj; omega)))
  rw [Finset.card_range, smul_eq_mul] at h
  exact h

theorem p_sub_np : P ⊆ NP := by
  rintro L ⟨h, hh, hc⟩
  have hnp := inNP (R := fun q : Word × Word => h q.1) (bApp hc pFst) 0
  have e : L = {x | ∃ w : Word, w.length ≤ (0 : Polynomial ℕ).eval x.length ∧ h x = true} := by
    ext x
    constructor
    · intro hx
      exact ⟨[], by simp, (hh x).mp hx⟩
    · rintro ⟨_, _, hx⟩
      exact (hh x).mpr hx
  rw [e]
  exact hnp

/-- The verifier of the prefix language: on a pair (input, prefix) and a suffix, the prefix
with the suffix is a witness within the length bound. -/
noncomputable def chiP (r : Word × Word → Bool) (p : Polynomial ℕ) (q : Word × Word) : Bool :=
  decide ((unpairB q.1).2.length + q.2.length ≤ p.eval (unpairB q.1).1.length) &&
    r ((unpairB q.1).1, (unpairB q.1).2 ++ q.2)

theorem chiP_B {r : Word × Word → Bool}
    (hc : ComputableInPolyTime encodePair Computability.encodeBool r) (p : Polynomial ℕ) :
    B ePair (chiP r p) :=
  bAnd (nLe (nAdd (wLen (wSnd pFst)) (wLen pSnd)) (nPoly p (wFst pFst)))
    (bRel hc (wFst pFst) (wApp (wSnd pFst) pSnd))

theorem chiP_pair (r : Word × Word → Bool) (p : Polynomial ℕ) (x u z : Word) :
    chiP r p (pairB x u, z) = true ↔
      (u.length + z.length ≤ p.eval x.length ∧ r (x, u ++ z) = true) := by
  unfold chiP
  simp only [unpairB_pairB, Bool.and_eq_true, decide_eq_true_eq]

/-- Fortune, the main step: if every language with complement in NP reduces to a sparse set,
then NP is inside P. -/
theorem np_sub_p (S : Language Bool) (hS : Sparse S)
    (hhard : ∀ L : Language Bool, Lᶜ ∈ NP → PolyTimeReducible L S) : NP ⊆ P := by
  rintro L ⟨R, p, ⟨r, hr, hc⟩, hL⟩
  obtain ⟨Lp, hLp, hLpdef⟩ : ∃ Lp : Language Bool, Lp ∈ NP ∧ ∀ w : Word, w ∈ Lp ↔
      ∃ z : Word, z.length ≤ p.eval w.length ∧ chiP r p (w, z) = true :=
    ⟨_, inNP (chiP_B hc p) p, fun _ => Iff.rfl⟩
  obtain ⟨f, hf, hred⟩ := hhard Lpᶜ (by rw [compl_compl]; exact hLp)
  obtain ⟨qf, hqf⟩ := output_length_poly f hf
  obtain ⟨q, hq⟩ := hS
  let mp : Polynomial ℕ := qf.comp (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 1)
  let Kp : Polynomial ℕ := (mp + Polynomial.C 1) * q.comp mp + Polynomial.C 1
  let Bp : Polynomial ℕ := Kp * (Polynomial.C 2 * p + Polynomial.C 1)
  have hmp (n : ℕ) : mp.eval n = qf.eval (2 * n + p.eval n + 1) := by
    simp only [mp, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hKp (n : ℕ) : Kp.eval n = (mp.eval n + 1) * q.eval (mp.eval n) + 1 := by
    simp only [Kp, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
  have hBp (n : ℕ) : Bp.eval n = Kp.eval n * (2 * p.eval n + 1) := by
    simp only [Bp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hans : L = {x | ans r f p Kp Bp x = true} := by
    ext x
    have hred' : ∀ u : Word, u.length ≤ p.eval x.length →
        ((fun u => f (pairB x u)) u ∈ S ↔
          ¬ ∃ z : Word, u.length + z.length ≤ p.eval x.length ∧ r (x, u ++ z) = true) := by
      intro u _
      refine (hred (pairB x u)).symm.trans ?_
      show ¬ (pairB x u ∈ Lp) ↔ _
      rw [hLpdef]
      apply not_congr
      constructor
      · rintro ⟨z, _, hz⟩
        exact ⟨z, (chiP_pair r p x u z).mp hz⟩
      · rintro ⟨z, h1, h2⟩
        refine ⟨z, ?_, (chiP_pair r p x u z).mpr ⟨h1, h2⟩⟩
        have := poly_mono p (show x.length ≤ (pairB x u).length by rw [pairB_length]; omega)
        omega
    obtain ⟨F, hFc, hFm⟩ := sparse_upto S q hq (mp.eval x.length)
    have hF' : ∀ u : Word, u.length ≤ p.eval x.length →
        (fun u => f (pairB x u)) u ∈ S → (fun u => f (pairB x u)) u ∈ F := by
      intro u hu hmem
      refine hFm _ hmem ?_
      rw [hmp]
      exact (hqf _).trans (poly_mono qf (by rw [pairB_length]; omega))
    have hK : F.card < Kp.eval x.length := by rw [hKp]; omega
    have run : ∀ i, i ≤ p.eval x.length →
        dec (pa (stI f Kp Bp i x)) (pu (stI f Kp Bp i x))
          = lev (fun u => f (pairB x u)) (Kp.eval x.length) i := by
      intro i hi
      have hb : ∀ j, j ≤ i →
          (encList id (lev (fun u => f (pairB x u)) (Kp.eval x.length) j)).length
            ≤ (un (Bp.eval x.length)).length := by
        intro j hj
        rw [un_length, hBp]
        refine (enc_len_le (p.eval x.length) _ (fun u hu => by
          rw [lev_len _ _ j u hu]; omega)).trans ?_
        exact Nat.mul_le_mul_right _ (lev_count _ _ (by rw [hKp]; omega) j)
      unfold stI
      rw [gF_iter f Kp _ x i hb, pa_mk, pu_mk, dec_enc]
    constructor
    · intro hx
      obtain ⟨w, hw, hR⟩ := (hL x).mp hx
      obtain ⟨i, hi, u, hu, hru⟩ := core r x (p.eval x.length) (fun u => f (pairB x u)) S F
        (Kp.eval x.length) hK hred' hF' ⟨w, hw, (hr _).mp hR⟩
      show ans r f p Kp Bp x = true
      unfold ans
      refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
      rw [run i hi]
      refine List.any_eq_true.mpr ⟨u, hu, ?_⟩
      rw [hru, Bool.and_true, decide_eq_true_eq, lev_len _ _ i u hu]
      exact hi
    · intro hx
      have hx' : ans r f p Kp Bp x = true := hx
      unfold ans at hx'
      obtain ⟨i, _, h⟩ := List.any_eq_true.mp hx'
      obtain ⟨u, _, h⟩ := List.any_eq_true.mp h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      exact (hL x).mpr ⟨u, h.1, (hr _).mpr h.2⟩
  rw [hans]
  exact inP (ans_B hc hf p Kp Bp)

/-- Fortune 1979: if a sparse set is hard for the complements of NP under polynomial-time
many-one reductions, then P = NP. -/
theorem fortune (S : Language Bool) (hS : Sparse S)
    (hhard : ∀ L : Language Bool, Lᶜ ∈ NP → PolyTimeReducible L S) : P = NP :=
  Set.Subset.antisymm p_sub_np (np_sub_p S hS hhard)

/-- The same from one reduction: the unsatisfiable formulas (the complement of the house SAT)
reduce to a sparse set. Uses the merged Cook-Levin theorem. -/
theorem fortune_sat (S : Language Bool) (hS : Sparse S)
    (h : PolyTimeReducible (PEqualNP.Search.SAT)ᶜ S) : P = NP := by
  refine fortune S hS (fun L hL => ?_)
  obtain ⟨g, hg, hgr⟩ := PEqualNP.Outside.L_lib_896_aux.Lib.SearchHelpers.Tab.npHard_SAT Lᶜ hL
  obtain ⟨f, hf, hfr⟩ := h
  refine ⟨fun x => f (g x), cpt_comp hg hf, fun x => ?_⟩
  rw [← hfr (g x)]
  show x ∈ L ↔ ¬ g x ∈ PEqualNP.Search.SAT
  rw [← hgr x]
  show x ∈ L ↔ ¬ ¬ x ∈ L
  rw [not_not]

end SP77

#print axioms SP77.fortune
#print axioms SP77.fortune_sat

#print axioms SP77.fortune
#print axioms SP77.fortune_sat

-- End of fortune/Fortune.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_b670e97c
