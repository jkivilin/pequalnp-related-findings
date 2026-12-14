import SP312.Census

/-!
# Stage B, part 1: the function that writes the input word of the formula, and that it is polynomial-time

The circuit word is `pr N (pr W (pr r (pr out records)))`: `N` wires in unary, the field width `W` in unary,
the number `r` of inputs and the output index as `W`-bit numbers (lowest bit first), then per gate four
truth-table bits and two `W`-bit wire indices. `Tf` writes `1110`, `1^N 0`, then per gate four clauses of three
slots of `W + 1` bits, then the output clause.
-/

namespace SP312

open PEqualNP.Library SP271 SP271.Machines

/-! ### String functions from the 307 project (copied) -/

theorem tail_iter (m : ℕ) (l : List Bool) : List.tail^[m] l = l.drop m := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, ← List.drop_one, List.drop_drop, Nat.add_comm]

theorem PT_drop {fy fu : List Bool → List Bool} (hy : PT fy) (hu : PT fu) :
    PT (fun z => (fy z).drop (fu z).length) :=
  (PT.iter₂ PT.tail (fun y => by simp) hy hu).congr (fun z => tail_iter _ _)

theorem take_eq (m : ℕ) (y : List Bool) : (y.reverse.drop (y.drop m).length).reverse = y.take m := by
  rw [List.drop_reverse, List.reverse_reverse, List.length_drop]
  by_cases h : m ≤ y.length
  · congr 1; omega
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem PT_take {fy fu : List Bool → List Bool} (hy : PT fy) (hu : PT fu) :
    PT (fun z => (fy z).take (fu z).length) :=
  (PT.reverse.comp (PT_drop (PT.reverse.comp hy) (PT_drop hy hu))).congr (fun z => take_eq _ _)

theorem PT_dropC {fy : List Bool → List Bool} (hy : PT fy) (k : ℕ) : PT (fun z => (fy z).drop k) :=
  (PT_drop hy (PT.const (List.replicate k true))).congr (fun z => by simp)

theorem PT_takeC {fy : List Bool → List Bool} (hy : PT fy) (k : ℕ) : PT (fun z => (fy z).take k) :=
  (PT_take hy (PT.const (List.replicate k true))).congr (fun z => by simp)

/-! ### Slots -/

/-- The `W + 1` bits of the slot number of a literal on the variable with `W`-bit index `v`:
`2 v + 2` for a positive literal, `2 v + 1` for a negative one, lowest bit first. -/
def slotB (v : List Bool) (b : Bool) : List Bool := if b = true then false :: incS v else true :: v

theorem PT_slotT {fv : List Bool → List Bool} (hv : PT fv) : PT (fun z => slotB (fv z) true) :=
  (PT.append (PT.const [false]) (PT.incS.comp hv)).congr (fun z => by simp [slotB])

theorem PT_slotF {fv : List Bool → List Bool} (hv : PT fv) : PT (fun z => slotB (fv z) false) :=
  (PT.append (PT.const [true]) hv).congr (fun z => by simp [slotB])

theorem PT_slot {fv : List Bool → List Bool} {b : List Bool → Bool} (hv : PT fv)
    (hb : PT (fun z => [b z])) : PT (fun z => slotB (fv z) (b z)) :=
  (PT.ite hb (PT_slotT hv) (PT_slotF hv)).congr (fun z => by cases h : b z <;> simp [slotB, h])

theorem slotB_length (v : List Bool) (b : Bool) : (slotB v b).length = v.length + 1 := by
  unfold slotB; split_ifs <;> simp

/-- The bits of the four clauses of one gate. -/
def gateBits (tt cnt i1 i2 : List Bool) : List Bool :=
  slotB cnt (tt.getD 0 false) ++ slotB i1 true ++ slotB i2 true ++
  (slotB cnt (tt.getD 1 false) ++ slotB i1 false ++ slotB i2 true) ++
  (slotB cnt (tt.getD 2 false) ++ slotB i1 true ++ slotB i2 false) ++
  (slotB cnt (tt.getD 3 false) ++ slotB i1 false ++ slotB i2 false)

theorem gateBits_length (tt cnt i1 i2 : List Bool) :
    (gateBits tt cnt i1 i2).length = 4 * (cnt.length + 1) + 4 * (i1.length + 1) + 4 * (i2.length + 1) := by
  simp only [gateBits, List.length_append, slotB_length]; omega

theorem headD_drop (l : List Bool) (i : ℕ) : (l.drop i).headD false = l.getD i false := by
  simp [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

theorem PT_gateBits {ft fc f1 f2 : List Bool → List Bool} (ht : PT ft) (hc : PT fc) (h1 : PT f1)
    (h2 : PT f2) : PT (fun z => gateBits (ft z) (fc z) (f1 z) (f2 z)) := by
  have hb : ∀ i : ℕ, PT (fun z => [(ft z).getD i false]) := fun i =>
    (PT.head.comp (PT_dropC ht i)).congr (fun z => by rw [headD_drop])
  exact PT.append (PT.append (PT.append
    (PT.append (PT.append (PT_slot hc (hb 0)) (PT_slotT h1)) (PT_slotT h2))
    (PT.append (PT.append (PT_slot hc (hb 1)) (PT_slotF h1)) (PT_slotT h2)))
    (PT.append (PT.append (PT_slot hc (hb 2)) (PT_slotT h1)) (PT_slotF h2)))
    (PT.append (PT.append (PT_slot hc (hb 3)) (PT_slotF h1)) (PT_slotF h2))

/-! ### The loop over the gates -/

def sW (s : List Bool) : List Bool := fstS s
def sC (s : List Bool) : List Bool := fstS (sndS s)
def sR (s : List Bool) : List Bool := fstS (sndS (sndS s))
def sA (s : List Bool) : List Bool := sndS (sndS (sndS s))

theorem PT_sW : PT sW := PT.fst
theorem PT_sC : PT sC := PT.fst.comp PT.snd
theorem PT_sR : PT sR := PT.fst.comp (PT.snd.comp PT.snd)
theorem PT_sA : PT sA := PT.snd.comp (PT.snd.comp PT.snd)

/-- The next state when a gate record is present. -/
def stepBody (s : List Bool) : List Bool :=
  pr (sW s) (pr (incS (sC s)) (pr ((((sR s).drop 4).drop (sW s).length).drop (sW s).length)
    (sA s ++ gateBits ((sR s).take 4) (sC s) (((sR s).drop 4).take (sW s).length)
      ((((sR s).drop 4).drop (sW s).length).take (sW s).length))))

/-- One step: consume one gate record, if any. -/
def stepG (s : List Bool) : List Bool := if (sR s).isEmpty = true then s else stepBody s

theorem PT_stepBody : PT stepBody := by
  have hd4 := PT_dropC PT_sR 4
  have hdw := PT_drop hd4 PT_sW
  exact PT.pair PT_sW (PT.pair (PT.incS.comp PT_sC) (PT.pair (PT_drop hdw PT_sW)
    (PT.append PT_sA (PT_gateBits (PT_takeC PT_sR 4) PT_sC (PT_take hd4 PT_sW) (PT_take hdw PT_sW)))))

theorem PT_stepG : PT stepG :=
  PT.ite (b := fun s => (sR s).isEmpty) (PT.isEmpty.comp PT_sR) PT.id PT_stepBody

/-- The growth measure of the loop. -/
def mG (s : List Bool) : ℕ := 4 * ((sC s).length + 1) + 8 * ((sW s).length + 1) + 3

theorem sW_stepG (s : List Bool) : sW (stepG s) = sW s := by
  unfold stepG; split_ifs
  · rfl
  · simp [stepBody, sW]

theorem sC_stepG_length (s : List Bool) : (sC (stepG s)).length = (sC s).length := by
  unfold stepG; split_ifs
  · rfl
  · simp [stepBody, sC]

theorem mG_stepG (s : List Bool) : mG (stepG s) ≤ mG s := by
  unfold mG; rw [sW_stepG, sC_stepG_length]

theorem stepG_length (s : List Bool) : (stepG s).length ≤ s.length + mG s := by
  unfold stepG
  split_ifs
  · omega
  · have d1 := fst_decomp s
    have d2 := fst_decomp (sndS s)
    have d3 := fst_decomp (sndS (sndS s))
    unfold stepBody mG
    rw [pr_length, pr_length, pr_length, List.length_append, gateBits_length, incS_length]
    simp only [List.length_drop, List.length_take, sW, sC, sR, sA] at *
    omega

theorem mG_le (s : List Bool) : mG s ≤ 12 * s.length + 15 := by
  have d1 := fst_decomp s
  have d2 := fst_decomp (sndS s)
  unfold mG sC sW
  omega

/-- **The writer.** -/
def Tf (u : List Bool) : List Bool :=
  [true, true, true, false] ++ fstS u ++ [false] ++
    sA (stepG^[(fstS u).length] (pr (fstS (sndS u)) (pr (fstS (sndS (sndS u)))
      (pr (sndS (sndS (sndS (sndS u)))) [])))) ++
    (slotB (fstS (sndS (sndS (sndS u)))) true ++ slotB (fstS (sndS (sndS (sndS u)))) true ++
      ((fstS (sndS u)).map (fun _ => false) ++ [false]))

theorem PT_Tf : PT Tf := by
  have hN : PT (fun u => fstS u) := PT.fst
  have hW : PT (fun u => fstS (sndS u)) := PT.fst.comp PT.snd
  have hr : PT (fun u => fstS (sndS (sndS u))) := PT.fst.comp (PT.snd.comp PT.snd)
  have ho : PT (fun u => fstS (sndS (sndS (sndS u)))) := PT.fst.comp (PT.snd.comp (PT.snd.comp PT.snd))
  have hrec : PT (fun u => sndS (sndS (sndS (sndS u)))) :=
    PT.snd.comp (PT.snd.comp (PT.snd.comp PT.snd))
  have hinit : PT (fun u => pr (fstS (sndS u)) (pr (fstS (sndS (sndS u)))
      (pr (sndS (sndS (sndS (sndS u)))) []))) :=
    PT.pair hW (PT.pair hr (PT.pair hrec (PT.const [])))
  have hloop : PT (fun u => stepG^[(fstS u).length] (pr (fstS (sndS u)) (pr (fstS (sndS (sndS u)))
      (pr (sndS (sndS (sndS (sndS u)))) [])))) :=
    ((PT.iter PT_stepG mG 15 mG_stepG stepG_length (fun y => by have := mG_le y; omega)).comp
      (PT.pair hinit hN)).congr (fun z => by simp)
  exact PT.append (PT.append (PT.append (PT.append (PT.const [true, true, true, false]) hN)
    (PT.const [false])) (PT_sA.comp hloop))
    (PT.append (PT.append (PT_slotT ho) (PT_slotT ho))
      (PT.append ((PT.map (fun _ => false)).comp hW) (PT.const [false])))

end SP312

#print axioms SP312.PT_Tf
