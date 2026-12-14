import SP312.Write
import SP312.Formula

/-!
# Stage B, part 2: the writer produces the word of the formula

Own definitions only: `encN` is the clause part of the input word for clauses over natural-number variables,
`encC` the circuit word. `Tf_encC`: for a regular circuit, `Tf (encC C r)` is `1110`, `1^N 0`, and the clause
bits of `psi C r` with fields of `log2 (2 N) + 1` bits.
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311 SP271

/-- `w` bits of `x`, lowest first. -/
def bitsW (w x : ℕ) : List Bool := (List.range w).map x.testBit

theorem bitsW_length (w x : ℕ) : (bitsW w x).length = w := by simp [bitsW]

theorem bitsW_succ (w x : ℕ) : bitsW (w + 1) x = x.testBit 0 :: bitsW w (x / 2) := by
  unfold bitsW
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [Nat.testBit_succ]

theorem val_bitsW : ∀ (w x : ℕ), val (bitsW w x) = x % 2 ^ w := by
  intro w
  induction w with
  | zero => intro x; simp [bitsW, val, Nat.mod_one]
  | succ w ih =>
    intro x
    rw [bitsW_succ, val, ih, pow_succ', Nat.mod_mul, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem incS_bitsW (w x : ℕ) (h : x + 1 < 2 ^ w) : incS (bitsW w x) = bitsW w (x + 1) := by
  refine val_inj _ _ (by simp [bitsW_length]) ?_
  rw [val_incS, val_bitsW, val_bitsW, bitsW_length, Nat.mod_eq_of_lt (by omega : x < 2 ^ w),
    Nat.mod_eq_of_lt h]

theorem bitsW_zero (w : ℕ) : bitsW w 0 = List.replicate w false := by
  unfold bitsW
  rw [List.eq_replicate_iff]
  exact ⟨by simp, fun b hb => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb; simp⟩

/-- The slot number of a literal: 0 for none, `2 v + 1` for a negative and `2 v + 2` for a positive one. -/
def slotN : Option (ℕ × Bool) → ℕ
  | none => 0
  | some l => 2 * l.1 + 1 + l.2.toNat

theorem slotB_spec (w v : ℕ) (b : Bool) (h : v + 1 < 2 ^ w) :
    slotB (bitsW w v) b = bitsW (w + 1) (slotN (some (v, b))) := by
  cases b with
  | false =>
    have e : slotN (some (v, false)) = 2 * v + 1 := by simp [slotN]
    rw [e, bitsW_succ]
    have h1 : (2 * v + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    have h2 : (2 * v + 1) / 2 = v := by omega
    simp [slotB, h1, h2]
  | true =>
    have e : slotN (some (v, true)) = 2 * v + 2 := by simp [slotN]
    rw [e, bitsW_succ]
    have h1 : (2 * v + 2).testBit 0 = false := by simp [Nat.testBit_zero]
    have h2 : (2 * v + 2) / 2 = v + 1 := by omega
    simp [slotB, h1, h2, incS_bitsW w v h]

/-- The clause part of the input word: per clause `k` fields of `W` bits. -/
def encN (k W : ℕ) (ψ : List Clause) : List Bool :=
  ψ.flatMap fun C => (List.range k).flatMap fun j => bitsW W (slotN C[j]?)

theorem encN_append (k W : ℕ) (ψ ψ' : List Clause) : encN k W (ψ ++ ψ') = encN k W ψ ++ encN k W ψ' := by
  simp [encN]

theorem encN_three (W : ℕ) (l0 l1 l2 : ℕ × Bool) :
    encN 3 W [[l0, l1, l2]] = bitsW W (slotN (some l0)) ++ bitsW W (slotN (some l1)) ++
      bitsW W (slotN (some l2)) := by
  simp [encN, List.range_succ]

/-- The truth-table bits of a gate operation. -/
def ttBits (op : GateOp) : List Bool :=
  [op.eval [false, false], op.eval [true, false], op.eval [false, true], op.eval [true, true]]

/-- The record of one gate: truth table and two wire indices. -/
def rec1 (w : ℕ) (g : Gate) : List Bool :=
  ttBits g.op ++ bitsW w (g.inputs.getD 0 0) ++ bitsW w (g.inputs.getD 1 0)

/-- The records of a gate list. -/
def recs (w : ℕ) (gs : List Gate) : List Bool := gs.flatMap (rec1 w)

/-- **The circuit word.** -/
def encC (C : Circuit) (r : ℕ) : List Bool :=
  pr (List.replicate (r + C.size) true) (pr (List.replicate (Nat.log2 (2 * (r + C.size))) true)
    (pr (bitsW (Nat.log2 (2 * (r + C.size))) r) (pr (bitsW (Nat.log2 (2 * (r + C.size))) C.output)
      (recs (Nat.log2 (2 * (r + C.size))) C.gates))))

theorem gateBits_spec (w off : ℕ) (g : Gate) (i1 i2 : ℕ) (hg : g.inputs = [i1, i2]) (h1 : i1 < off)
    (h2 : i2 < off) (hoff : off + 1 < 2 ^ w) :
    gateBits (ttBits g.op) (bitsW w off) (bitsW w i1) (bitsW w i2) = encN 3 (w + 1) (gateClauses off g) := by
  rw [gate_explicit off g i1 i2 hg h1 h2]
  have e : ∀ (a b c d : Clause), encN 3 (w + 1) [a, b, c, d] =
      encN 3 (w + 1) [a] ++ (encN 3 (w + 1) [b] ++ (encN 3 (w + 1) [c] ++ encN 3 (w + 1) [d])) := by
    intro a b c d; simp [encN]
  rw [e]
  simp only [cl4, encN_three]
  rw [← slotB_spec w off _ hoff, ← slotB_spec w off _ hoff, ← slotB_spec w off _ hoff,
    ← slotB_spec w off _ hoff, ← slotB_spec w i1 _ (by omega), ← slotB_spec w i1 _ (by omega),
    ← slotB_spec w i2 _ (by omega), ← slotB_spec w i2 _ (by omega)]
  simp [gateBits, ttBits]

theorem stepG_rec (w off : ℕ) (g : Gate) (i1 i2 : ℕ) (hg : g.inputs = [i1, i2]) (h1 : i1 < off)
    (h2 : i2 < off) (hoff : off + 1 < 2 ^ w) (R acc : List Bool) :
    stepG (pr (List.replicate w true) (pr (bitsW w off) (pr (rec1 w g ++ R) acc))) =
      pr (List.replicate w true) (pr (bitsW w (off + 1)) (pr R
        (acc ++ encN 3 (w + 1) (gateClauses off g)))) := by
  have hne : (rec1 w g ++ R).isEmpty = false := by simp [rec1, ttBits]
  have e0 : g.inputs.getD 0 0 = i1 := by rw [hg]; rfl
  have e1 : g.inputs.getD 1 0 = i2 := by rw [hg]; rfl
  have hrec : rec1 w g ++ R = ttBits g.op ++ (bitsW w i1 ++ (bitsW w i2 ++ R)) := by
    unfold rec1
    rw [e0, e1]
    simp
  have t4 : (rec1 w g ++ R).take 4 = ttBits g.op := by rw [hrec]; simp [ttBits]
  have d4 : (rec1 w g ++ R).drop 4 = bitsW w i1 ++ (bitsW w i2 ++ R) := by rw [hrec]; simp [ttBits]
  have tw1 : (bitsW w i1 ++ (bitsW w i2 ++ R)).take w = bitsW w i1 := by
    rw [List.take_left' (bitsW_length w i1)]
  have dw1 : (bitsW w i1 ++ (bitsW w i2 ++ R)).drop w = bitsW w i2 ++ R := by
    rw [List.drop_left' (bitsW_length w i1)]
  have tw2 : (bitsW w i2 ++ R).take w = bitsW w i2 := by rw [List.take_left' (bitsW_length w i2)]
  have dw2 : (bitsW w i2 ++ R).drop w = R := by rw [List.drop_left' (bitsW_length w i2)]
  unfold stepG
  simp only [sR, sW, sC, sA, stepBody, fstS_pr, sndS_pr, hne, Bool.false_eq_true, if_false,
    List.length_replicate, t4, d4, tw1, dw1, tw2, dw2]
  rw [incS_bitsW w off hoff, gateBits_spec w off g i1 i2 hg h1 h2 hoff]

theorem stepG_done (Wl c acc : List Bool) : stepG (pr Wl (pr c (pr [] acc))) = pr Wl (pr c (pr [] acc)) := by
  simp [stepG, sR]

theorem stepG_iter (w : ℕ) : ∀ (gs : List Gate) (off k : ℕ) (acc : List Bool), RegL gs off →
    off + gs.length < 2 ^ w →
    stepG^[gs.length + k] (pr (List.replicate w true) (pr (bitsW w off) (pr (recs w gs) acc))) =
      pr (List.replicate w true) (pr (bitsW w (off + gs.length)) (pr []
        (acc ++ encN 3 (w + 1) (cls gs off)))) := by
  intro gs
  induction gs with
  | nil =>
    intro off k acc _ _
    simp only [List.length_nil, Nat.zero_add, Nat.add_zero, recs, List.flatMap_nil, cls, encN,
      List.append_nil]
    exact Function.iterate_fixed (stepG_done _ _ _) k
  | cons g gs ih =>
    intro off k acc hreg hlt
    obtain ⟨⟨i1, i2, hg, h1, h2⟩, hrest⟩ := hreg
    have hlen : (g :: gs).length + k = (gs.length + k) + 1 := by simp only [List.length_cons]; omega
    have hrecs : recs w (g :: gs) = rec1 w g ++ recs w gs := by simp [recs]
    rw [hlen, Function.iterate_succ_apply, hrecs,
      stepG_rec w off g i1 i2 hg h1 h2 (by simp only [List.length_cons] at hlt; omega),
      ih (off + 1) k _ hrest (by simp only [List.length_cons] at hlt; omega)]
    simp only [cls, encN_append, List.length_cons, List.append_assoc]
    congr 3
    omega

theorem lt_pow_log2 (N : ℕ) (hN : 1 ≤ N) : N < 2 ^ Nat.log2 (2 * N) := by
  have h := Nat.lt_log2_self (n := 2 * N)
  rw [pow_succ] at h
  omega

/-- **The writer is correct on regular circuits.** -/
theorem Tf_encC (C : Circuit) (r : ℕ) (h : Reg C r) (hN : 1 ≤ r + C.size) :
    Tf (encC C r) = [true, true, true, false] ++ List.replicate (r + C.size) true ++ [false] ++
      encN 3 (Nat.log2 (2 * (r + C.size)) + 1) (psi C r) := by
  obtain ⟨hreg, -, hout⟩ := h
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = Nat.log2 (2 * (r + C.size)) := ⟨_, rfl⟩
  have hlt : r + C.size < 2 ^ w := hw ▸ lt_pow_log2 _ hN
  have hsz : C.gates.length = C.size := rfl
  have hit := stepG_iter w C.gates r r [] hreg (by rw [hsz]; exact hlt)
  have hcount : r + C.size = C.gates.length + r := by rw [hsz]; omega
  unfold Tf encC
  rw [← hw]
  simp only [fstS_pr, sndS_pr, List.length_replicate]
  rw [hcount, hit]
  simp only [sA, sndS_pr, List.nil_append]
  rw [← hcount]
  have hpsi : encN 3 (w + 1) (psi C r) = encN 3 (w + 1) (cls C.gates r) ++
      encN 3 (w + 1) [[(C.output, true), (C.output, true)]] := by
    unfold psi; rw [encN_append]
  have hlast : encN 3 (w + 1) [[(C.output, true), (C.output, true)]] =
      slotB (bitsW w C.output) true ++ slotB (bitsW w C.output) true ++
        ((List.replicate w true).map (fun _ => false) ++ [false]) := by
    rw [slotB_spec w C.output true (by omega)]
    have hz : (List.replicate w true).map (fun _ => false) ++ [false] = bitsW (w + 1) 0 := by
      rw [bitsW_zero, List.replicate_succ']
      simp
    rw [hz]
    simp [encN, List.range_succ, slotN]
  rw [hpsi, hlast]
  simp only [List.append_assoc]

end SP312

#print axioms SP312.Tf_encC
