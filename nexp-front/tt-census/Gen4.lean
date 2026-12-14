import SP307.Gen3

/-!
# The evaluator's block of answers, and `EXPNPpar ⊆ EXPttNP`
-/

namespace SP307

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

theorem rest_len (m : ℕ) (w : List Bool) : (splitPow m w).2.1.length ≤ w.length := by
  by_cases h : 2 ^ m ≤ w.length
  · rw [splitPow_ge _ _ h]; simp
  · rw [splitPow_lt _ _ (by omega)]; simp

/-- One step on `pr counter table`: stop at zero, else decrement and drop `2^(|counter|^k)` entries. -/
def bstep (k : ℕ) (s : List Bool) : List Bool :=
  if isZeroS (fstS s) = true then s
  else pr (decS (fstS s)) (splitPow ((fstS s).length ^ k) (sndS s)).2.1

theorem PT_bstep (k : ℕ) : PT (bstep k) := by
  have hr : PT (fun s => (splitPow ((fstS s).length ^ k) (sndS s)).2.1) :=
    (PT_rest (PT.pow PT.fst k) PT.snd).congr (fun s => by simp)
  exact PT.ite (b := fun s => isZeroS (fstS s)) (PT.isZeroS.comp PT.fst) PT.id
    (PT.pair (PT.decS.comp PT.fst) hr)

theorem bstep_length (k : ℕ) (s : List Bool) : (bstep k s).length ≤ s.length + 1 := by
  unfold bstep
  split_ifs
  · omega
  · have := fst_decomp s
    have := rest_len ((fstS s).length ^ k) (sndS s)
    rw [pr_length, decS_length]
    omega

theorem bstep_iter (k : ℕ) : ∀ (i : ℕ) (c t : List Bool), val c * 2 ^ (c.length ^ k) ≤ t.length →
    ∃ c' : List Bool, (bstep k)^[i] (pr c t) = pr c' (t.drop (min i (val c) * 2 ^ (c.length ^ k))) := by
  intro i
  induction i with
  | zero => intro c t _; exact ⟨c, by simp⟩
  | succ i ih =>
    intro c t ht
    rw [Function.iterate_succ_apply]
    by_cases hz : isZeroS c = true
    · have h0 : val c = 0 := (isZeroS_iff c).mp hz
      have hs : bstep k (pr c t) = pr c t := by simp [bstep, hz]
      obtain ⟨c', hc'⟩ := ih c t ht
      rw [hs, hc', h0]
      exact ⟨c', by simp⟩
    · have h0 : val c ≠ 0 := fun h => hz ((isZeroS_iff c).mpr h)
      obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ (c.length ^ k) := ⟨_, rfl⟩
      rw [← hP] at ht ⊢
      have hPt : P ≤ t.length := by
        have : 1 * P ≤ val c * P := Nat.mul_le_mul_right P (by omega)
        omega
      have hs : bstep k (pr c t) = pr (decS c) (t.drop P) := by
        simp [bstep, hz, splitPow_ge _ _ (hP ▸ hPt), ← hP]
      have hsub : (val c - 1) * P = val c * P - P := by rw [Nat.sub_mul, Nat.one_mul]
      obtain ⟨c', hc'⟩ := ih (decS c) (t.drop P) (by
        rw [val_decS, decS_length, ← hP, List.length_drop, hsub]; omega)
      rw [hs, hc', val_decS, decS_length, ← hP]
      refine ⟨c', ?_⟩
      congr 1
      rw [List.drop_drop]
      congr 1
      have hm : min (i + 1) (val c) = min i (val c - 1) + 1 := by omega
      rw [hm, Nat.succ_mul]
      omega

/-- The block of `2^(|x|^k)` table entries that belongs to `x`. -/
def blk (k : ℕ) (x T : List Bool) : List Bool :=
  tk (List.replicate (x.length ^ k) true) (sndS ((bstep k)^[T.length] (pr x T)))

theorem blk_eq (k : ℕ) (x T : List Bool) (hT : T.length = 2 ^ (x.length ^ k) * 2 ^ x.length) :
    blk k x T = (T.drop (val x * 2 ^ (x.length ^ k))).take (2 ^ (x.length ^ k)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ (x.length ^ k) := ⟨_, rfl⟩
  rw [← hP] at hT ⊢
  have hP1 : 1 ≤ P := by rw [hP]; exact Nat.one_le_two_pow
  have hv := val_lt x
  have h1 : (val x + 1) * P ≤ T.length := by
    rw [hT, Nat.mul_comm P]; exact Nat.mul_le_mul_right P hv
  rw [Nat.succ_mul] at h1
  have h2 : val x ≤ T.length := by
    have : val x * 1 ≤ val x * P := Nat.mul_le_mul_left _ hP1
    omega
  obtain ⟨c', hc'⟩ := bstep_iter k T.length x T (by rw [← hP]; omega)
  unfold blk
  rw [hc', sndS_pr, min_eq_right h2, ← hP, tk_ge _ _ (by
    rw [List.length_replicate, ← hP, List.length_drop]; omega), List.length_replicate, ← hP]

/-- The evaluator on coded pairs. -/
def dE (k : ℕ) (fD : List Bool × List Bool → Bool) (u : List Bool) : Bool :=
  fD (fstS u, tk (List.replicate ((fstS u).length ^ k) true) (sndS ((bstep k)^[(sndS u).length] u)))

theorem PT_dE (k : ℕ) (fD : List Bool × List Bool → Bool)
    (hcD : ComputableInPolyTime encodePair Computability.encodeBool fD) : PT (fun u => [dE k fD u]) :=
  PT.of_pair₂ (H := fun p => [fD p]) (cpt_of_bool hcD) PT.fst
    (PT_tk (PT.pow PT.fst k) (PT.snd.comp (PT.iter_const (PT_bstep k) 1 (bstep_length k) PT.id PT.snd)))

theorem dE_pr (k : ℕ) (fD : List Bool × List Bool → Bool) (x T : List Bool) :
    dE k fD (pr x T) = fD (x, blk k x T) := by
  simp [dE, blk]

theorem pow_add_inj (k : ℕ) {a b : ℕ} (h : a ^ k + a = b ^ k + b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have := Nat.pow_le_pow_left hlt.le k; omega
  · exact heq
  · have := Nat.pow_le_pow_left hgt.le k; omega

/-- **The query-generator form is contained in the truth-table form.** -/
theorem EXPNPpar_sub_EXPttNP : EXPNPpar ⊆ EXPttNP := by
  rintro L ⟨A, hA, k, q, D, hq, ⟨fD, hfD, hcD⟩, hL⟩
  refine ⟨Bq A k q, Bq_NEXP hA k q hq, Polynomial.X ^ k + Polynomial.X,
    {p | dE k fD (pr p.1 p.2) = true}, dec_of_PT _ (PT_dE k fD hcD), ?_⟩
  intro x T hT
  have hN : (Polynomial.X ^ k + Polynomial.X : Polynomial ℕ).eval x.length = x.length ^ k + x.length := by
    simp
  rw [hN] at hT
  obtain ⟨hlen, htab⟩ := hT
  show x ∈ L ↔ dE k fD (pr x T) = true
  rw [dE_pr, blk_eq k x T (by rw [hlen, pow_add]), ← hfD]
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ (x.length ^ k) := ⟨_, rfl⟩
  rw [← hP]
  have hv := val_lt x
  have hTP : T.length = P * 2 ^ x.length := by rw [hlen, pow_add, hP]
  have hroom : (val x + 1) * P ≤ T.length := by
    rw [hTP, Nat.mul_comm P]; exact Nat.mul_le_mul_right P hv
  rw [Nat.succ_mul] at hroom
  refine hL x _ (by rw [List.length_take, List.length_drop, ← hP]; omega) (fun j => ?_)
  -- the entry of the block at `j` is the entry of `T` at `j ++ x`
  obtain ⟨l, hl⟩ : ∃ l : List Bool, l = List.ofFn j ++ x := ⟨_, rfl⟩
  have hll : x.length ^ k + x.length = l.length := by rw [hl]; simp
  have hy := ofFn_getD l _ hll
  have hidx : tableIndex (fun i : Fin (x.length ^ k + x.length) => l.getD i.val false) =
      tableIndex j + P * val x := by
    rw [← val_ofFn, hy, hl, val_append, val_ofFn, List.length_ofFn, hP]
  have hjlt : tableIndex j < P := by rw [hP]; exact SP271.tableIndex_lt j
  have h := htab (fun i : Fin (x.length ^ k + x.length) => l.getD i.val false)
  rw [hy] at h
  unfold tableFun at h ⊢
  rw [hidx] at h
  have hget : ((T.drop (val x * P)).take P).getD (tableIndex j) false =
      T.getD (tableIndex j + P * val x) false := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hjlt, List.getElem?_drop]
    congr 2
    rw [Nat.mul_comm P]; omega
  rw [hget, h]
  constructor
  · rintro ⟨x', j', hl', hj', hm⟩
    have hlen' : j'.length + x'.length = x.length ^ k + x.length := by
      have := congrArg List.length hl'
      rw [List.length_append] at this
      omega
    have hx' : x'.length = x.length := pow_add_inj k (by omega)
    have hjj : (List.ofFn j).length = j'.length := by rw [List.length_ofFn, hj', hx']
    obtain ⟨e1, e2⟩ := List.append_inj (hl ▸ hl') hjj
    rw [e1, e2]; exact hm
  · intro hm
    exact ⟨x, List.ofFn j, hl, by simp, hm⟩

/-- **If NEXP has polynomial-size circuits, so does EXP^NP with parallel queries (query-generator form).** -/
theorem main_gen (hNP : NEXP ⊆ PPoly) : EXPNPpar ⊆ PPoly :=
  fun _ hL => main hNP (EXPNPpar_sub_EXPttNP hL)

end SP307

#print axioms SP307.EXPNPpar_sub_EXPttNP
#print axioms SP307.main_gen
