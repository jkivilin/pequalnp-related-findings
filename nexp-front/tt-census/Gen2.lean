import SP307.Gen1

/-!
# The query-generator form: definition, and the query language is in NEXP
-/

namespace SP307

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

/-! ## NEW DEFINITION: EXP^NP with parallel queries, query-generator form -/

/-- An exponential-time query generator `q` (the `j`-th query of `x`, for `j` of length `|x|^k`), an NP oracle
`A` in verifier form, and a polynomial-time evaluator `D` on `x` and the vector `T` of the `2^(|x|^k)` answers
(so exponential-time in `|x|`). -/
def EXPNPpar : Set (Language Bool) :=
  {L | ∃ A ∈ NP, ∃ (k : ℕ) (q : List Bool × List Bool → List Bool) (D : Set (List Bool × List Bool)),
    ComputableInTime encodePair (fun x : List Bool => x) q (fun m => 2 ^ (m ^ k) + k) ∧
    DecidableInPolyTime encodePair D ∧
    ∀ x T : List Bool, T.length = 2 ^ (x.length ^ k) →
      (∀ j : Fin (x.length ^ k) → Bool,
        (tableFun (x.length ^ k) T j = true ↔ q (x, List.ofFn j) ∈ A)) →
      (x ∈ L ↔ (x, T) ∈ D)}

/-- The questions as one language on short inputs: `j ++ x` with `|j| = |x|^k` and `q (x, j) ∈ A`. -/
def Bq (A : Language Bool) (k : ℕ) (q : List Bool × List Bool → List Bool) : Language Bool :=
  {y | ∃ x j : List Bool, y = j ++ x ∧ j.length = x.length ^ k ∧ q (x, j) ∈ A}

/-! ## The verifier, as string functions of `s = pr y (pr u (pr v pad))` -/

def vY (s : List Bool) : List Bool := fstS s
def vU (s : List Bool) : List Bool := fstS (sndS s)
def vV (s : List Bool) : List Bool := fstS (sndS (sndS s))
def vP (s : List Bool) : List Bool := sndS (sndS (sndS s))
def vJu (k : ℕ) (s : List Bool) : List Bool := List.replicate ((vU s).length ^ k) true
def chk1 (k : ℕ) (s : List Bool) : Bool :=
  decide ((vY s).length ≤ (vJu k s ++ vU s).length) && decide ((vJu k s ++ vU s).length ≤ (vY s).length)
def vX (k : ℕ) (s : List Bool) : List Bool := (vY s).drop (vJu k s).length
def vJ (k : ℕ) (s : List Bool) : List Bool := (vY s).take (vJu k s).length
def vC (k : ℕ) (s : List Bool) : List Bool := List.replicate ((vY s).length ^ k) true
def okS (k : ℕ) (s : List Bool) : Bool := chk1 k s && geq k (vC k s) (vP s)
def gx (k : ℕ) (s : List Bool) : List Bool := if okS k s = true then vX k s else []
def gj (k : ℕ) (s : List Bool) : List Bool := if okS k s = true then vJ k s else []
def vQ (k : ℕ) (q : List Bool × List Bool → List Bool) (s : List Bool) : List Bool := q (gx k s, gj k s)
def dB (k : ℕ) (q : List Bool × List Bool → List Bool) (fA : List Bool × List Bool → Bool) (pA : Polynomial ℕ)
    (s : List Bool) : Bool :=
  okS k s && (fA (vQ k q s, vV s) && decide ((vV s).length ≤ pA.eval (vQ k q s).length))

theorem PT_vY : PT vY := PT.fst
theorem PT_vU : PT vU := PT.fst.comp PT.snd
theorem PT_vV : PT vV := PT.fst.comp (PT.snd.comp PT.snd)
theorem PT_vP : PT vP := PT.snd.comp (PT.snd.comp PT.snd)
theorem PT_vJu (k : ℕ) : PT (vJu k) := PT.pow PT_vU k
theorem PT_vC (k : ℕ) : PT (vC k) := PT.pow PT_vY k
theorem PT_vX (k : ℕ) : PT (vX k) := PT_drop PT_vY (PT_vJu k)
theorem PT_vJ (k : ℕ) : PT (vJ k) := PT_take PT_vY (PT_vJu k)

theorem PT_chk1 (k : ℕ) : PT (fun s => [chk1 k s]) :=
  PT.and (b := fun s => decide ((vY s).length ≤ (vJu k s ++ vU s).length))
    (c := fun s => decide ((vJu k s ++ vU s).length ≤ (vY s).length))
    (PT.lenLE (PT.append (PT_vJu k) PT_vU) PT_vY) (PT.lenLE PT_vY (PT.append (PT_vJu k) PT_vU))

theorem PT_okS (k : ℕ) : PT (fun s => [okS k s]) :=
  PT.and (b := chk1 k) (c := fun s => geq k (vC k s) (vP s)) (PT_chk1 k) (PT_geq k (PT_vC k) PT_vP)

theorem PT_gx (k : ℕ) : PT (gx k) := PT.ite (b := okS k) (PT_okS k) (PT_vX k) (PT.const [])
theorem PT_gj (k : ℕ) : PT (gj k) := PT.ite (b := okS k) (PT_okS k) (PT_vJ k) (PT.const [])

theorem enc_length (a b : List Bool) : (encodePair (a, b)).length = a.length + b.length := by
  simp [encodePair]

theorem sndS3_length (s : List Bool) : (vP s).length ≤ s.length :=
  (sndS_length _).trans ((sndS_length _).trans (sndS_length _))

/-- When the checks pass, `gx`, `gj` split `y` and the padding covers the generator's time. -/
theorem ok_facts (k : ℕ) (s : List Bool) (h : okS k s = true) :
    (vY s).length = (vU s).length ^ k + (vU s).length ∧
    (vX k s).length = (vU s).length ∧ (vJ k s).length = (vU s).length ^ k ∧
    vJ k s ++ vX k s = vY s ∧ 2 ^ ((vY s).length ^ k) + k ≤ (vP s).length := by
  unfold okS chk1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, vJu, List.length_replicate] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 := (geq_iff k _ _).mp h3
  simp only [vC, List.length_replicate] at h4
  refine ⟨by omega, ?_, ?_, ?_, h4⟩
  · simp only [vX, vJu, List.length_drop, List.length_replicate]; omega
  · simp only [vJ, vJu, List.length_take, List.length_replicate]; omega
  · simp only [vJ, vX]; exact List.take_append_drop _ _

theorem PT_vQ (k : ℕ) (q : List Bool × List Bool → List Bool)
    (hq : ComputableInTime encodePair (fun x : List Bool => x) q (fun m => 2 ^ (m ^ k) + k)) :
    PT (vQ k q) := by
  obtain ⟨c2, hc2⟩ := hq
  obtain ⟨c1⟩ := cpt_pair (PT_gx k) (PT_gj k)
  refine comp_guard _ _ _ _ q c1 c2 (Polynomial.X + Polynomial.C (k + 2)) (fun s => ?_)
  rw [enc_length]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  refine (hc2 _).trans ?_
  by_cases h : okS k s = true
  · obtain ⟨f1, f2, f3, -, f5⟩ := ok_facts k s h
    have e : (gx k s).length + (gj k s).length = (vY s).length := by
      simp only [gx, gj, h, if_true]; omega
    rw [e]
    show 2 ^ ((vY s).length ^ k) + k ≤ s.length + (k + 2)
    have := sndS3_length s
    omega
  · have e : (gx k s).length + (gj k s).length = 0 := by simp [gx, gj, h]
    rw [e]
    have h0 : (0 : ℕ) ^ k ≤ 1 := by
      cases k with
      | zero => simp
      | succ k => simp
    have : 2 ^ ((0 : ℕ) ^ k) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h0
    show 2 ^ ((0 : ℕ) ^ k) + k ≤ s.length + (k + 2)
    omega

theorem PT_dB (k : ℕ) (q : List Bool × List Bool → List Bool)
    (hq : ComputableInTime encodePair (fun x : List Bool => x) q (fun m => 2 ^ (m ^ k) + k))
    (fA : List Bool × List Bool → Bool) (pA : Polynomial ℕ)
    (hcA : ComputableInPolyTime encodePair Computability.encodeBool fA) :
    PT (fun s => [dB k q fA pA s]) := by
  have hQ := PT_vQ k q hq
  have h1 : PT (fun s => [fA (vQ k q s, vV s)]) :=
    PT.of_pair₂ (H := fun p => [fA p]) (cpt_of_bool hcA) hQ PT_vV
  have h2 : PT (fun s => [decide ((vV s).length ≤ pA.eval (vQ k q s).length)]) :=
    (PT.lenLE (PT_polyEval hQ pA) PT_vV).congr (fun s => by simp)
  exact PT.and (b := okS k)
    (c := fun s => fA (vQ k q s, vV s) && decide ((vV s).length ≤ pA.eval (vQ k q s).length))
    (PT_okS k) (PT.and (b := fun s => fA (vQ k q s, vV s))
      (c := fun s => decide ((vV s).length ≤ pA.eval (vQ k q s).length)) h1 h2)

end SP307

#print axioms SP307.PT_dB
