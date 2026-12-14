import SP271.Within
import SP271.PT

/-
  machine-kit/SP271/FPT.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_343ca06d.
-/

/-!
# Fixed-parameter tractability over the house notions

An instance is a pair `(x, k)` of a string and a parameter, coded as `encodeNat k ++ x`. `FPTset` is the class of
sets decided by one machine within `f k * (|x| ^ c + 1)` steps for some `f` and `c`.
Closure under intersection, union and complement; polynomial time is FPT; closure under parameterized
reductions; and the bound may be given in the more convenient form `A k * (|x| + 1) ^ e`.
-/

namespace SP271

open PEqualNP.Library PEqualNP.CircuitLowerBounds

/-- The code of an instance. -/
def encFPT (p : List Bool × ℕ) : List Bool := encodeNat p.2 ++ p.1

/-- The fixed-parameter tractable sets. -/
def FPTset : Set (Set (List Bool × ℕ)) :=
  {Q | ∃ (f : ℕ → ℕ) (c : ℕ), DecidableWithin encFPT Q (fun p => f p.2 * (p.1.length ^ c + 1))}

theorem encFPT_length (p : List Bool × ℕ) :
    (encFPT p).length = 2 * (Nat.bits p.2).length + 1 + p.1.length := by
  have : encFPT p = pr (Nat.bits p.2) p.1 := by simp [encFPT, encodeNat, pr]
  rw [this, pr_length]

theorem bits_length_le (k : ℕ) : (Nat.bits k).length ≤ k := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem succ_pow_le (n e : ℕ) : (n + 1) ^ e ≤ 2 ^ e * (n ^ e + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
    exact Nat.one_le_two_pow.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · calc (n + 1) ^ e ≤ (2 * n) ^ e := Nat.pow_le_pow_left (by omega) e
      _ = 2 ^ e * n ^ e := mul_pow 2 n e
      _ ≤ 2 ^ e * (n ^ e + 1) := Nat.mul_le_mul_left _ (by omega)

theorem pow_succ_le (n d : ℕ) : n ^ d + 1 ≤ 2 * (n + 1) ^ d := by
  have h1 : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have h2 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  omega

theorem succ_pow_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) : (n + 1) ^ a ≤ (n + 1) ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- **(d)** A decider within `A k * (|x| + 1) ^ e` steps puts the set in `FPTset`. -/
theorem fpt_of_bound {Q : Set (List Bool × ℕ)} {T : List Bool × ℕ → ℕ} (A : ℕ → ℕ) (e : ℕ)
    (h : DecidableWithin encFPT Q T) (hT : ∀ p, T p ≤ A p.2 * (p.1.length + 1) ^ e) :
    Q ∈ FPTset := by
  refine ⟨fun k => A k * 2 ^ e, e, within_mono encFPT Q T _ h (fun p => ?_)⟩
  calc T p ≤ A p.2 * (p.1.length + 1) ^ e := hT p
    _ ≤ A p.2 * (2 ^ e * (p.1.length ^ e + 1)) := Nat.mul_le_mul_left _ (succ_pow_le _ _)
    _ = A p.2 * 2 ^ e * (p.1.length ^ e + 1) := by ring

/-- **(d)** The definition, as a rule: a decider within `f k * (|x| ^ c + 1)` steps, up to an inequality. -/
theorem fpt_of_le {Q : Set (List Bool × ℕ)} {T : List Bool × ℕ → ℕ} (f : ℕ → ℕ) (c : ℕ)
    (h : DecidableWithin encFPT Q T) (hT : ∀ p, T p ≤ f p.2 * (p.1.length ^ c + 1)) :
    Q ∈ FPTset :=
  ⟨f, c, within_mono encFPT Q T _ h hT⟩

theorem fpt_bound {f : ℕ → ℕ} {c : ℕ} (p : List Bool × ℕ) (E : ℕ) (hE : c ≤ E) :
    f p.2 * (p.1.length ^ c + 1) ≤ 2 * (f p.2 * (p.1.length + 1) ^ E) := by
  calc f p.2 * (p.1.length ^ c + 1) ≤ f p.2 * (2 * (p.1.length + 1) ^ E) :=
        Nat.mul_le_mul_left _ ((pow_succ_le _ _).trans
          (Nat.mul_le_mul_left _ (succ_pow_mono _ hE)))
    _ = 2 * (f p.2 * (p.1.length + 1) ^ E) := by ring

theorem fpt_bool_aux {Q1 Q2 : Set (List Bool × ℕ)} (h1 : Q1 ∈ FPTset) (h2 : Q2 ∈ FPTset)
    (P : Prop → Prop → Prop) (op : Bool → Bool → Bool)
    (hop : ∀ a b : Bool, P (a = true) (b = true) ↔ op a b = true) :
    {p | P (p ∈ Q1) (p ∈ Q2)} ∈ FPTset := by
  obtain ⟨f1, c1, w1⟩ := h1
  obtain ⟨f2, c2, w2⟩ := h2
  refine fpt_of_bound (fun k => 2 * f1 k + 2 * f2 k + 44 * (Nat.bits k).length + 95) (c1 + c2 + 1)
    (within_bool encFPT Q1 Q2 _ _ w1 w2 P op hop) (fun p => ?_)
  have a1 := fpt_bound (f := f1) (c := c1) p (c1 + c2 + 1) (by omega)
  have a2 := fpt_bound (f := f2) (c := c2) p (c1 + c2 + 1) (by omega)
  have hX1 : 1 ≤ (p.1.length + 1) ^ (c1 + c2 + 1) := Nat.one_le_pow _ _ (by omega)
  have hXn : p.1.length + 1 ≤ (p.1.length + 1) ^ (c1 + c2 + 1) := by
    calc p.1.length + 1 = (p.1.length + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := succ_pow_mono _ (by omega)
  have hs : (Nat.bits p.2).length ≤ (Nat.bits p.2).length * (p.1.length + 1) ^ (c1 + c2 + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have e : (2 * f1 p.2 + 2 * f2 p.2 + 44 * (Nat.bits p.2).length + 95) *
      (p.1.length + 1) ^ (c1 + c2 + 1) =
      2 * (f1 p.2 * (p.1.length + 1) ^ (c1 + c2 + 1)) +
      2 * (f2 p.2 * (p.1.length + 1) ^ (c1 + c2 + 1)) +
      44 * ((Nat.bits p.2).length * (p.1.length + 1) ^ (c1 + c2 + 1)) +
      95 * (p.1.length + 1) ^ (c1 + c2 + 1) := by ring
  rw [e, encFPT_length]
  omega

/-- **(a)** Closure under intersection. -/
theorem fpt_inter {Q1 Q2 : Set (List Bool × ℕ)} (h1 : Q1 ∈ FPTset) (h2 : Q2 ∈ FPTset) :
    Q1 ∩ Q2 ∈ FPTset :=
  fpt_bool_aux h1 h2 (fun a b => a ∧ b) (· && ·) (fun a b => by simp)

/-- **(a)** Closure under union. -/
theorem fpt_union {Q1 Q2 : Set (List Bool × ℕ)} (h1 : Q1 ∈ FPTset) (h2 : Q2 ∈ FPTset) :
    Q1 ∪ Q2 ∈ FPTset :=
  fpt_bool_aux h1 h2 (fun a b => a ∨ b) (· || ·) (fun a b => by simp)

/-- **(a)** Closure under complement. -/
theorem fpt_compl {Q : Set (List Bool × ℕ)} (h : Q ∈ FPTset) : Qᶜ ∈ FPTset := by
  obtain ⟨f, c, w⟩ := h
  refine fpt_of_le (fun k => f k + 8) c (within_compl encFPT Q _ w) (fun p => ?_)
  have : 8 ≤ 8 * (p.1.length ^ c + 1) := by omega
  rw [Nat.add_mul]
  omega

/-- A polynomial is bounded by a constant times a power of the successor. -/
theorem poly_bound (q : Polynomial ℕ) :
    ∀ m : ℕ, q.eval m ≤ (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i) * (m + 1) ^ q.natDegree := by
  intro m
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  have hi' : i ≤ q.natDegree := by
    have := Finset.mem_range.mp hi
    omega
  exact (Nat.pow_le_pow_left (by omega) i).trans (succ_pow_mono m hi')

/-- **(b)** Polynomial time in the length of the code is fixed-parameter tractable. -/
theorem fpt_of_polyTime {Q : Set (List Bool × ℕ)} (h : DecidableInPolyTime encFPT Q) :
    Q ∈ FPTset := by
  obtain ⟨q, w⟩ := (decWithin_poly_iff encFPT Q).mpr h
  refine fpt_of_bound (fun k => (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i) *
    (2 * (Nat.bits k).length + 2) ^ q.natDegree) q.natDegree w (fun p => ?_)
  have h1 := poly_bound q (encFPT p).length
  have h2 : (encFPT p).length + 1 ≤ (2 * (Nat.bits p.2).length + 2) * (p.1.length + 1) := by
    rw [encFPT_length]
    nlinarith [Nat.zero_le ((Nat.bits p.2).length * p.1.length)]
  calc q.eval (encFPT p).length
      ≤ (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i) *
          ((encFPT p).length + 1) ^ q.natDegree := h1
    _ ≤ (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i) *
          ((2 * (Nat.bits p.2).length + 2) * (p.1.length + 1)) ^ q.natDegree :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = _ := by rw [mul_pow]; ring

/-- **(c)** Closure under parameterized reductions. The map `g` sends `(x, k)` to `(x', k')` with
`k' ≤ h k` and `|x'| ≤ h k * (|x| ^ d + 1)`, and is computed within `h k * (|x| ^ d + 1)` steps. -/
theorem fpt_reduction {Q' : Set (List Bool × ℕ)} (hQ' : Q' ∈ FPTset)
    (g : List Bool × ℕ → List Bool × ℕ) (h : ℕ → ℕ) (d : ℕ) (Tg : List Bool × ℕ → ℕ)
    (hg : ComputableWithin encFPT encFPT g Tg)
    (hT : ∀ p, Tg p ≤ h p.2 * (p.1.length ^ d + 1))
    (hk : ∀ p, (g p).2 ≤ h p.2)
    (hx : ∀ p, (g p).1.length ≤ h p.2 * (p.1.length ^ d + 1)) :
    {p | g p ∈ Q'} ∈ FPTset := by
  obtain ⟨f', c', w'⟩ := hQ'
  have hdec := within_dec encFPT encFPT g Q' Tg _ hg w'
  refine fpt_of_bound (fun k => 2 * h k + 2 * (4 * h k + 1) + 2 +
    2 * ((∑ j ∈ Finset.range (h k + 1), f' j) * (2 * h k + 1) ^ c')) (d + d * c') hdec (fun p => ?_)
  set n := p.1.length with hn
  set X := (n + 1) ^ (d + d * c') with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hXd : (n + 1) ^ d ≤ X := succ_pow_mono n (by omega)
  have hXdc : (n + 1) ^ (d * c') ≤ X := succ_pow_mono n (by omega)
  have b0 : n ^ d + 1 ≤ 2 * X := (pow_succ_le n d).trans (Nat.mul_le_mul_left _ hXd)
  -- the map
  have t1 : Tg p ≤ 2 * (h p.2 * X) := by
    calc Tg p ≤ h p.2 * (n ^ d + 1) := hT p
      _ ≤ h p.2 * (2 * X) := Nat.mul_le_mul_left _ b0
      _ = 2 * (h p.2 * X) := by ring
  -- the length of the image
  have x1 : (g p).1.length ≤ 2 * (h p.2 * (n + 1) ^ d) := by
    calc (g p).1.length ≤ h p.2 * (n ^ d + 1) := hx p
      _ ≤ h p.2 * (2 * (n + 1) ^ d) := Nat.mul_le_mul_left _ (pow_succ_le n d)
      _ = 2 * (h p.2 * (n + 1) ^ d) := by ring
  have hd1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have x2 : (g p).1.length + 1 ≤ (2 * h p.2 + 1) * (n + 1) ^ d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have hhX : h p.2 * (n + 1) ^ d ≤ h p.2 * X := Nat.mul_le_mul_left _ hXd
  have t2 : 2 * (encFPT (g p)).length + 2 ≤ 2 * ((4 * h p.2 + 1) * X) + 2 * X := by
    rw [encFPT_length]
    have s1 := (bits_length_le (g p).2).trans (hk p)
    have s2 : h p.2 ≤ h p.2 * X := Nat.le_mul_of_pos_right _ (by omega)
    have e : (4 * h p.2 + 1) * X = 4 * (h p.2 * X) + X := by ring
    rw [e]
    omega
  -- the decision
  have f1 : f' (g p).2 ≤ ∑ j ∈ Finset.range (h p.2 + 1), f' j :=
    Finset.single_le_sum (f := f') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk p)))
  have x3 : (g p).1.length ^ c' + 1 ≤ 2 * ((2 * h p.2 + 1) ^ c' * X) := by
    calc (g p).1.length ^ c' + 1 ≤ 2 * ((g p).1.length + 1) ^ c' := pow_succ_le _ _
      _ ≤ 2 * ((2 * h p.2 + 1) * (n + 1) ^ d) ^ c' :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x2 _)
      _ = 2 * ((2 * h p.2 + 1) ^ c' * (n + 1) ^ (d * c')) := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 * ((2 * h p.2 + 1) ^ c' * X) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hXdc)
  have t3 : f' (g p).2 * ((g p).1.length ^ c' + 1) ≤
      2 * ((∑ j ∈ Finset.range (h p.2 + 1), f' j) * (2 * h p.2 + 1) ^ c') * X := by
    calc f' (g p).2 * ((g p).1.length ^ c' + 1)
        ≤ (∑ j ∈ Finset.range (h p.2 + 1), f' j) * (2 * ((2 * h p.2 + 1) ^ c' * X)) :=
          Nat.mul_le_mul f1 x3
      _ = _ := by ring
  have e : (2 * h p.2 + 2 * (4 * h p.2 + 1) + 2 +
      2 * ((∑ j ∈ Finset.range (h p.2 + 1), f' j) * (2 * h p.2 + 1) ^ c')) * X =
      2 * (h p.2 * X) + 2 * ((4 * h p.2 + 1) * X) + 2 * X +
      2 * ((∑ j ∈ Finset.range (h p.2 + 1), f' j) * (2 * h p.2 + 1) ^ c') * X := by ring
  show Tg p + (2 * (encFPT (g p)).length + 2) + f' (g p).2 * ((g p).1.length ^ c' + 1) ≤ _
  rw [e]
  omega

end SP271

#print axioms SP271.fpt_inter
#print axioms SP271.fpt_compl
#print axioms SP271.fpt_of_polyTime
#print axioms SP271.fpt_reduction
#print axioms SP271.fpt_of_bound

-- End of machine-kit/SP271/FPT.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_343ca06d
