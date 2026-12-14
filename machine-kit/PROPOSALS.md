# 271: proposal texts

Each statement uses only Mathlib and PEqualNP.Defs notions. Each proof file in `handin/` is a single file that
imports Mathlib and the PEqualNP.Defs modules it needs, compiles with no errors, and ends with `#print axioms`
(propext, Classical.choice, Quot.sound). Theorem names are mine; rename as the opened task requires.
The references to Discussions threads are from the project brief; I have not read the threads.

Suggested order of usefulness: 1, 2, 3 (the per-input family, where nothing existed), then 4, 5, 6.

## 1. Boolean closure of DecidableWithin with explicit times

Two sets decided by per-input-bounded machines: their intersection and union are decided within the two times added plus 22 |code| + 51 steps, and a complement within 8 more steps. One machine duplicates the input, runs both deciders and combines the two answer bits.

Gap and place: #222679 (nothing in the imports closes DecidableWithin). Fits under 76f048ce4846 or its parent, and next to f9b4d971613f.

Proof file: `handin/prop1_within_bool.lean`

```lean
theorem SP271.prop_within_bool {α : Type} (ea : α → List Bool) (S1 S2 : Set α) (T1 T2 : α → ℕ)
    (h1 : PEqualNP.CircuitLowerBounds.DecidableWithin ea S1 T1)
    (h2 : PEqualNP.CircuitLowerBounds.DecidableWithin ea S2 T2) :
    PEqualNP.CircuitLowerBounds.DecidableWithin ea (S1 ∩ S2)
        (fun a => T1 a + T2 a + 22 * (ea a).length + 51) ∧
      PEqualNP.CircuitLowerBounds.DecidableWithin ea (S1 ∪ S2)
        (fun a => T1 a + T2 a + 22 * (ea a).length + 51) ∧
      PEqualNP.CircuitLowerBounds.DecidableWithin ea S1ᶜ (fun a => T1 a + 8)
```

## 2. Composition for ComputableWithin, decision after a computation, monotonicity

If f is computed within T1 and g within T2, then g after f is computed within T1(a) + 2 |code of f a| + 2 + T2(f a); the same bound decides {a | f a in S}; and a time bound may be enlarged.

Gap and place: #222679 and #222683. Same place as proposal 1. This is the Glue file accepted inline in f9b4d971613f, now on the Defs closure.

Proof file: `handin/prop2_within_comp.lean`

```lean
theorem SP271.prop_within_comp {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool)
    (ec : γ → List Bool) (f : α → β) (g : β → γ) (S : Set β) (T1 : α → ℕ) (T2 : β → ℕ)
    (h1 : PEqualNP.CircuitLowerBounds.ComputableWithin ea eb f T1) :
    (PEqualNP.CircuitLowerBounds.ComputableWithin eb ec g T2 →
      PEqualNP.CircuitLowerBounds.ComputableWithin ea ec (fun a => g (f a))
        (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a))) ∧
    (PEqualNP.CircuitLowerBounds.DecidableWithin eb S T2 →
      PEqualNP.CircuitLowerBounds.DecidableWithin ea {a | f a ∈ S}
        (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a))) ∧
    (∀ T1' : α → ℕ, (∀ a, T1 a ≤ T1' a) →
      PEqualNP.CircuitLowerBounds.ComputableWithin ea eb f T1')
```

## 3. The per-input notions with a bound in the code length are the notions of Defs.Base

DecidableWithin with a polynomial (or any function t) of the code length is DecidableInPolyTime (or DecidableInTime t), and the same for ComputableWithin. Four equivalences, each immediate from the definitions but needed whenever the two families meet.

Gap and place: #222683 (per-input bridge). Fits under any task that states one family and uses the other.

Proof file: `handin/prop3_bridge.lean`

```lean
theorem SP271.prop_bridge {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (S : Set α) (t : ℕ → ℕ) :
    ((∃ p : Polynomial ℕ, PEqualNP.CircuitLowerBounds.DecidableWithin ea S
        (fun a => p.eval (ea a).length)) ↔ PEqualNP.Library.DecidableInPolyTime ea S) ∧
    (PEqualNP.CircuitLowerBounds.DecidableWithin ea S (fun a => t (ea a).length) ↔
      PEqualNP.Library.DecidableInTime ea S t) ∧
    ((∃ p : Polynomial ℕ, PEqualNP.CircuitLowerBounds.ComputableWithin ea eb f
        (fun a => p.eval (ea a).length)) ↔ PEqualNP.Library.ComputableInPolyTime ea eb f) ∧
    (PEqualNP.CircuitLowerBounds.ComputableWithin ea eb f (fun a => t (ea a).length) ↔
      PEqualNP.Library.ComputableInTime ea eb f t)
```

## 4. Boolean closure of polynomial-time relations on encodePair, and of P

Intersection, union and complement of polynomial-time decidable sets of pairs (the verifier relations of NP and NEXP in Defs.Classes), and of languages in P.

Gap and place: #222645 and the NEXP verifier constructions under 68e508f7b504. Two theorems in one file; propose separately if one statement per task is required.

Proof file: `handin/prop4_closure.lean`

```lean
theorem SP271.prop_pair_closure (R1 R2 : Set (List Bool × List Bool))
    (h1 : PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R1)
    (h2 : PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R2) :
    PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair (R1 ∩ R2) ∧
      PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair (R1 ∪ R2) ∧
      PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R1ᶜ

theorem SP271.prop_P_closure (L1 L2 : Language Bool) (h1 : L1 ∈ PEqualNP.Library.P)
    (h2 : L2 ∈ PEqualNP.Library.P) :
    L1 ⊓ L2 ∈ PEqualNP.Library.P ∧ L1 + L2 ∈ PEqualNP.Library.P ∧ L1ᶜ ∈ PEqualNP.Library.P
```

## 5. Composition, pairing and bounded iteration for ComputableInPolyTime

Polynomial-time functions compose (any alphabets); two functions of one string can be paired; and g applied |u| times to y is polynomial-time in the pair (y, u) when g lengthens its argument by at most a measure that g does not increase and that is linear in the length. The iteration embeds an arbitrary machine as the loop body.

Gap and place: #222679 (running a black-box decider inside a loop). The three machines are those of pequalnp-proofs main (Library/Machines: ComposeRun, Pairing, IterMeasure), restated over Defs; credit them.

Proof file: `handin/prop5_comp_pair_iter.lean`

```lean
theorem SP271.prop_comp_pair_iter :
    (∀ {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (ec : γ → List γΓ)
        (f : α → β) (g : β → γ),
      PEqualNP.Library.ComputableInPolyTime ea eb f →
      PEqualNP.Library.ComputableInPolyTime eb ec g →
      PEqualNP.Library.ComputableInPolyTime ea ec (fun a => g (f a))) ∧
    (∀ f g : List Bool → List Bool,
      PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f →
      PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g →
      PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) PEqualNP.Library.encodePair
        (fun x => (f x, g x))) ∧
    (∀ (g : List Bool → List Bool) (m : List Bool → ℕ) (a : ℕ),
      PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g →
      (∀ y, m (g y) ≤ m y) → (∀ y, (g y).length ≤ y.length + m y) →
      (∀ y, m y ≤ a * y.length + a) →
      PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair (fun x : List Bool => x)
        (fun p : List Bool × List Bool => g^[p.2.length] p.1))
```

## 6. Every finite-state transducer on bits is computed within 2|x| + 3 steps

A finite-state transducer reading a bit string and writing up to two bits per step and one at the end, with its output written by List.foldl, is ComputableWithin 2 |x| + 3. A ready source of TM2OutputsInTime witnesses for parsers, counters and bit maps.

Gap and place: #222679 (nothing produces TM2OutputsInTime witnesses). The transducer machine is from pequalnp-proofs main (Library/Machines/Transducer); credit it.

Proof file: `handin/prop6_transducer.lean`

```lean
theorem SP271.prop_transducer {Q : Type} [Fintype Q]
    (δ : Q → Bool → Q × Option Bool × Option Bool) (fin : Q → Option Bool) (q₀ : Q) :
    PEqualNP.CircuitLowerBounds.ComputableWithin (fun x : List Bool => x) (fun x : List Bool => x)
      (fun l : List Bool =>
        (l.foldl (fun (s : Q × List Bool) (a : Bool) =>
            ((δ s.1 a).1, s.2 ++ (δ s.1 a).2.1.toList ++ (δ s.1 a).2.2.toList)) (q₀, [])).2 ++
          (fin (l.foldl (fun (s : Q × List Bool) (a : Bool) =>
            ((δ s.1 a).1, s.2 ++ (δ s.1 a).2.1.toList ++ (δ s.1 a).2.2.toList)) (q₀, [])).1).toList)
      (fun l => 2 * l.length + 3)
```

# FPT toolkit (added after the coordinator's second request)

Module `SP271/FPT.lean` (`FPTset`, `fpt_inter`, `fpt_union`, `fpt_compl`, `fpt_of_polyTime`, `fpt_of_bound`, `fpt_of_le`,
`fpt_reduction`). The proposal statements below write the class out inline over Defs.

## 7. FPT is closed under intersection, union and complement

Instances (x, k) are coded as encodeNat k ++ x, and a set is fixed-parameter tractable when one machine decides it within f(k) * (|x|^c + 1) steps for some f and c. Two such sets have FPT intersection and union, and an FPT set has an FPT complement.

Gap and place: For the re-cut of 76f048ce4846 and 86344a586287 into graph-only pieces. The class is written out inline because Defs has no name for it; I took its shape from the coordinator's description of a public attempt and have not seen the task's own statement.

Proof file: `handin/prop7_fpt_closure.lean`

```lean
theorem SP271.prop_fpt_closure (Q1 Q2 : Set (List Bool × ℕ))
    (h1 : ∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q1
      (fun p => f p.2 * (p.1.length ^ c + 1)))
    (h2 : ∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q2
      (fun p => f p.2 * (p.1.length ^ c + 1))) :
    (∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) (Q1 ∩ Q2)
      (fun p => f p.2 * (p.1.length ^ c + 1))) ∧
    (∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) (Q1 ∪ Q2)
      (fun p => f p.2 * (p.1.length ^ c + 1))) ∧
    (∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q1ᶜ
      (fun p => f p.2 * (p.1.length ^ c + 1)))
```

## 8. Two ways into FPT: polynomial time, and a bound of the form A(k) * (|x| + 1)^e

A set decidable in polynomial time in the length of the code is FPT. And a decider within A(k) * (|x| + 1)^e steps gives FPT; this form is closed under sums and products, so a graph-only piece can add up its costs and convert once.

Gap and place: Same place as proposal 7.

Proof file: `handin/prop8_fpt_intro.lean`

```lean
theorem SP271.prop_fpt_intro (Q : Set (List Bool × ℕ)) :
    (PEqualNP.Library.DecidableInPolyTime
        (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q →
      ∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
        (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q
        (fun p => f p.2 * (p.1.length ^ c + 1))) ∧
    (∀ (T : List Bool × ℕ → ℕ) (A : ℕ → ℕ) (e : ℕ),
      PEqualNP.CircuitLowerBounds.DecidableWithin
        (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q T →
      (∀ p, T p ≤ A p.2 * (p.1.length + 1) ^ e) →
      ∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
        (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q
        (fun p => f p.2 * (p.1.length ^ c + 1)))
```

## 9. FPT is closed under parameterized reductions

If g maps (x, k) to (x', k') with k' <= h(k) and |x'| <= h(k) * (|x|^d + 1), is computed within h(k) * (|x|^d + 1) steps, and Q' is FPT, then the preimage of Q' under g is FPT. No monotonicity of h or of the bound of Q' is assumed.

Gap and place: Same place as proposal 7.

Proof file: `handin/prop9_fpt_reduction.lean`

```lean
theorem SP271.prop_fpt_reduction (Q' : Set (List Bool × ℕ))
    (hQ' : ∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q'
      (fun p => f p.2 * (p.1.length ^ c + 1)))
    (g : List Bool × ℕ → List Bool × ℕ) (h : ℕ → ℕ) (d : ℕ) (Tg : List Bool × ℕ → ℕ)
    (hg : PEqualNP.CircuitLowerBounds.ComputableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1)
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) g Tg)
    (hT : ∀ p, Tg p ≤ h p.2 * (p.1.length ^ d + 1))
    (hk : ∀ p, (g p).2 ≤ h p.2)
    (hx : ∀ p, (g p).1.length ≤ h p.2 * (p.1.length ^ d + 1)) :
    ∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) {p | g p ∈ Q'}
      (fun p => f p.2 * (p.1.length ^ c + 1))
```

## 10. Polynomial time has polynomial-size circuits (languages and pair relations)

P is inside PPoly; a polynomial-time relation on encodePair has fan-in-two circuits of polynomial size on the concatenated inputs x ++ w for every pair of lengths; and DTIME(t) is inside SIZE(c (t + n + 1)^3). Three theorems in one file.

Gap and place: the first step of every derandomisation or Karp-Lipton style argument on Defs. The tableau construction is that of pequalnp-proofs main (Library/Helpers/Tableau*), ported; credit it. The substitution lemma and the pair form are new.

Upstream already has `P ⊆ PPoly`: `PEqualNP.CircuitLowerBounds.L006` and `PEqualNP.MetaComplexity.L005` in pequalnp-proofs. Only the pair-relation form (`pair_circuit`) and the DTIME(t) ⊆ SIZE bound are new here; this item is not proposed.

Proof file: `handin/prop10_circuits.lean`

```lean
theorem SP271.prop_P_sub_PPoly : PEqualNP.Library.P ⊆ PEqualNP.CircuitLowerBounds.PPoly

theorem SP271.prop_pair_circuit (R : Set (List Bool × List Bool))
    (hR : PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R) :
    ∃ c d : ℕ, ∀ n ℓ : ℕ, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ c * (n + ℓ + 1) ^ d ∧
      ∀ x w : List Bool, x.length = n → w.length = ℓ → (C.eval (x ++ w) = true ↔ (x, w) ∈ R)

theorem SP271.prop_dtime_size (t : ℕ → ℕ) (L : Language Bool)
    (hL : L ∈ PEqualNP.Library.DTIME t) :
    ∃ c : ℕ, L ∈ PEqualNP.CircuitLowerBounds.SIZE (fun n : ℕ => c * (t n + n + 1) ^ 3)
```
