import SP271.Scan

/-
  machine-kit/SP271/Census.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_fe106989.
-/

/-!
# The census decider

Input `pr x w`. With `n = |x| - 1`: split `w` at `2 ^ n` into a table and a slot area; scan the table with the
row counter starting at zero, the down-counter starting at `x`, and the length bound
`min (2 ^ (n ^ k)) |w| + k`. Accept when the split succeeded, every positive row passed and the
down-counter reached zero.
-/

namespace SP271

open PEqualNP.Library SP271.Machines

variable (fR : List Bool × List Bool → Bool) (k : ℕ)

/-- The first split: counter width `|x| - 1`. -/
def S1f (z : List Bool) : List Bool :=
  step1^[(sndS z).length] (pr [false] (pr ((fstS z).tail.map (fun _ => false)) (pr (sndS z) [])))

/-- The second split: counter width `(|x| - 1) ^ k`. -/
def S2f (z : List Bool) : List Bool :=
  step1^[(sndS z).length] (pr [false]
    (pr ((List.replicate ((fstS z).tail.length ^ k) true).map (fun _ => false)) (pr (sndS z) [])))

/-- The table. -/
def Tf (z : List Bool) : List Bool := (sndS (sndS (sndS (S1f z)))).reverse

/-- The length bound, in unary. -/
def Bdf (z : List Bool) : List Bool := sndS (sndS (sndS (S2f k z))) ++ List.replicate k true

/-- The scan. -/
def S3f (z : List Bool) : List Bool :=
  (step2 fR)^[(Tf z).length] (enc2 (Tf z) (fstS (sndS (sndS (S1f z))))
    ((fstS z).tail.map (fun _ => false)) (fstS z) true (Bdf k z))

/-- The decision on the string code. -/
def cdecS (z : List Bool) : Bool :=
  (fstS (S1f z)).headD false &&
    ((fstS (sndS (sndS (sndS (sndS (S3f fR k z)))))).headD false &&
      isZeroS (fstS (sndS (sndS (sndS (S3f fR k z))))))

theorem PT.cdecS (hR : ComputableInPolyTime encodePair Computability.encodeBool fR) :
    PT (fun z => [SP271.cdecS fR k z]) := by
  have hx : PT (fun z => fstS z) := PT.fst
  have hw : PT (fun z => sndS z) := PT.snd
  have hS1 : PT S1f := PT.split (PT.tail.comp hx) hw
  have hS2 : PT (S2f k) := PT.split (PT.pow (PT.tail.comp hx) k) hw
  have hT : PT Tf := PT.reverse.comp (PT.snd.comp (PT.snd.comp (PT.snd.comp hS1)))
  have hBd : PT (Bdf k) :=
    PT.append (PT.snd.comp (PT.snd.comp (PT.snd.comp hS2))) (PT.const (List.replicate k true))
  have hSl : PT (fun z => fstS (sndS (sndS (S1f z)))) := PT.fst.comp (PT.snd.comp (PT.snd.comp hS1))
  have hz : PT (fun z => (fstS z).tail.map (fun _ => false)) :=
    (PT.map (fun _ => false)).comp (PT.tail.comp hx)
  have hinit : PT (fun z => enc2 (Tf z) (fstS (sndS (sndS (S1f z))))
      ((fstS z).tail.map (fun _ => false)) (fstS z) true (Bdf k z)) :=
    PT.pair hT (PT.pair hSl (PT.pair hz (PT.pair hx (PT.pair (PT.const [true]) hBd))))
  have hS3 : PT (S3f fR k) := PT.iter_const (PT.step2 fR hR) 5 (step2_length fR) hinit hT
  have hr3 : PT (fun z => sndS (sndS (sndS (S3f fR k z)))) :=
    PT.snd.comp (PT.snd.comp (PT.snd.comp hS3))
  exact PT.and (PT.head.comp (PT.fst.comp hS1))
    (PT.and (PT.head.comp (PT.fst.comp (PT.snd.comp hr3))) (PT.isZeroS.comp (PT.fst.comp hr3)))

/-- The length bound used by the scan. -/
def bdOf (n : ℕ) (w : List Bool) : List Bool :=
  (splitPow (n ^ k) w).2.2 ++ List.replicate k true

theorem bdOf_length (n : ℕ) (w : List Bool) :
    (bdOf k n w).length = min (2 ^ (n ^ k)) w.length + k := by
  unfold bdOf
  by_cases h : 2 ^ (n ^ k) ≤ w.length
  · rw [splitPow_ge _ _ h]; simp [h]
  · rw [splitPow_lt _ _ (by omega)]; simp; omega

/-- What the decision means. -/
theorem cdecS_iff (x w : List Bool) :
    cdecS fR k (pr x w) = true ↔ 2 ^ x.tail.length ≤ w.length ∧
      (run2 fR (bdOf k x.tail.length w) (w.take (2 ^ x.tail.length)) (w.drop (2 ^ x.tail.length))
        (x.tail.map (fun _ => false)) x).1 = true ∧
      isZeroS (run2 fR (bdOf k x.tail.length w) (w.take (2 ^ x.tail.length))
        (w.drop (2 ^ x.tail.length)) (x.tail.map (fun _ => false)) x).2 = true := by
  obtain ⟨y1, h1⟩ := split_run x.tail w
  obtain ⟨y2, h2⟩ := split_run (List.replicate (x.tail.length ^ k) true) w
  simp only [List.length_replicate] at h2
  have e1 : S1f (pr x w) = pr [(splitPow x.tail.length w).1]
      (pr y1 (pr (splitPow x.tail.length w).2.1 (splitPow x.tail.length w).2.2)) := by
    simp only [S1f, fstS_pr, sndS_pr]
    exact h1
  have e2 : Bdf k (pr x w) = bdOf k x.tail.length w := by
    simp only [Bdf, S2f, fstS_pr, sndS_pr, bdOf]
    rw [h2]
    simp
  by_cases hge : 2 ^ x.tail.length ≤ w.length
  · have hs := splitPow_ge _ _ hge
    rw [hs] at e1
    have eT : Tf (pr x w) = w.take (2 ^ x.tail.length) := by simp [Tf, e1]
    obtain ⟨Sl', y', h3⟩ := step2_iter fR (bdOf k x.tail.length w) (w.take (2 ^ x.tail.length))
      (w.drop (2 ^ x.tail.length)) (x.tail.map (fun _ => false)) x true
    have e3 : S3f fR k (pr x w) = enc2 [] Sl' y'
        (run2 fR (bdOf k x.tail.length w) (w.take (2 ^ x.tail.length)) (w.drop (2 ^ x.tail.length))
          (x.tail.map (fun _ => false)) x).2
        (true && (run2 fR (bdOf k x.tail.length w) (w.take (2 ^ x.tail.length))
          (w.drop (2 ^ x.tail.length)) (x.tail.map (fun _ => false)) x).1)
        (bdOf k x.tail.length w) := by
      simp only [S3f, eT, e1, e2, fstS_pr, sndS_pr]
      exact h3
    simp only [cdecS, e1, e3, enc2, fstS_pr, sndS_pr, List.headD_cons, Bool.true_and,
      Bool.and_eq_true]
    simp
    intro _ _
    simpa using hge
  · have hs := splitPow_lt _ _ (Nat.lt_of_not_ge hge)
    rw [hs] at e1
    simp [cdecS, e1]
    intro h
    exact absurd (by simpa using h) hge

/-- The census relation. -/
def Rc : Set (List Bool × List Bool) := {p | cdecS fR k (pr p.1 p.2) = true}

/-- The census relation is decidable in polynomial time when the underlying decider is. -/
theorem Rc_polyTime (hR : ComputableInPolyTime encodePair Computability.encodeBool fR) :
    DecidableInPolyTime encodePair (Rc fR k) := by
  refine ⟨fun p => cdecS fR k (pr p.1 p.2), fun _ => Iff.rfl, ?_⟩
  obtain ⟨c⟩ := cpt_comp cpt_mkpair (PT.cdecS fR k hR)
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

end SP271

#print axioms SP271.PT.cdecS
#print axioms SP271.cdecS_iff
#print axioms SP271.Rc_polyTime

-- End of machine-kit/SP271/Census.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_fe106989
