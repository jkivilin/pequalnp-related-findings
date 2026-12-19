
open Lean Elab Command in
elab "#stmt_closure " id:ident : command => do
  let env ← getEnv
  let n := id.getId
  let some ci := env.find? n | throwError "no {n}"
  let mut todo : Array Name := ci.type.getUsedConstants
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if (env.getModuleIdxFor? c).isSome then continue
    let some d := env.find? c | continue
    let r ← findDeclarationRanges? c
    let line := r.map (·.range.pos.line)
    let kind := match d with
      | .defnInfo _ => "def" | .thmInfo _ => "thm" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec" | .axiomInfo _ => "AXIOM" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
    out := out.push s!"{kind} {c} line {line}"
    match d with
    | .thmInfo _ => pure ()
    | _ =>
      todo := todo ++ d.type.getUsedConstants
      if let some v := d.value? then todo := todo ++ v.getUsedConstants
      if let .inductInfo ii := d then todo := todo ++ ii.ctors.toArray
      if let .ctorInfo cc := d then todo := todo.push cc.induct
  logInfo m!"{(String.intercalate "\n" (out.qsort (· < ·)).toList)}"

#check 0



#check 1



#check 2



#check 3

/-- Non-vacuity sanity: a one-line refutation for the degenerate instance b = 1 (empty clause). -/
theorem nonempty_b1 (q : ℕ) [NeZero q] (hq : (1 : ZMod q) ≠ 0) (p : ℕ) :
    Nonempty (SP363.Refutation p
      (SP362.tseitin (SP364.Gb 1) q (SP362B.toO (SP364.lexOrient 1)) (fun _ => 1)) Empty) := by
  have hE : IsEmpty (SP364.Gb 1).edgeSet := by
    constructor
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have : x = y := Subsingleton.elim x y
      subst this
      exact (SP364.Gb 1).irrefl ((SimpleGraph.mem_edgeSet _).1 he)
  have hI : SP362.incE (SP364.Gb 1) ((0 : Fin 1), (0 : Fin 1)) = ∅ := by
    unfold SP362.incE; simp
  refine ⟨⟨[SP363.Fm.bot], ?_, ⟨_, rfl, SP363.Fm.Eqv.refl _⟩⟩⟩
  refine SP363.Valid.snoc (L := []) SP363.Valid.nil ?_
  refine SP363.Step.init ∅ ?_ ?_
  · right; right
    refine ⟨((0 : Fin 1), (0 : Fin 1)), fun _ => 0, ?_, ?_⟩
    · rw [hI]; simpa using hq.symm
    · unfold SP362.vertexCl; rw [hI]; rfl
  · unfold SP363.clauseFm SP363.Fm.bot; simp; exact SP363.Fm.Eqv.refl _

#print axioms nonempty_b1

-- sanity: small G_b facts
example : (SP364.Gb 3).Adj ((0 : Fin 3), (1 : Fin 3)) ((1 : Fin 3), (0 : Fin 3)) := by decide
example : ¬ (SP364.Gb 3).Adj ((0 : Fin 3), (0 : Fin 3)) ((0 : Fin 3), (0 : Fin 3)) := by decide
example : (SP364.lexOrient 3).r ((0 : Fin 3), (2 : Fin 3)) ((2 : Fin 3), (0 : Fin 3)) := by decide
example : (SP364.Gb 3).edgeFinset.card = 9 := by decide
