
-- ===== rev365b checks (appended) =====
set_option autoImplicit false

-- independent restatement, no namespaces opened
example (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 3) (b : ℕ) (hb : 10 ^ 160 ≤ b)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ p ∣ q) (chg : Fin b × Fin b → ZMod q) {Fr : Type}
    (R : SP363.Refutation p
      (SP362.tseitin (SP364.Gb b) q (SP362B.toO (SP364.lexOrient b)) chg) Fr)
    (d : ℕ) (hd : 1 ≤ d) (hdepth : SP363.Refutation.depth R ≤ d) :
    Nat.floor ((b : ℝ) ^ ((7 : ℝ) / 80) / (2 * 10 ^ 11))
      < 100 * (p + 1) * ((p - 1) *
          Nat.ceil (4 * Real.log (4 * ((SP363.Refutation.size R : ℕ) : ℝ) + 4))) ^ d :=
  SP365.tseitin_Gb_lower q hq2 hq3 b hb p hpq chg R d hd hdepth

-- HypHaar / HypGap are 364's
example (b : ℕ) (hb : 2 ≤ b) : SP364.HypHaar b hb := SP365.hypHaar b hb
example (b : ℕ) (hb : 2 ≤ b) {gap η : ℝ} (hg : 0 < gap) (hη : 0 < η) :
    SP364.HypGap b hb gap (SP365.gapDelta b gap η) := SP365.hypGap b hb hg hη

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some ci := env.find? `SP365.tseitin_Gb_lower | throwError "missing"
  let isOurs (n : Name) : Bool :=
    let s := n.toString
    s.startsWith "SP36"
  let mut todo : Array Name := ci.type.getUsedConstants
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if !isOurs n then continue
    match env.find? n with
    | none => out := out.push s!"{n} (missing)"
    | some c =>
      let kind := match c with
        | .defnInfo _ => "def" | .thmInfo _ => "thm" | .inductInfo _ => "ind"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "AXIOM"
        | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "quot"
      out := out.push s!"{kind} {n}"
      todo := todo ++ c.type.getUsedConstants
      match c with
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | .inductInfo i => todo := todo ++ i.ctors.toArray
      | _ => pure ()
  for s in out.qsort (· < ·) do
    logInfo s
