# SP365 done

The proof system is our reading of Section 2.2 of an unrefereed paper; fresh variables are free atoms.

Start 2026-12-18 18:52:43 UTC, end 2026-12-18 20:22:53 UTC (PROGRESS.md). Mathlib only; no sorry,
native_decide, axiom or opaque after the verbatim 364 prefix (checked by grep); every printed
axiom list is a subset of [propext, Classical.choice, Quot.sound].

## Files

| file | lines | compile | axiom prints |
|---|---|---|---|
| lean/Haar.lean (part H) | 16492 | 0 errors, 30 s, 8.2 GB, logs/Haar.log | 209, all standard |
| lean/Gap.lean (parts H, G) | 17997 | 0 errors, 31 s, 8.4 GB, logs/Gap.log | 235, all standard |
| lean/Final.lean (parts H, G, N) | 18704 | 0 errors, 32 s, 8.6 GB, logs/Final.log | 251, all standard |

Each file is 364's GUEChain.lean verbatim (`cmp` of the prefix: identical), a marker line, then the
SP365 parts; sha256 in `lean/*.sha256`. Built by `tools/build.py` from `scratch/*.lean`. Compiled with
`fate run --mem 14G --name sp365 -- nice lake env lean`. 364's definitions and statements are
unchanged; the new theorems prove 364's propositions themselves.

## Statements

```lean
theorem SP365.hypHaar (b : ℕ) (hb : 2 ≤ b) : HypHaar b hb

def SP365.pBad (b : ℕ) (η : ℝ) : ℝ :=
  b * (2 * Real.exp (-(b * η ^ 2 / 18)) + 2 * Real.exp (-(b * η ^ 2 / 9)))
def SP365.gapDelta (b : ℕ) (gap η : ℝ) : ℝ :=
  2 * gap * (3 * b * η / 4 + b * Real.sqrt ((2 * η + gap) + 1 / (b * (2 * η + gap)))
    + 2 / (2 * η + gap) + b * pBad b η + b ^ 2 * pBad b η / (4 * η))
theorem SP365.hypGap (b : ℕ) (hb : 2 ≤ b) {gap η : ℝ} (hgap : 0 < gap) (hη : 0 < η) :
    HypGap b hb gap (gapDelta b gap η)

-- N2: no hypotheses but numbers; b0 = 10^160
theorem SP365.tseitin_Gb_lower (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 3) (b : ℕ)
    (hb : 10 ^ 160 ≤ b) (p : ℕ) [Fact p.Prime] (hpq : ¬ p ∣ q) (chg : Fin b × Fin b → ZMod q)
    {Fr : Type} (R : SP363.Refutation p (SP362.tseitin (Gb b) q (SP362B.toO (lexOrient b)) chg) Fr)
    (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    ⌊(b : ℝ) ^ ((7 : ℝ) / 80) / (2 * 10 ^ 11)⌋₊
      < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d

-- size form (exact inversion), same hypotheses
theorem SP365.tseitin_Gb_size ... :
    Real.exp (((((⌊(b : ℝ) ^ ((7 : ℝ) / 80) / (2 * 10 ^ 11)⌋₊ : ℕ) : ℝ) / (100 * (p + 1)))
        ^ ((d : ℝ)⁻¹) / (p - 1) - 1) / 4) < 4 * R.size + 4

-- non-emptiness
theorem SP365.tseitin_Gb_unsat (q : ℕ) [NeZero q] (b : ℕ) (chg : Fin b × Fin b → ZMod q)
    (hchg : ∑ v, chg v ≠ 0) (σ : SP362.TVar (Gb b) q → Bool) :
    ¬ ∀ C ∈ SP362.tseitin (Gb b) q (SP362B.toO (lexOrient b)) chg, ∃ l ∈ C, σ l.1 = l.2
```

`tseitin_Gb_lower` applies 364's `gb_chain_F2` with `hypGap`, `hypHaar` and the family of
NOTES.md "Part N" (y = b^(1/80): gap = y^-63, η = y^-38, mu = y^-71, eps0 = 1/(15y), r2 = y,
K = ⌈b/100⌉, L = ⌊y^7/(2·10^11)⌋; `delocNum_gen`, `gbNum_gen`, `budget_gen` prove DelocNum, GbNum and
the budget ≤ 1/2; the budget is proved as ≤ 0.14). L(10^160) = 500.

## Remaining hypotheses

None. HypHaar and HypGap are discharged; the final theorem's hypotheses are q ∈ {2,3}, p prime with
p ∤ q, b ≥ 10^160, d ≥ 1 and depth ≤ d.

## Not done / not claimed

- Existence of refutations is not proved: for a charge with Σ ≠ 0 the CNF is unsatisfiable
  (`tseitin_Gb_unsat`), but completeness of the proof system is not formalized, so the theorem is a
  bound for every refutation that exists. For Σ = 0 the CNF on the connected G_b is satisfiable and
  has no refutation (364's comment; via 363's `no_refutation_of_sat`); not re-proved here.
- The numeric bounds are crude (NOTES.md, "Part N"); b0 = 10^160 is not optimized.
- One `set_option maxRecDepth 10000 in` (on `tseitin_Gb_lower`) and the linter
  `constructorNameAsVariable` switched off from part N2 on: elaboration of `hypGap` at gap = 1/y^63
  unfolds `y ^ 63` past the default depth. No effect on what is proved.

## N3: comparison with Xiao's Theorem 1.1

Xiao (Section 6 reading of constants): b < (48(p−1)(⌊log2 S⌋ + 2))^(100d) for b ≥ 10^6000, i.e.
⌊log2 S⌋ + 2 > b^(1/(100d)) / (48(p−1)).
Ours (q ∈ {2,3}): b ≥ 10^160 and 4 ln(4S+4) + 1 > (L/(100(p+1)))^(1/d)/(p−1) with
L = ⌊b^(7/80)/(2·10^11)⌋, i.e. log S ≳ b^(0.0875/d) / (4(p−1)(2·10^13(p+1))^(1/d)).
The exponent of b is 7/(80d) against 1/(100d) (8.75 times larger) with a worse constant
(2·10^13(p+1))^(1/d); at b = 10^6000, d = 1, p = 2 ours gives ln S ≳ 10^510 against Xiao's
log2 S ≳ 10^58. Ours starts at b = 10^160 instead of 10^6000. Both are statements about the same
formula family on G_b; ours is checked in Lean in our reading of the proof system and only for
q ∈ {2, 3} (the cases 364's chain covers).

## Findings

- Appendix B, p. 15, B11: "≤ 2b Eλ1" should read (b/2) Eλ1; the proof's next step uses the latter.
  Marked for a second reader; no conclusion about the paper drawn from it.
- Every other step of Appendix B went through (with the changes of route listed in NOTES.md).

## Erratum (nightly review 2026-12-20)
The remark that Xiao p. 15 (B11) misprints "2b E lambda_1" for (b/2) E lambda_1 is withdrawn. The PDF prints (b/2) E lambda_1 as a small stacked fraction; "2b" came from text extraction (pdftotext). Nothing else changes.

File names: the archived Lean is lean/TseitinGb.lean (watermarked from Final.lean) with SHA256SUMS; the per-part files and *.sha256 named above are in the workdir only.
