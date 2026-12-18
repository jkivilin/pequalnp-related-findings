# SP362 DONE: Xiao's Lemma 4.2 in Lean, for any graph

Start 2026-12-18 17:06:36 EET, end 2026-12-18 17:43:14 EET (PROGRESS.md). Executor: Opus. All targets T1–T8 compiled.

This result is conditional on unproved spectral hypotheses about most labelings; Proposition 3.2 of Xiao's unrefereed paper is not formalized here.

## Files (compiled from pequalnp-proofs/lean with `fate run --mem 10G --name sp362 -- nice lake env lean`)

| File | Lines | Exit | Errors | #print axioms | Non-standard | Wall | sha256 |
|---|---|---|---|---|---|---|---|
| lean/Lemma42.lean | 1682 | 0 | 0 | 26 | 0 | 3.1 s | 9c771e978ac55c4a… |
| lean/TseitinLocalEval.lean | 6782 | 0 | 0 | 71 (65 from 361 + 6) | 0 | 9.8 s | 2da578ba913fcd05… |
| lean/TseitinLocalEvalQ2.lean | 3114 | 0 | 0 | 28 (22 from 361 + 6) | 0 | 5.9 s | 681b59077e9658b6… |

Every print is `[propext, Classical.choice, Quot.sound]`. No sorry, native_decide, axiom or opaque. All
three also compile with `-DautoImplicit=false`. Full hashes in `lean/*.sha256`, logs in `lean/*.log`.
The 361 prefixes are byte-identical to side-project361_workdir/lean/TheoremBCor.lean (lines 1–5056)
and TheoremACor.lean (lines 1–1388), checked with `diff`.

## Main statements

```lean
-- Lemma42.lean, namespace SP362; context: {ι} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
-- [DecidableRel G.Adj] (q) [NeZero q] (o : Orient ι) {K} [Field K] {ω : K} {s : ELab G q → ι → ZMod q}
theorem lemma42 (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q) (β : ι → ZMod q)
    (hs : XEquiv G q o s) {L D : ℕ} (hDL : D ≤ L) (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    (hhalf : (Fintype.card (ELab G q) : ℝ)
      ≤ 2 * ((univ.filter (fun x => XGood G q L s x)).card : ℝ)) :
    ∃ E : LocalEval K (Omega G q o → K) (tseitin G q o β) D,
      0 < Module.finrank K (Omega G q o → K) ∧
      Module.finrank K (Omega G q o → K) ≤ 2 * Module.finrank K E.U

-- TseitinLocalEval.lean, namespace SP362B (o : SP361.Orient ι, toO o its SP362 copy)
theorem tseitin_local_eval (hq : 3 ≤ q) (hG : G.Connected) (hn : 2 ≤ Fintype.card ι) (L : ℕ)
    (Ω : Finset (SP361.ELab G q)) {δS δF : ℝ} (hδF : 0 ≤ δF) (hδ : δS + δF ≤ 1 / 2)
    (hcard : (1 - δS) * (q : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, SP361.HypBe G q L δF (SP361.toQ G q o x))
    {K : Type} [Field K] {ω : K} (hω : IsPrimitiveRoot ω q) (β : ι → ZMod q) {D : ℕ}
    (hDL : D ≤ L) (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D) :
    ∃ E : SP362.LocalEval K (SP362.Omega G q (toO o) → K) (SP362.tseitin G q (toO o) β) D,
      0 < Module.finrank K (SP362.Omega G q (toO o) → K) ∧
      Module.finrank K (SP362.Omega G q (toO o) → K) ≤ 2 * Module.finrank K E.U

-- TseitinLocalEvalQ2.lean, namespace SP362B2
theorem tseitin_local_eval_q2 (o : SP362.Orient ι) (hG : G.Connected)
    (hn : 2 ≤ Fintype.card ι) (L : ℕ) (Ω : Finset (SP361A.ELab2 G))
    (hcard : (Fintype.card (SP361A.ELab2 G) : ℝ) ≤ 2 * Ω.card)
    (hΩ : ∀ x ∈ Ω, SP361A.HypA G L (SP361A.toLab G x))
    {K : Type} [Field K] {ω : K} (hω : IsPrimitiveRoot ω 2) (β : ι → ZMod 2) {D : ℕ}
    (hDL : D ≤ L) (hqD : 2 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) :
    ∃ E : SP362.LocalEval K (SP362.Omega G 2 o → K) (SP362.tseitin G 2 o β) D,
      0 < Module.finrank K (SP362.Omega G 2 o → K) ∧
      Module.finrank K (SP362.Omega G 2 o → K) ≤ 2 * Module.finrank K E.U
```

Also: `lemma42_L` (D = L), `lemma42_charP` (for a prime p ∤ q, a field of characteristic p
carrying the local evaluation), the operator identities `eq44`, `eq44_perm`, `eq44_pow_q`, `eq45`,
`eq46_orth/idem/sum/shift`, and `polyOp_order_indep` (the remark after Definition 3.1).

## Findings (details in NOTES.md §3)

- No step of the proof fails on a general graph with n ≥ 2, any orientation, any charge.
- Connectivity is implied by (4.1) for q ≥ 2 (`connected_of_XEquiv`). The total charge is unused.
- n ≥ 2 is needed: a one-vertex graph with β ≠ 0 satisfies all other hypotheses but has no such
  local evaluation (`one_vertex_counterexample`). The failing step is "d_c(B^⊤1_v) = 1_v".
- Small graphs are vacuous: with n < 20 and all degrees ≤ L, no labelling is good
  (`good_forces_large`, `lemma42_vacuous_small`). So the triangle and the 4-cycle give no test instance.
- Exact relation: D ≤ L, q ≤ D, deg v ≤ D. The last two are forced by Definition 3.1
  (`degree_hyps_necessary`). In the paper (D = L = ⌊b^{1/100}⌋, q ≤ 3, max degree 3) they need
  b ≥ 3^100. The other "sufficiently large" is the good fraction ≥ 1/2, an explicit hypothesis
  (`hhalf`), supplied in T8 by 361's premise theorems.

## Not done

- Proposition 3.2 and Lemmas 3.3–3.5, Section 2.2's proof system and Appendix A (needs listed in
  NOTES.md §4); hence Theorem 1.1 is not formalized.
- The spectral hypotheses (`HypBe`, `HypA`) on most labellings are not proved for any graph family.
- Lemma 4.1 for the paper's graph G_b is used only in 361's form (spectral premises → (4.1) + half good).

## Posted and archived

Archived 2026-12-18 in pathfinding/sp362 (watermarked, recompiled, SHA256SUMS). Hub note 8fecf923 on 1e446bfdea06 (texts/note.txt).
