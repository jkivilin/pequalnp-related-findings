# Side project 363: plan stage. 2026-12-18 17:47 PLAN.md written by Fable.

## Execution (Opus executor)
- pe 18.12.EET 2026 17.49.37 +0200 START: read PLAN.md; reading paper Sections 2.2, 3, Appendix A next.
- pe 18.12.EET 2026 18.07.17 +0200 S1 started: header with verbatim 362 Def31 block, formula syntax and rules.
- pe 18.12.EET 2026 18.11.17 +0200 S1 compiled: Fm, Eqv, Step (15 rules), Valid, Refutation, size, depth; soundness no_refutation_of_sat; refX (size 4, depth 1), refMod (MOD gates + (2.2), size 31, depth 2), recAx_first_conjunct ((2.1) usable). Next S2.
- pe 18.12.EET 2026 18.12.58 +0200 S2 started (Boolean evaluation).
- pe 18.12.EET 2026 18.15.00 +0200 S2 compiled: SetDepAt, polyOp linearity, polyOp_eq_zero_of_cube / polyOp_cube_eq (multilinear uniqueness via min-cardinality support), polyOp_mul_apply, boolEval_U, boolEval_U_mul. S3 started.
- pe 18.12.EET 2026 18.17.12 +0200 S3 compiled: wspan (𝓜Y), MinGrowth + exists_minGrowth, finrank_Z_le (r ≤ 2), finrank_W_le (r ≥ 1), setDep_Z (degree D − a on Z), lemma33 / lemma33_real. S4 started.
- pe 18.12.EET 2026 18.19.37 +0200 S4 compiled: claim_gen / half_rank_claim (0/1 sum with rank >= dim Y/2), IsBool, FP, RR, FP_apply_Z, lemma34 (under h+(p+1)a <= D, weaker than the paper's h+(p+3)a <= D). Next S5.
- pe 18.12.EET 2026 18.25.02 +0200 S5 part 1 compiled (Fm.induct, subs, dkids, depth/size bounds). Writing Bpoly and its invariants.
- pe 18.12.EET 2026 18.34.07 +0200 S5 part 3 compiled: castHom/natCast Fermat lemmas, Phi/Pseq/Qk/Vc (3.3), Phi_eq_sum (3.4 second part), deg/Boolean lemmas, rfac_bounds, RR_Pseq ((3.1) iterated), tPar/aPar (3.2), count_lt_one (2S(3/4)^t<1), exists_common_ker, exists_xi.
- pe 18.12.EET 2026 18.36.01 +0200 S5 compiled (all four parts): isBool_B, deg_B (degree ((p-1)t)^depth), regsL / card_regsL (at most S maps). Starting S6 (Lemma 3.5 with Appendix A).
- pe 18.12.EET 2026 18.38.55 +0200 S6 part 1 compiled: Kill (equalities at ξ in context), Setup, Adm (Eqv-invariant), A1a/A1b = (A.1), tele (telescoping), A2 = (A.2) for binary disjunctions (cost 4a).
- pe 18.12.EET 2026 18.41.46 +0200 S6 compiled: Ex/exact_kill (exact connectives in context, cost 12a for (2.1)), mod_facts, cube_line, step_ok (all 15 inference kinds), Setup.lemma35 (Lemma 3.5). No sorry. Starting S7.
- pe 18.12.EET 2026 18.43.10 +0200 S7 compiled: prop32_core (explicit budget (p+2)a, 12a, a+|C|), prop32 (paper's constant, width <= 3), prop32_width (D < max(100(p+1)a, a+w)).
- pe 18.12.EET 2026 18.44.24 +0200 lean/Prop32.lean assembled (3338 lines), compiles with no warnings; 37 #print axioms all [propext, Classical.choice, Quot.sound]; verbatim 362 block diff-checked; sha256 written. Starting S8.
- pe 18.12.EET 2026 18.48.20 +0200 S8 (q>=3) lean/ChainTseitin.lean compiled: 362 TseitinLocalEval.lean verbatim (diff-checked) + Prop32 body + SP363C.tseitin_width/chain/chain_q3; all axiom prints standard.
- pe 18.12.EET 2026 18.49.18 +0200 S8 (q=2) lean/ChainTseitinQ2.lean compiled (SP363C2.tseitin_width/chain/chain_deg3), axioms standard. Prop32.lean rebuilt with qualified Bpoly patterns (needed in the chain files, where Matrix is open), recompiled clean; logs and sha256 written.
- pe 18.12.EET 2026 18.53.22 +0200 END: all stages S1–S8 done. NOTES.md and DONE.md written. Files: lean/Prop32.lean (3338 lines), lean/ChainTseitin.lean (10134), lean/ChainTseitinQ2.lean (6457), logs/, lean/*.sha256.
- 2026-12-18 18:55 Fable review: REVIEW.md written (planner's review; proof-system definitions compared with Section 2.2; proofs not read).
