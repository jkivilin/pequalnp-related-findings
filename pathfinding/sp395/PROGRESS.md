# SP395 progress

- 2026-12-21 21:30 UTC: started. Read PROOF.md, both NOTES.md, GapMCSPCore.lean, Cai-Lipton pp. 569-571,
  BS p. 11. Plan: position-space formalization (programs as lists, reads as positions), parts:
  A core copy, B programs/iprod, C sweeping lemma, D DNF circuits, E blocks+chain+counting,
  F asymptotics, G final theorem. Scratch files in scratch/, final in lean/GapMCSPFull.lean.
- 2026-12-21 21:40 UTC: Step 2 done in scratch/C.lean (no sorry): star_or_path, extend_last (one
  Cai-Lipton step on the last run, fourth root), sweep_core (induction on the number of reads),
  sweep_lemma (|J| < 2 (L+1)^(4^(K-1)), at most K weakly monotone runs). Base 4 instead of 3 in the
  exponent (symmetric Erdos-Szekeres via the chain lemma); kappa has room for any base below 9.
- 2026-12-21 21:48 UTC: chunks 30 (programs, iprod, tables, cuts, value of one run), 35 (Steps 3+4:
  sweep_same, same_value, exists_chain_same), 40/45 (WellFormed circuits, complexity, Builds, DNF
  circuit, complexity_le_of_support, lt_complexity_of_notMem) compile without sorry (scratch/chunks,
  build with scratch/build.sh). Next: assembly (Step 1 count, Step 5 union bound), then asymptotics.
- 2026-12-21 21:57 UTC: FULL THEOREM COMPILES. lean/GapMCSPFull.lean (first complete version): core
  (combinatorial theorem with three numeric hypotheses), count_condition, chain_condition,
  eventually_bound, main_at, gapMCSP_program_same_value, gapMCSP_program_lower_bound,
  no_program_decides_gapMCSP, gapMCSP_program_lower_bound_fin. No sorry; #print axioms =
  [propext, Classical.choice, Quot.sound] for all. One `set_option maxHeartbeats 1000000` on main_at.
  Next: remove that option by splitting main_at, self-review of the statement, NOTES.md.
- 2026-12-21 22:00 UTC: version 2 saved as lean/GapMCSPFull.lean (2753 lines, sha256 6f8b93d9...,
  chunks backed up in scratch/chunks_v2): main_at split into exists_l_G + grid_exponent_bound, no
  maxHeartbeats option left, no warnings; added complexity_spec, sanity examples, the Fin (2^n)
  variant. This is a clean complete state. Planned polish (optional): (1) DNF bound W n + n so that
  l is exactly PROOF.md's; (2) base 3 instead of 4 in the sweeping lemma; (3) corollary for
  oblivious bounded-width branching programs; then NOTES.md.
- 2026-12-21 22:12 UTC: version 3 in lean/GapMCSPFull.lean (2962 lines, sha256 71d16b0b...): sweeping
  lemma now with base 3 (asymmetric Erdos-Szekeres exists_chain_two + cube root), DNF bound exactly
  W n + n (so l = floor((n^(c-1) - 1)/t) as in PROOF.md), corollary for oblivious width-w branching
  programs (gapMCSP_branching_program_lower_bound, no_branching_program_decides_gapMCSP). exit 0, no
  warnings, no sorry. Chunks backed up before the next step.
- Next (extra, PROOF.md's Remark added upstream at 21:29 UTC, "not independently reviewed"): the
  shorter proof for every c > 1 via a hard subset R (counting form, |R| >= |J|/2 by complement
  symmetry instead of Chernoff), general thresholds A n^(c').
- 2026-12-21 22:14 UTC: version 4 in lean/GapMCSPFull.lean (3423 lines, sha256 292eedd6...): added the
  shorter proof of PROOF.md's Remark (exists_hard_subset, core_embed, main_embed_at) and its general
  theorem gapMCSP_program_general (c > 1, thresholds n^c against A n^(c')), with
  gapMCSP_program_lower_bound_of_one_lt (Theorem'), no_program_decides_MCSP (exact threshold), and the
  branching-program corollary now for c > 1. exit 0, no warnings, no sorry, axioms
  [propext, Classical.choice, Quot.sound] for all 17 printed theorems.
- 2026-12-21 22:19 UTC: FINAL. lean/GapMCSPFull.lean, 3601 lines, sha256 8f1d6933deffc6cc...edfd21c:
  added le_complexity, more sanity examples, the branching-program corollary for any finite state
  type and the non-oblivious corollary (gapMCSP_nonoblivious_bp_lower_bound: w sublevels on 2w
  states). exit 0, 19 #print axioms lines, all [propext, Classical.choice, Quot.sound]; no sorry,
  no native_decide, no axiom, no maxHeartbeats, no warnings. NOTES.md written. Stopped here: the
  task and the extras are complete; not formalized: Corollary 2 (formulas), numeric n0.
