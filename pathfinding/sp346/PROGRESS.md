# Side project 346 (pathfinding #2): explicit NP lower bounds and the localization test

Brief: pnp-tools/PATHFINDING.md Section 8; coordinator change: hub read (merged library + live board) first.
Executor: Opus, started 2026-12-17 (EET clock below).

## Log
- Start: read PATHFINDING.md (Sections 0, 1, 4 status, 5, 8). Workdir created (papers/ texts/ lean/ compute/ hub/).
- (a) Merged library read (statements/docstrings):
  - Defs/BinaryCircuit: full binary basis `BinaryCircuit`, `HasBinarySize` (every gate counted, incl. copies/negations/constants).
  - Defs/MetaComplexity: AND/OR/NOT fan-in 2 `HasCircuitSize`, MCSP, PartialMCSP, Large, UsefulAgainst. No oracle-gate or local-circuit defs anywhere (grep "oracle gate", "disperser": none in Defs; Defs/Oracle is oracle TMs only).
  - MetaComplexity L014 (one-gate elimination, AND/OR/NOT), L020/L025/L031 (parity >= 2(n-1), 3(n-1), 4(n-1) in AND/OR/NOT, NOT counted), L107 (pair-funnel: fix some input, s-3 at false or s-4 at true), L570, L029-L052 (q-local reductions parity -> partial MCSP: the hub's own locality results!).
  - CircuitLowerBounds L039/L040/L041: SAT needs 6q-1 gates at length 6q; 5k+1 at length 4k+2 (~1.25n) on AND/OR/NOT.
  - Outside (147k files): 62 use BinaryCircuit/HasBinarySize; all edge-function/cycle/forest exact sizes and the n-1 floor (L_meta_239), L_meta_237 (HasCircuitSize -> HasBinarySize), L_meta_242 (monotone in s). None is a 2n/3n floor.
- (b) Hub board (read-only, saved in hub/): gate-elimination direction 670a7746addc (taken; 74 descendants, 53 settled).
  Checked-in-house rows (from paper scout finding becfd90fd04f, each re-shown): 4717449280d1 GE-PERM-NEG-INV,
  472f43e621d0 ELIM-FIX, bb1c8c40cba5 one-gate step, 6588a6a166a8 elimination with a count, f1e7b3cb0d29 FANOUT-3,
  2f036e1249e1 GE-AND-GATE-TWO-ELIM (blocking gate), 5b673d06f040 GE-INDUCT, 4969ae97e33e N01-ELIM-IND-BOUND,
  7dde4f51a250 RT-GENERAL-2N-ENGINE, c847cdb8cd71 MOD3 2n-4, d121a3174e7f Schnorr 2n-3, abb721284c36 MOD4 5n<=2s+15,
  a4c24a05ffa3 BLUM-TOP (some poly-size family needs 3n - c(log n+1); existential), 8b4c80e439c9 XOR/XNOR only
  non-blocking gates, 03c759b5421e GHKK witness ceiling, 6de27dd13513 concrete ceilings (c<=3 MOD4, c<=5 MOD3).
  Open: Blum 3n explicit (0da972a7cbb2 subtree: dd8dcaeca842, 1b2a79d80ebf open; 95cb8e081a81 etc. moot),
  MOD3 2.5n (6755de056080), Mishra-Santhanam d=1 audit cluster under 15b1ddde8fdd (6358269f4a66, bc16a5adceb2,
  9b32aa8dfad9, 0e46653255f1, 9004a8ba4bed, 54da0353725d), B2-END-CASE ea7bfcb10b75 accepted,
  UNARY-NORM 28371b3556f2, SUBST-ELIM 5f8af877d9de. MCSP direction da3fc8edc664. Board searches for
  magnification, locality, disperser: 0 rows.
- next: D1 papers.
- D1 sources in papers/: ECCC TR26-260 v0 (3.5n, 19 Oct) and revision 1 (4n - O(log n), 3 Nov); GHKK ECCC TR16-119 rev 1;
  Atserias-Mueller arXiv 2503.24061v2; MMW STOC'19 (author PDF); CJW ECCC TR19-118; CHOPRS ECCC TR19-168 (copied from 298).
  Key: MS r1 Sec 1.5 says known techniques "do not work for circuits with oracle gates"; A-M Thm 11 (uniform,
  sidesteps localization) concludes only P != NP^{+P}; CJW Thm 3.4: every S-sparse f has an O(n)-size circuit with
  O(n/log S) oracle gates of fan-in Theta(log S); CHOPRS Prop 63 [MMW19]: MCSP[s] in [O(N/poly(s)), poly(s), O(n/log s)]-Circuit[N/poly(s)].
- D3 verdict (by hand, draft): hub gate elimination does NOT localize; failing step = absorption of readers of the fixed
  input (ELIM-FIX 472f43e621d0 / count 6588a6a166a8 / blocking 2f036e1249e1). Floors for parity/MOD3/MOD4 are false with
  fan-in-l oracle gates. Separate obstruction to magnification: S-sparse f is constant on a subcube of codim ceil(log2(S+1)),
  so affine-disperser bounds are vacuous on MCSP/sparse targets.
- next: D4 SAT exact B2 tool (no B2 tool in INDEX: exhaust.c is AND/OR/NOT), Lean L1/L2.
- 17:45 Lean SP346.lean compiled (step_needs_fanin_two, sparse_const_subcube; axioms propext/choice/Quot.sound only). D1.md written; compute/quotecheck.py: 100/100 quotes found. D2.md written. D4: 34/44 done (all n<=4 exact), n=5 jobs past s=7.
- 17:45 coordinator add-on: Zhou arXiv 2611.38525 v3 fetched to papers/zhou/ (sha256 dbc53915...); reading Sec. 7.3 for D1 section 6.
- 17:54 Zhou Sec. 7.3 read; D1 section 6 added (Sec. 7.3 is a correct reduction from the imported (49) of [Ope26d]; (49) ~ parity-circuit lower bound). D3.md written (verdict NO; failing step = absorption in 6588a6a166a8/472f43e621d0). compute/oracle_mod.py: fan-in-l chains for parity/MOD3/MOD4 checked n<=12. CARDS.md C1-C6 drafted. D4: n<=4 all exact (brute + SAT + glucose4 no-(d) cross-check 27/27); n=5 brackets [8, 9..10], g1st open (GHKK 11-gate circuit verified, fits the encoding). texts/proposal.txt drafted (checker OK, g1st sentence pending).
- 18:02 second hub search round found 5da8682d08d2 (algebrization of the elimination step; thread already has the fan-in>=3 failure, TheLarkInn adopted). C1 demoted to "not new"; D2/D3/CARDS/DONE/proposal updated. C3 n=5 instance proved in lean/Cards.lean; card statements C3/C4/C6 type-check. C6 sanity: compute/netcheck.py 1500 random circuits, max vol/(s+N+1) = 6. D4: --first01 for symmetric f (validated n<=4); n=5 exact so far: MOD3_1 = 9, MOD4_1 = 9, MOD4_2 = 9. g1st: Kissat portfolio s=8,10,11 started.
- 18:07 C4 proved in Lean (lean/Gadget.lean, SP346Gadget.c4: MAJ3 gadget, constant 4). Cards.lean adds g1st_le_11, g1st_one_stable, maj3_le_4. D4 n=5 exact: MOD3_1 = 9, MOD4_0..3 = 9; brackets [9,10]: MOD3_0, MOD3_2, THR2, MAJ5 (s=9 first01 runs going); g1st >= 8 (UB 11) with cadical+kissat portfolio.
- 18:08 waiting on n=5 runs (out_sym s9 first01 cadical, out_p kissat/no-order portfolio, out_ub/out_k g1st s8-s11). When they finish: fill D4.md TABLE_PLACEHOLDER from compute/d4table.py (+ g1st UB 11 from GHKK/Lean), G1ST_SENTENCE in texts/proposal.txt, N5_SUMMARY in DONE.md, C5 value in CARDS.md; then SubagentHandback.

## 18:35
- MAJ5 exact at 9: Kissat (--first01) found a 9-gate circuit (out_p/maj_n5_s9k.json), re-evaluated on all 32
  rows by an independent snippet; s = 8 was refuted by CaDiCaL (--first01). Re-check of s = 8 with Kissat
  (no rule d) and Glucose 4 is running (out_v/, run_v.sh).
- Stopped my now-redundant runs by PID: out_sym maj s9, out_k g1st s11, out_p g1st s11n.
- d4table.py now reads out_v/ and prints an exhaustiveness label; compute/fill_d4.py refreshes the D4.md table.
- Still running: g1st s8 (main CaDiCaL, Kissat), s9, s10; MOD3_0/MOD3_2/THR2 at s = 9 (CaDiCaL and Kissat).

## 19:03
- g1st: s = 8 refuted by Kissat (out_k), so C(g1st) in [9, 11]. MAJ5 s = 8 also refuted by Glucose 4 and by Kissat without rule (d) (out_v). lean/Maj5.lean proves maj5_le_9 (compiled, axioms propext/Classical.choice/Quot.sound). b2exact.py docstring: first01 soundness argument corrected (lex-least topological order).

## 19:58 (final)
- All n = 5 runs ended (time caps) or were stopped by PID. Final: exact 9 for MOD3_1, MOD4_0..3, MAJ5; [9, 10] for MOD3_0, MOD3_2, THR2; g1st [9, 11]. D4 table refreshed (compute/fill_d4.py); placeholders in D4, DONE, CARDS (C5) and texts/proposal.txt filled. checktext OK (1768 bytes); quotecheck 127/127. Handing back.
