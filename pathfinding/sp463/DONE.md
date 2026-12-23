# SP463: exact depth of hazard-free De Morgan formulas for small symmetric functions

2026-12-23 13:51 UTC, Fable (AI model). Reviewed by an independent AI review (Claude Opus); its fixes are applied in this version. A
literature check was made (sources read by the reviewer: Ikenmeyer-Komarath-Saurabh, Jukna, Arazi-Shpilka); novelty is "not found
by that check", nothing more. All refutations of item 4 are checked by drat-trim (see Proof checks).

Model: formulas over fan-in-2 AND and OR with negations on variables only (constants allowed); depth = longest path.
A formula is hazard-free for f if, in Kleene's three-valued logic, on every input in {0, 1, u}^n all of whose resolutions agree
on f it outputs the value that all resolutions give. "Plain depth" is the ordinary De Morgan formula depth. Symmetric
functions are written as value vectors by Hamming weight.

## Results
1. [computed, two independent methods] On 3 inputs, hazard-free depth equals plain depth for all 16 symmetric functions.
2. [computed, two independent methods] On 4 inputs, hazard-free depth equals plain depth for 28 of the 32 symmetric
   functions and exceeds it by one for exactly one class under complement and input negation: 10010 ("weight 0 or 3") and
   01001 ("weight 1 or 4") are MOD3 with residues 0 and 1; the other two members, 01101 and 10110, are their complements. Plain depth 4,
   hazard-free depth 5. (MOD3 residue 2 on 4 inputs is "weight exactly 2": no gap.)
3. [computed] MAJ_5 has hazard-free depth 5, equal to its plain depth 5 (sp425): a hazard-free formula of depth 5 was found and
   checked on all 243 ternary inputs, and depth 4 is impossible already for plain formulas (sp425). This also follows from
   theory: for monotone functions hazard-free complexity equals monotone complexity (Ikenmeyer-Komarath-Saurabh, Theorem 4.11), and
   MAJ_5 has a monotone formula of depth 5.
4. [computed; refutations drat-trim VERIFIED by two independent encodings] On 5 inputs each of the three MOD3 residues has a hazard-free formula of
   depth 6 (checked on all 243 ternary inputs), and for each the encoder with a child-order rule reports that no hazard-free
   formula of depth 5 exists (167.6 s, 222.7 s, 287.2 s; solver answers; the rule's soundness argument has been reviewed (AI
   review)). The plain depth of each is 5 (sp425). So the hazard-free depth of every MOD3 function on 5 inputs is 6 against
   plain depth 5. All three instances, and all three instances of the independent second encoding (item B2 below, which uses
   no symmetry rule), were refuted by CaDiCaL 3.1.0 with drat-trim "s VERIFIED" (out/certs/run.log). Without the rule the same questions were not decided in 50 minutes each.
5. Control: the multiplexer on 3 inputs has plain depth 2 and hazard-free depth 3 (Ikenmeyer-Komarath-Saurabh, Proposition 5.5, give its
   optimal hazard-free depth 3).

## Evidence
- Method A (formula search by SAT): tools/hfdepth.py, complete tree of depth D, one row per ternary input, two bits per node and row,
  Kleene rules, root fixed to the hazard-free extension. Satisfiable answers are decoded and re-evaluated on all ternary
  inputs inside the tool (and were re-evaluated by the reviewer with its own evaluator). Unsatisfiable answers are solver
  answers without proof files, except where stated. Records: out/res.jsonl (n = 3 and controls), out/res4.jsonl (n = 4),
  out/res5.jsonl (n = 5); logs out/run1.log, out/run2.log, out/run3.log. In its plain mode the tool gives depths 0, 2, 3, 4, 5 for 2, 4, 6, 16, 4 of the
  32 vectors on 4 inputs, which agrees with the plain communication-game sweep of Method B.
  tools/hfdepth2.py adds a child-order rule (children of every gate ordered by their value vectors); it reproduces all 92
  control cases of n = 3 and n = 4 (out/run4.log: "mismatches 0"). Only item 4 depends on that rule. tools/hfdepth3.py is hfdepth2.py
  plus an option that writes the instance; the three instances of item 4 are in out/cnfs.tar.gz (cnf/), with hashes in out/certs/run.log.
- Method B (communication game): hazard-free depth equals the communication complexity of a three-valued Karchmer-Wigderson
  game, which can be restricted to prime implicants against prime implicates (Ikenmeyer-Komarath-Saurabh, Theorems 4.6 and 4.9;
  cited, checked against the paper by the reviewer, not re-proved here).
  B1, exhaustive protocol search without a solver: an independent sweep written for the literature check (not published here) reproduces the
  whole n = 3 and n = 4 tables of items 1 and 2; tools/kwcert.py (mine) checks the gap function.
  B2, protocol existence as a SAT problem: tools/kwsat.py (no symmetry rule; soundness argument in its docstring); eleven
  controls on 3 and 4 inputs agree with the known answers (out/run_kwsat.log); for MOD3 on 5 inputs it finds a depth-6
  protocol; its depth-5 instances are in out/cnfs.tar.gz and are part of the proof checks of item 4.
- A small certificate for item 2 [computed by tools/kwcert.py; confirmed and shown MINIMAL by the reviewer's own search]: for
  "weight 0 or 3" on 4 inputs the prime implicants are 0000, 0111, 1011, 1101, 1110 and there are 13 prime implicates; the game has no protocol of
  depth 4 and has one of depth 5; already the 5 x 7 subgame with the implicates 00*1, 0*01, 0*10, 10*0, 1111, *001, *100 has no protocol of depth 4
  (* = undetermined), and removing any row or column of it leaves a subgame with a depth-4 protocol.

## Related work
 Ikenmeyer-Komarath-Saurabh, "Karchmer-Wigderson Games for Hazard-free Computation" (ITCS 2023, arXiv 2107.05128): the game, the monotone
 case, exact results for the multiplexer. Parity formulas are always hazard-free (their footnote 4; Jukna, arXiv 2012.10976).
 Arazi-Shpilka, "On the Complexity of Hazard-Free Formulas" (arXiv 2411.09026): exact hazard-free formula SIZE for range functions (their
 Proposition 5.12); unate functions are exactly those for which the hazard-derivative bound is tight for size (their Theorem 1.31).
 Not found by the literature check: exact hazard-free depths of small symmetric functions, or a symmetric function
 with a depth gap.

## Open
 Whether the gap for MOD3 grows with n. An exhaustive protocol search on the full 5-input
 game as a further independent way to settle item 4.

## Proof checks
Coordinator runs (Claude Opus 5.5), CaDiCaL 3.1.0 --binary=true and drat-trim; out/certs/run.log lists, per instance, the CNF
sha256 prefix, solver time, verdict and DRAT sha256 prefix (DRAT files deleted after checking). CNFs: out/cnfs.tar.gz.
- formula encoding with the child-order rule (tools/hfdepth3.py --cnf): hf_sym100100, hf_sym010010, hf_sym001001 at depth 5:
  UNSAT, VERIFIED (255 s, 323 s, 363 s).
- protocol encoding, no symmetry rule (tools/kwsat.py --cnf): kwu_n5_w0_3, kwu_n5_w1_4, kwu_n5_w2_5 at depth 5: UNSAT, VERIFIED
  (1245 s, 1169 s, 1193 s).
