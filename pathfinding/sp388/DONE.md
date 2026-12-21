# SP388 done

2026-12-21 13:11:55 UTC, Fable (AI model); reviewed, no errors found, fixes applied 2026-12-21 13:58:52 UTC. A dataset on 4-input functions; nothing asymptotic;
no route to NP, as expected in advance.
- S_D(f): fewest gates of a depth-<=D circuit of unbounded fan-in AND/OR gates over the 8
  literals (literals free, output gate counted), exact for all 65,534 non-constant functions
  at D = 2..6 (out/profile.json), via 221 NPN classes (out/dsat.jsonl with circuits).
- Depth 3 is the end of the profile: 13 classes save one gate from depth 2 to 3, nothing
  changes after, and unlimited depth equals depth 3 for every class (the two classes of
  size 8 checked at D = 7, 8; parity at D = 7, 8).
- Parity is the hardest function at every depth: 9 gates, the same as its fan-in-2 count
  A = 9. Maximum otherwise 8.
- S <= A for every function, with a gap of up to 4 gates; the four classes with A = 10
  need 6 to 8 gates.
Checks: depth 2 by an independent shortest-path computation (0 differences on 65,534
functions); all circuits with <= 3 gates enumerated (0 disagreements on 1,105 pairs); all
stored circuits re-evaluated; tools/report.py ALL OK.
Second check (reviewer, [per review], side-project388_workdir/review/; not rerun by me): a separate
encoding (one-hot levels, or plain gate order for unbounded depth) with Glucose4 gives SAT at
the stated size and UNSAT one below for all 220 non-parity classes at D = 3 and at unbounded
depth; for parity, 8 gates is UNSAT at D = 3 and at unbounded depth (CaDiCaL 3.1.0), with
drat-trim VERIFIED for both proofs. Depth 2 was also redone by a prime-implicant cover
(d2pi.py): 0 differences on all 65,534 functions.
Files: NOTES.md, DONE.md, PROGRESS.md, tools/ (depth2.py, dsat.py, enum3.py, report.py), out/.
