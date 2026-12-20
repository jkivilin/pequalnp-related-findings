# Review of 376 (Opus, high effort, read-only, 2026-12-20)

No correctness bug found. All five documentation fixes the review asked for are applied in NOTES/DONE/PLAN/PROGRESS:
the termination argument for the colex symmetry rule; the scope of the cross-checks; constants marked
(they cost 2 gates with no constant inputs); dropped plan checks stated; stale names and wording.

Reproduced by the reviewer with an independent gate-list SAT encoding (PySAT, CaDiCaL 1.9.5): all 1,483 classes of
size 2-8, 40 random size-9 and 16 size-10 classes, XOR2 = 4, parity3 = 8, maj3 = 4, and 26 tables outside the
old library: 0 differences. Size 11 and parity-4 at k = 11 timed out (20-30 min each) and were not reproduced.

Checked as sound: the lemma (min AND/OR/NOT size with NOTs counted = min over polarity-annotated AIGs of
nodes + needed NOTs), including NOT->NOT, shared NOTs, output NOTs and nodes used in both polarities;
merge_check re-evaluates every circuit and all 24 renamings; the laws C(not f) <= C(f)+1 and
C(f with x_i negated) <= C(f)+1; range lower bounds from neighbours; run C's capped UNKNOWN records only set
lower bounds and were never treated as UNSAT.

Limits: every size-12/13 value and range lower bound rests on one encoding and one solver (run C's MapleChrono
agrees on its 551 classes up to size 12), with no proof logging. The addendum reruns parity-4 and the size-13
classes at S-1 with a gate-list encoding.

Coordinator rerun (2026-12-20, before archiving; current run files): merge_check ALL OK, 3,967 exact classes, 15 open.

Coordinator rerun of the completed library (2026-12-20, before archiving the final addendum): tools/merge_check.py on the three final run files, under fate: exit 0, ALL OK, output identical to tools/merge_check.out apart from timings; the library it writes equals out/lib4.json (canonical JSON compare). 3,982 exact classes, 0 open. The DONE.md addendum's text is not separately reviewed; plan check 5 (gate-list reruns at S-1) is still running.
